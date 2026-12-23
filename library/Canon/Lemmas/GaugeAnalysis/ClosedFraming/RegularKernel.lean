/-
Bounded weak solutions on the cylinder over smooth pairs are smooth paths of pairs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel.Core
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SmoothKernel

/-!
# Regularity of solutions over smooth pairs

The scale of a solvable operator `T` is diagonal in its eigenbasis, so the gain of orders applies
to `v' - T v + B(t) v = f`: if the term of order zero is bounded smooth in all high orders and the
right hand side is a bounded path of fields, a bounded weak solution is a bounded path of fields
that solves the equation, with or without an exponential weight.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_lift_of_solvable`: one order.
* `FarTopology.InstantonClosed.Cylinder.exists_smooth_lift_of_solvable`: every order.
* `FarTopology.InstantonClosed.Cylinder.exists_isBddFieldPath_of_isWeak`: smooth solutions.
* `FarTopology.InstantonClosed.Cylinder.exists_isBddFieldPath_of_isWeak_weight`: with a weight.
* `FarTopology.InstantonClosed.Cylinder.isWeak_iff_timeDeriv_eq`: the equation on pairs.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

variable {T : End ℝ S} (hT : SolvableOperator T)

include hT

/-- **The equation in an order.**  It is the equation itself for lifted terms. -/
theorem isWeak_inclusion_pow_iff {n : ℕ} {B B' : ℝ → Completion S →L[ℝ] Completion S}
    (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    {f v : ℝ → Completion S} :
    IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' f v ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (hT.inclusion ^ n) (f t))
        fun t => (hT.inclusion ^ n) (v t) := by
  have hcomm : ∀ (m : ℕ) φ, T ((hT.shiftEquiv ^ m) φ) = (hT.shiftEquiv ^ m) (T φ) := fun m => by
    induction m with
    | zero => exact fun φ => rfl
    | succ m ih =>
      intro φ
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        SolvableOperator.shiftEquiv_apply, SolvableOperator.shiftEquiv_apply, map_sub, map_smul,
        ih]
  have hi : ∀ φ, (hT.inclusion ^ n) ((hT.shiftEquiv ^ n) φ : Completion S) = (φ : Completion S) :=
    inclusion_pow_embed_self hT n
  refine isWeak_lift_iff (inner_inclusion_pow hT n) (σ := (hT.shiftEquiv ^ n).symm)
    (hT.shiftEquiv ^ n).symm.surjective (fun φ => ?_) (fun φ => ?_) hB
  · conv_rhs => rw [← (hT.shiftEquiv ^ n).apply_symm_apply φ]
    exact (hi _).symm
  · conv_rhs => rw [← (hT.shiftEquiv ^ n).apply_symm_apply φ]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, hcomm, map_neg, hi]

/-- **Gain of orders.**  A bounded solution whose right hand side and term of order zero have
lifts to an order has a bounded lift to it, which solves there. -/
theorem exists_lift_of_solvable {n : ℕ} {B B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    {f' v : ℝ →ᵇ Completion S}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (hT.inclusion ^ n) (f' t)) v) :
    ∃ v' : ℝ →ᵇ Completion S, (∀ t, (hT.inclusion ^ n) (v' t) = v t) ∧
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' f' v' := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  have hpow : ∀ m k x, ⟪b k, (hT.inclusion ^ m) x⟫ =
      (lam k - hT.shiftConst)⁻¹ ^ m * ⟪b k, x⟫ := fun m k => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [pow_succ' hT.inclusion, mul_apply_eq_comp, hρ, ih, pow_succ']
      ring
  obtain ⟨v', hv'⟩ := exists_lift (A := -(toCompletion ∘ₗ T)) (lam := fun k => -lam k) (b := b)
    (e := ev) (fun k => hb k) (fun k => by simp [heig, hb]) (fun N => by simpa using hfin N)
    (hT.injective_inclusion_pow n) (hpow n) hB
    (f := mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n)) f') (f' := f')
    (fun t => rfl) hv
  exact ⟨v', hv', (isWeak_inclusion_pow_iff hT hB).2 (by simpa only [hv'] using hv)⟩

/-- **Every order.**  A bounded weak solution of `v' - T v + B(t) v = f` with smooth data in the
high orders has lifts that are bounded smooth in every order. -/
theorem exists_smooth_lift_of_solvable {k₀ : ℕ} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    {Bs : ℕ → ℝ → Completion S →L[ℝ] Completion S}
    (hBs : ∀ n, k₀ ≤ n → ∀ j, IsBddSmooth j (Bs n))
    (hB : ∀ n, k₀ ≤ n → ∀ t x,
      (hT.inclusion ^ n) (Bs n t x) = B t ((hT.inclusion ^ n) x))
    {q : ℝ → S} (hq : IsBddFieldPath hT q) {v : ℝ →ᵇ Completion S}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (q t : Completion S)) v) (n : ℕ) :
    ∃ u : ℝ → Completion S, (∀ t, (hT.inclusion ^ n) (u t) = v t) ∧ ∀ j, IsBddSmooth j u := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hT
  set c := hT.shiftConst
  set R := hT.inclusion
  have hRsymm : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫ := inner_inclusion hT
  obtain ⟨Cf, hCf⟩ := (hq 0 0).exists_bound
  have hfc : Continuous fun t => (q t : Completion S) := (hq 0 0).continuous
  exact exists_smooth_lift (A := -(toCompletion ∘ₗ T)) (lam := fun k => -lam k) (b := b) (e := ev)
    (fun k => hb k) (fun k => by simp [heig, hb])
    (fun N => by simpa using hfin N) Completion.denseRange_coe
    (R := R) (M := -(ContinuousLinearMap.id ℝ _ + c • R))
    (by simpa using hT.injective_inclusion_pow 1) hρ
    (fun x => by simp)
    (fun y φ => by
      have hy : ⟪R y, ((T φ : S) : Completion S)⟫ = ⟪y + c • R y, (φ : Completion S)⟫ := by
        rw [show T φ = hT.shiftEquiv φ + c • φ by rw [SolvableOperator.shiftEquiv_apply]; abel,
          Completion.coe_add, Completion.coe_smul, inner_add_right, inner_add_left,
          real_inner_smul_left, inner_smul_right, hRsymm]
        congr 1
        rw [show R ((hT.shiftEquiv φ : S) : Completion S) = (φ : Completion S) by
          rw [SolvableOperator.inclusion_coe, LinearEquiv.symm_apply_apply]]
      rw [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, toCompletion_apply,
        inner_neg_right, hy, neg_apply, inner_neg_left]
      rfl)
    hBs hB
    (f := BoundedContinuousFunction.ofNormedAddCommGroup _ hfc Cf hCf)
    (fs := fun n t => hT.embed n (q t)) hq
    (fun n t => inclusion_pow_embed_self hT n (q t)) hv n

end Scale

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {T : End ℝ (PairFields e)} (hT : SolvableOperator T)
  (hlow : ∀ m, ∃ (n : ℕ) (C : ℝ), ∀ u : PairFields e,
    jetNorm e.toFun m ⇑u ≤ C * ‖(hT.shiftEquiv ^ n) u‖)
  {k₀ : ℕ} {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bs : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hBs : ∀ n, k₀ ≤ n → ∀ j, IsBddSmooth j (Bs n))
  (hB : ∀ n, k₀ ≤ n → ∀ t x, (hT.inclusion ^ n) (Bs n t x) = B t ((hT.inclusion ^ n) x))

include hlow hBs hB

/-- **Smooth solutions.**  A bounded weak solution is a bounded path of fields, which solves the
equation. -/
theorem exists_isBddFieldPath_of_isWeak {q : ℝ → PairFields e} (hq : IsBddFieldPath hT q)
    {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B
      (fun t => (q t : Completion (PairFields e))) v) :
    ∃ p : ℝ → PairFields e, IsBddFieldPath hT p ∧
      (∀ t, (p t : Completion (PairFields e)) = v t) ∧
      ∀ t, HasDerivAt (fun s => (p s : Completion (PairFields e)))
        ((q t : Completion (PairFields e)) + (T (p t) : Completion (PairFields e)) -
          B t (p t)) t := by
  choose u hu hub using exists_smooth_lift_of_solvable hT hBs hB hq hv
  choose p hp using fun t => exists_coe_eq hT hlow (x := v t) fun n => ⟨_, hu n t⟩
  have hue : ∀ n, u n = fun t => hT.embed n (p t) := fun n => funext fun t =>
    hT.injective_inclusion_pow n
      (((hu n t).trans (hp t).symm).trans (inclusion_pow_embed_self hT n (p t)).symm)
  have hpf : IsBddFieldPath hT p := fun n => hue n ▸ hub n
  refine ⟨p, hpf, hp, fun t => ?_⟩
  obtain ⟨p', -, hd, -⟩ := hpf.exists_deriv hT hlow
  have hd0 : ∀ s, HasDerivAt (fun r => (p r : Completion (PairFields e)))
      (p' s : Completion (PairFields e)) s := fun s => hd 0 s
  refine (hd0 t).congr_deriv (ext_inner_right ℝ fun y => ?_)
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih φ =>
    have h1 := (hd0 t).inner ℝ (hasDerivAt_const t (φ : Completion (PairFields e)))
    have h2 := hv φ t
    simp only [toCompletion_apply, ← hp] at h2
    have h3 := h1.unique h2
    simp only [inner_zero_right, zero_add, LinearMap.neg_apply, LinearMap.comp_apply,
      toCompletion_apply, inner_neg_right] at h3
    rw [inner_sub_left, inner_add_left, h3, Completion.inner_coe (T (p t)), hT.isSymmetric,
      Completion.inner_coe (p t)]
    ring

/-- **Smooth solutions with a weight.**  The exponential weight moves the term of order zero by a
multiple of the identity, which is bounded smooth in every order. -/
theorem exists_isBddFieldPath_of_isWeak_weight {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hd : ∀ j, IsBddSmooth j d) {q : ℝ → PairFields e}
    (hq : IsBddFieldPath hT fun t => Real.exp (φ t) • q t)
    {v : ℝ → Completion (PairFields e)} (hvc : Continuous v)
    (hvb : ∃ C, ∀ t, ‖Real.exp (φ t) • v t‖ ≤ C)
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B
      (fun t => (q t : Completion (PairFields e))) v) :
    ∃ p : ℝ → PairFields e, IsBddFieldPath hT (fun t => Real.exp (φ t) • p t) ∧
      ∀ t, (p t : Completion (PairFields e)) = v t := by
  obtain ⟨Cv, hCv⟩ := hvb
  obtain ⟨Cd, hCd⟩ := (hd 0).exists_bound
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  set J := ContinuousLinearMap.id ℝ (Completion (PairFields e))
  set D : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => d t • J)
      ((hd 0).continuous.smul continuous_const) Cd fun t =>
        ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hCd 0)) fun x => by
          rw [smul_apply, norm_smul, ContinuousLinearMap.id_apply]
          exact mul_le_mul_of_nonneg_right (hCd t) (norm_nonneg x)
  set w : ℝ →ᵇ Completion (PairFields e) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (φ t) • v t) (hφc.rexp.smul hvc) Cv hCv
  obtain ⟨p, hp, hpw, -⟩ := exists_isBddFieldPath_of_isWeak hT hlow (B := B - D)
    (Bs := fun n t => Bs n t - d t • J)
    (fun n hn j => (hBs n hn j).sub ((hd j).map ((1 : ℝ →L[ℝ] ℝ).smulRight J)))
    (fun n hn t x => by
      show (hT.inclusion ^ n) (Bs n t x - d t • x) = B t _ - d t • _
      rw [map_sub, map_smul, hB n hn t x]
      rfl)
    hq (v := w) (by
      have h := hv.expSmul hφ
      simp only [← Completion.coe_smul] at h
      exact h)
  refine ⟨fun t => Real.exp (-φ t) • p t, ?_, fun t => ?_⟩
  · simpa [smul_smul, ← Real.exp_add] using hp
  · rw [Completion.coe_smul, hpw]
    simp [w, smul_smul, ← Real.exp_add]

omit hBs hB

/-- **The equation on fields and on pairs.**  For bounded paths of fields the weak equation is the
equation of their pairs, the term of order zero being an endomorphism on the fields. -/
theorem isWeak_iff_timeDeriv_eq {K : ℝ → End ℝ (PairFields e)}
    (hK : ∀ t (s : PairFields e), B t (s : Completion (PairFields e)) = (K t s : Completion (PairFields e)))
    {p g : ℝ → PairFields e} (hp : IsBddFieldPath hT p) :
    IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (g t : Completion (PairFields e)))
        (fun t => (p t : Completion (PairFields e))) ↔
      ∀ t, timeDeriv (fun s => toPair (p s)) t = toPair (g t + T (p t) - K t (p t)) := by
  obtain ⟨p', -, hd, htd⟩ := hp.exists_deriv hT hlow
  have key : ∀ (φ : PairFields e) t,
      HasDerivAt (fun s => ⟪(p s : Completion (PairFields e)), (φ : Completion (PairFields e))⟫)
        ⟪p' t, φ⟫ t := fun φ t => by
    have h := (show HasDerivAt (fun s => (p s : Completion (PairFields e)))
      (p' t : Completion (PairFields e)) t from hd 0 t).inner ℝ
        (hasDerivAt_const t (φ : Completion (PairFields e)))
    simpa [Completion.inner_coe] using h
  have hrhs : ∀ (φ : PairFields e) t,
      ⟪(g t : Completion (PairFields e)), toCompletion φ⟫ -
        ⟪(p t : Completion (PairFields e)), (-(toCompletion ∘ₗ T)) φ⟫ -
        ⟪B t (p t : Completion (PairFields e)), toCompletion φ⟫ =
      ⟪g t + T (p t) - K t (p t), φ⟫ := fun φ t => by
    simp only [toCompletion_apply, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right, hK,
      Completion.inner_coe, inner_sub_left, inner_add_left, hT.isSymmetric (p t) φ]
    ring
  refine ⟨fun h t => ?_, fun h φ t => ?_⟩
  · rw [htd, show p' t = g t + T (p t) - K t (p t) from ext_inner_right ℝ fun φ =>
      (key φ t).unique ((h φ t).congr_deriv (hrhs φ t))]
  · rw [hrhs, ← show p' t = g t + T (p t) - K t (p t) from
      toPair_injective ((htd t).symm.trans (h t))]
    exact key φ t

end FarTopology.InstantonClosed.Cylinder
