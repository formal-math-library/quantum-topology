/-
Weighted paths of pairs as bounded paths of a high order.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedDense
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Sections as bounded paths of an order

A path of pairs that is bounded with an exponential weight is, times the weight, a bounded path of
each order of the scale of the extended Hessian.  There a bordered operator `d/dt - T + K(t)` is
the bordered weak equation with the lifted term less the rate of the weight, for all bounded
data and not only for those in the closure of the sections.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.weightedPaths e a b`: the paths bounded with a weight.
* `FarTopology.InstantonClosed.Cylinder.orderPath hA a b n`: their bounded paths of order `n`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.isWeak_orderPath`: the equation.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_orderPath_eq`: regularity.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.existsUnique_orderPath`: unique solvability
  for all bounded data.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- **The weighted equation in an order.**  With the term less the rate of the weight, a path
solves in an order exactly when the path behind its image solves without the weight. -/
theorem isWeak_order_weight_iff {n : ℕ} {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    {B B' : ℝ → Completion S →L[ℝ] Completion S}
    (hB' : ∀ t x, (hT.inclusion ^ n) (B' t x) =
      (B t - d t • ContinuousLinearMap.id ℝ (Completion S)) ((hT.inclusion ^ n) x))
    {f v g x : ℝ → Completion S} (hf : ∀ t, (hT.inclusion ^ n) (f t) = Real.exp (φ t) • g t)
    (hv : ∀ t, (hT.inclusion ^ n) (v t) = Real.exp (φ t) • x t) :
    IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' f v ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B g x := by
  rw [isWeak_inclusion_pow_iff hT
    (B := fun t => B t - d t • ContinuousLinearMap.id ℝ (Completion S)) hB']
  simp only [hf, hv]
  exact ⟨fun h => IsWeak.of_expSmul hφ h, fun h => h.expSmul hφ⟩

/-- **Unique solvability in an order of the scale.**  Smooth data of compact support need only be
solved in the order. -/
theorem existsUnique_of_scale {n : ℕ} {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB' : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    {Bp Bm : Completion S →L[ℝ] Completion S}
    {Gp Gm : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S)}
    (hp : IsEndOperator toCompletion (-(toCompletion ∘ₗ T)) Bp Gp)
    (hm : IsEndOperator toCompletion (-(toCompletion ∘ₗ T)) Bm Gm)
    (hBp : ∀ η > 0, ∃ c, ∀ t, c ≤ t → ‖B t - Bp‖ ≤ η)
    (hBm : ∀ η > 0, ∃ c, ∀ t, t ≤ -c → ‖B t - Bm‖ ≤ η)
    {Ψ : P →L[ℝ] (ℝ →ᵇ Completion S)} {Q : (ℝ →ᵇ Completion S) →L[ℝ] Y} {M : P →L[ℝ] Y}
    (hsolve : ∀ (χ : ℝ → ℝ) (c : S), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∀ f : ℝ →ᵇ Completion S, (∀ t, f t = χ t • hT.embed n c) →
      ∃ x : (ℝ →ᵇ Completion S) × P,
        IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' ⇑(f - Ψ x.2) x.1)
    (hy : ∀ y : Y, ∃ x : (ℝ →ᵇ Completion S) × P,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' ⇑(-Ψ x.2) x.1 ∧ Q x.1 + M x.2 = y)
    (hinj : ∀ x : (ℝ →ᵇ Completion S) × P,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' ⇑(-Ψ x.2) x.1 → Q x.1 + M x.2 = 0 → x = 0)
    (w : (ℝ →ᵇ Completion S) × Y) :
    ∃! x : (ℝ →ᵇ Completion S) × P,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2 := by
  set RR : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S) :=
    mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  -- smooth data of compact support with values in the fields are images from the order
  obtain ⟨⟨v, p⟩, hv, -⟩ := exists_solution_of_dense (Y := Fin 0 → ℝ) (Q := 0) (M := 0)
    (Ψ := RR ∘L Ψ) hp hm hBp hBm (D := range fun c : S => (c : Completion S))
    Completion.denseRange_coe (by
      rintro χ _ g y ⟨c, rfl⟩ hχ hsupp hg
      obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hχ.continuous
      set f : ℝ →ᵇ Completion S := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => χ t • hT.embed n c) (hχ.continuous.smul continuous_const) (C * ‖hT.embed n c‖)
        fun t => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
      obtain ⟨⟨v, p⟩, hv⟩ := hsolve χ c hχ hsupp f fun t => rfl
      refine ⟨(RR v, p), ?_, Subsingleton.elim _ _⟩
      convert (isWeak_inclusion_pow_iff hT hB').1 hv using 1
      · funext t
        simp [RR, f, hg, map_sub, map_smul]
        rw [← inclusion_pow_embed_self hT n c]
        simp
      · funext t
        rfl) (RR w.1, 0)
  -- a solution of the image lifts to the order
  obtain ⟨v', -, h1⟩ := exists_lift_of_solvable hT hB' (f' := w.1 - Ψ p) (by
    convert hv using 1
    funext t
    simp [RR])
  obtain ⟨⟨v₀, p₀⟩, h0, hy0⟩ := hy (w.2 - (Q v' + M p))
  refine ⟨(v' + v₀, p + p₀), ⟨?_, ?_⟩, fun x hx => ?_⟩
  · convert h1.add h0 using 1
    · funext t
      simp
      abel
    · funext t
      simp
  · show Q (v' + v₀) + M (p + p₀) = w.2
    rw [map_add, map_add, add_add_add_comm, hy0, add_sub_cancel]
  · refine sub_eq_zero.1 (hinj _ ?_ ?_)
    · convert hx.1.sub (h1.add h0) using 1
      · funext t
        simp
        abel
      · funext t
        simp
    · simp only [Prod.fst_sub, Prod.snd_sub, map_sub, map_add] at hy0 ⊢
      linear_combination (norm := abel) hx.2 - hy0

end Scale

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {a b : ℝ}

variable (e a b) in
/-- The paths of pairs that are bounded with the weight, with all derivatives. -/
def weightedPaths : Submodule ℝ (PairPath M) where
  carrier := {u | IsBddPairPath e fun t => Real.exp (weightExponent a b t) • u t}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, isBddPairPath_exp_smul_iff]
    exact ⟨⟨contMDiff_const, fun _ => contMDiff_const⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩,
      isBoundedBy_zero⟩
  add_mem' := fun {u v} hu hv => by
    simp only [Set.mem_ofPred_eq, isBddPairPath_exp_smul_iff] at hu hv ⊢
    exact ⟨((smoothPaths M).add_mem ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩).1,
      ((smoothPaths M).add_mem ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩).2, hu.2.2.add hu.1 hv.1 hv.2.2⟩
  smul_mem' := fun c u hu => by
    simp only [Set.mem_ofPred_eq, isBddPairPath_exp_smul_iff] at hu ⊢
    exact ⟨((smoothPaths M).smul_mem c ⟨hu.1, hu.2.1⟩).1,
      ((smoothPaths M).smul_mem c ⟨hu.1, hu.2.1⟩).2, hu.2.2.smul hu.1 c⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A weighted path is smooth. -/
theorem weightedPaths_le_smoothPaths : weightedPaths e a b ≤ smoothPaths M :=
  fun _ hu => mem_smoothPaths_of_exp_smul hu

omit [MeasurableSpace M] [BorelSpace M] in
/-- A weighted path as a smooth one. -/
abbrev weightedSmooth (u : weightedPaths e a b) : smoothPaths M :=
  ⟨(u : PairPath M), weightedPaths_le_smoothPaths u.2⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A weighted path times its weight is bounded smooth. -/
theorem isBddPairPath_weightedPaths (u : weightedPaths e a b) :
    IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t :=
  u.2

variable [CompactSpace M] [T2Space M] {A : Form M} (hA : IsConnection A)

variable (a b) in
/-- The bounded path of order `n` of a weighted path. -/
def orderPath (n : ℕ) : weightedPaths e a b →ₗ[ℝ] (ℝ →ᵇ Completion (PairFields e)) where
  toFun u := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (solvableOperator_extendedHessianEnd hA).embed n
      ((isBddPairPath_weightedPaths u).fieldPath t))
    ((isBddPairPath_weightedPaths u).isBddFieldPath_fieldPath hA n 0).continuous
    ((isBddPairPath_weightedPaths u).isBddFieldPath_fieldPath hA n 0).exists_bound.choose
    ((isBddPairPath_weightedPaths u).isBddFieldPath_fieldPath hA n 0).exists_bound.choose_spec
  map_add' u v := BoundedContinuousFunction.ext fun t => by
    show (solvableOperator_extendedHessianEnd hA).embed n _ =
      (solvableOperator_extendedHessianEnd hA).embed n _ +
        (solvableOperator_extendedHessianEnd hA).embed n _
    rw [← map_add]
    exact congrArg _ (toPair_injective (by
      simp only [map_add, IsBddPairPath.toPair_fieldPath]
      exact smul_add _ _ _))
  map_smul' c u := BoundedContinuousFunction.ext fun t => by
    show (solvableOperator_extendedHessianEnd hA).embed n _ =
      c • (solvableOperator_extendedHessianEnd hA).embed n _
    rw [← map_smul]
    exact congrArg _ (toPair_injective (by
      simp only [map_smul, IsBddPairPath.toPair_fieldPath]
      exact smul_comm (Real.exp _) c (_ : Pair M)))

/-- The values of the path of order `n`: the fields times the weight. -/
theorem orderPath_apply (n : ℕ) (u : weightedPaths e a b) (t : ℝ) :
    orderPath a b hA n u t = Real.exp (weightExponent a b t) •
      (solvableOperator_extendedHessianEnd hA).embed n
        (smoothField e (weightedSmooth u) t) := by
  rw [← map_smul]
  exact congrArg ((solvableOperator_extendedHessianEnd hA).embed n)
    (fieldPath_exp_smul (u := weightedSmooth u)
    (isBddPairPath_weightedPaths u) t)

/-- The image in order zero. -/
theorem inclusion_pow_orderPath (n : ℕ) (u : weightedPaths e a b) (t : ℝ) :
    ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (orderPath a b hA n u t) =
      Real.exp (weightExponent a b t) • (smoothField e (weightedSmooth u) t :
        Completion (PairFields e)) := by
  rw [orderPath_apply, map_smul, inclusion_pow_embed_self]

/-- The path of an order determines the weighted path. -/
theorem orderPath_injective (n : ℕ) : Function.Injective (orderPath (e := e) a b hA n) :=
  fun u v h => Subtype.ext (funext fun t => by
    have h' := congrArg (fun g : ℝ →ᵇ Completion (PairFields e) => g t) h
    simp only [orderPath_apply] at h'
    have h'' := (solvableOperator_extendedHessianEnd hA).embed_injective n
      ((smul_right_injective _ (Real.exp_ne_zero _)) h')
    simpa using congrArg toPair h'')

omit [T2Space M] in
/-- A bounded term less the rate of a weight. -/
theorem exists_sub_rate
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (a b : ℝ) :
    ∃ B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)), ∀ t, B₀ t =
      B t - deriv (weightExponent a b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) := by
  obtain ⟨C, hC⟩ := (isBddSmooth_deriv_weightExponent a b 0).exists_bound
  refine ⟨B - BoundedContinuousFunction.ofNormedAddCommGroup _
    (((contDiff_weightExponent a b).continuous_deriv (by simp)).smul continuous_const) C
    fun t => ?_, fun t => rfl⟩
  rw [Pi.smul_apply', norm_smul]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
    ((mul_one _).le.trans (hC t))

/-- The weighted path with the fields of a smooth multiple of compact support of a vector. -/
theorem exists_weightedPath_smul [ConnectedSpace M] (n : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : HasCompactSupport χ) (c : PairFields e) :
    ∃ f : weightedPaths e a b, (∀ t, orderPath a b hA n f t =
      χ t • (solvableOperator_extendedHessianEnd hA).embed n c) ∧
        HasCompactSupport (orderPath a b hA n f) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  have hexp : ∀ t, Real.exp (weightExponent a b t) •
      (Real.exp (-weightExponent a b t) • χ t • c) = χ t • c := fun t => by
    simp [smul_smul, ← mul_assoc, ← Real.exp_add]
  have hχb : ∀ j, IsBddSmooth j χ := isBddSmooth_of_hasCompactSupport hχ hsupp
  have hqb : IsBddFieldPath hT fun t => Real.exp (weightExponent a b t) •
      (Real.exp (-weightExponent a b t) • χ t • c) := fun m j => by
    simp only [hexp, map_smul]
    exact (hχb j).map ((1 : ℝ →L[ℝ] ℝ).smulRight (hT.embed m c))
  set q : ℝ → PairFields e := fun t => Real.exp (-weightExponent a b t) • χ t • c
  have hf : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • toPair (q t) := by
    simpa only [← map_smul] using isBddPairPath_toPair hA hqb
  suffices h : ∀ t, orderPath a b hA n ⟨fun t => toPair (q t), hf⟩ t = χ t • hT.embed n c by
    exact ⟨_, h, hsupp.mono fun t ht hc => ht (by rw [h, hc, zero_smul])⟩
  intro t
  rw [orderPath_apply, show smoothField e (weightedSmooth ⟨fun t => toPair (q t), hf⟩) t = q t from
    toPair_injective (toPair_smoothField _ t), ← map_smul, hexp, map_smul]

namespace IsZeroOrderPath

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {n : ℕ} {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- The lift to an order of the term less the rate of a weight. -/
theorem exists_weightTerm (hK : IsZeroOrderPath hA K B) (hn : 2 ≤ n) (a b : ℝ) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)), ∀ t x,
      ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (B' t x) =
        (B t - deriv (weightExponent a b) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
          (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x) := by
  obtain ⟨Bs, hBs, hB⟩ := hK.exists_lifts
  have h := (hBs n hn 0).sub ((isBddSmooth_deriv_weightExponent a b 0).map
    ((1 : ℝ →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℝ (Completion (PairFields e)))))
  obtain ⟨C, hC⟩ := h.exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ h.continuous C hC, fun t x => ?_⟩
  show ((solvableOperator_extendedHessianEnd hA).inclusion ^ n)
    (Bs n t x - deriv (weightExponent a b) t • x) = B t _ - deriv (weightExponent a b) t • _
  rw [map_sub, map_smul, hB n hn t x]
  rfl

variable {D : PairPath M → PairPath M}
  (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
    toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))
  (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (B' t x) =
    (B t - deriv (weightExponent a b) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x))

include hD hB'

/-- **The equation in an order.** -/
theorem isWeak_orderPath [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {u f : weightedPaths e a b} (h : D u = (f : PairPath M)) :
    IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B'
      (orderPath a b hA n f) (orderPath a b hA n u) := by
  exact (isWeak_order_weight_iff (solvableOperator_extendedHessianEnd hA)
    (fun t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt) hB'
    (inclusion_pow_orderPath hA n f) (inclusion_pow_orderPath hA n u)).2
    (hK.isWeak_smoothField hA hD (u := weightedSmooth u) (f := weightedSmooth f)
      (isBddPairPath_weightedPaths u) h)

/-- **Regularity.**  A bounded solution with the data of a weighted path is one. -/
theorem exists_orderPath_eq [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    (f : weightedPaths e a b) {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B'
      (orderPath a b hA n f) v) :
    ∃ u : weightedPaths e a b, D u = (f : PairPath M) ∧ orderPath a b hA n u = v := by
  set x : ℝ → Completion (PairFields e) := fun t => Real.exp (-weightExponent a b t) •
    ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (v t)
  have hex : ∀ t, ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (v t) =
      Real.exp (weightExponent a b t) • x t := fun t => by
    simp [x, smul_smul, ← Real.exp_add]
  obtain ⟨u, hu, hDu, hux⟩ := hK.exists_weightedSolution hA hD (f := weightedSmooth f)
    (isBddPairPath_weightedPaths f) (x := x)
    ⟨((contDiff_weightExponent a b).continuous.neg.rexp).smul
        (((solvableOperator_extendedHessianEnd hA).inclusion ^ n).continuous.comp v.continuous),
      ‖(solvableOperator_extendedHessianEnd (e := e) hA).inclusion ^ n‖ * ‖v‖, fun t =>
        (congrArg norm (hex t)).ge.trans (ContinuousLinearMap.le_of_opNorm_le_of_le _ le_rfl
          (v.norm_coe_le_norm t))⟩
    ((isWeak_order_weight_iff (solvableOperator_extendedHessianEnd hA)
      (fun t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt) hB'
      (inclusion_pow_orderPath hA n f) hex).1 hv)
  refine ⟨⟨u, hu⟩, hDu, BoundedContinuousFunction.ext fun t =>
    (solvableOperator_extendedHessianEnd hA).injective_inclusion_pow n ?_⟩
  rw [inclusion_pow_orderPath, hex, ← hux t]

/-- A solution of the bordered operator solves the bordered equation in the order. -/
theorem isWeak_extend [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {μ ν : ℕ} {ψ : Fin μ → weightedPaths e a b} {Qf : PairPath M → Fin ν → ℝ}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin ν → ℝ)}
    (hQ : ∀ u : weightedPaths e a b, Q (orderPath a b hA n u) = Qf u)
    {N : Matrix (Fin ν) (Fin μ) ℝ} {Ψ : (Fin μ → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hΨ : ∀ p, Ψ p = orderPath a b hA n (∑ j, p j • ψ j))
    {Mc : (Fin μ → ℝ) →L[ℝ] (Fin ν → ℝ)} (hM : ∀ p, Mc p = N.mulVec p)
    (u f : weightedPaths e a b) (p : Fin μ → ℝ) (y : Fin ν → ℝ)
    (h : Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
      ((f : PairPath M), y)) :
    IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B'
        ⇑(orderPath a b hA n f - Ψ p) (orderPath a b hA n u) ∧
      Q (orderPath a b hA n u) + Mc p = y := by
  refine ⟨?_, by rw [hQ, hM]; exact congrArg Prod.snd h⟩
  rw [hΨ, ← map_sub]
  refine hK.isWeak_orderPath hA hD hB' ?_
  have h1 : D (u : PairPath M) + ∑ j, p j • (ψ j : PairPath M) = f := congrArg Prod.fst h
  simp [← h1]

/-- A bounded homogeneous solution of the bordered equation in the order is trivial if the
bordered operator has only the trivial weighted one. -/
theorem eq_zero_of_extend [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {μ ν : ℕ} {ψ : Fin μ → weightedPaths e a b} {Qf : PairPath M → Fin ν → ℝ}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin ν → ℝ)}
    (hQ : ∀ u : weightedPaths e a b, Q (orderPath a b hA n u) = Qf u)
    {N : Matrix (Fin ν) (Fin μ) ℝ} {Ψ : (Fin μ → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hΨ : ∀ p, Ψ p = orderPath a b hA n (∑ j, p j • ψ j))
    {Mc : (Fin μ → ℝ) →L[ℝ] (Fin ν → ℝ)} (hM : ∀ p, Mc p = N.mulVec p)
    (hinj : ∀ (u : weightedPaths e a b) (p : Fin μ → ℝ),
      Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) = 0 → u = 0 ∧ p = 0)
    (x : (ℝ →ᵇ Completion (PairFields e)) × (Fin μ → ℝ))
    (hv : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B' ⇑(-Ψ x.2) x.1)
    (hy : Q x.1 + Mc x.2 = 0) : x = 0 := by
  obtain ⟨v, p⟩ := x
  obtain ⟨u, hDu, huv⟩ := hK.exists_orderPath_eq hA hD hB' (-∑ j, p j • ψ j) (v := v)
    (by simpa [hΨ] using hv)
  have hv' : v = orderPath a b hA n u := huv.symm
  obtain ⟨hu0, hp0⟩ := hinj u p (Prod.ext (by simp [Border.extend, hDu])
    (by rw [hv', hQ, hM] at hy; exact hy))
  rw [hv', hu0, hp0]
  simp

/-- Weighted solutions solve the data of compact support in the order. -/
theorem exists_solution_smul [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {μ ν : ℕ} {ψ : Fin μ → weightedPaths e a b} {Qf : PairPath M → Fin ν → ℝ}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin ν → ℝ)}
    (hQ : ∀ u : weightedPaths e a b, Q (orderPath a b hA n u) = Qf u)
    {N : Matrix (Fin ν) (Fin μ) ℝ} {Ψ : (Fin μ → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hΨ : ∀ p, Ψ p = orderPath a b hA n (∑ j, p j • ψ j))
    {Mc : (Fin μ → ℝ) →L[ℝ] (Fin ν → ℝ)} (hM : ∀ p, Mc p = N.mulVec p)
    (hsolve : ∀ (f : weightedPaths e a b), HasCompactSupport (orderPath a b hA n f) →
      ∀ y, ∃ (u : weightedPaths e a b) (p : Fin μ → ℝ),
        Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
          ((f : PairPath M), y))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (c : PairFields e)
    {g : ℝ →ᵇ Completion (PairFields e)}
    (hg : ∀ t, g t = χ t • (solvableOperator_extendedHessianEnd hA).embed n c) :
    ∃ x : (ℝ →ᵇ Completion (PairFields e)) × (Fin μ → ℝ),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B' ⇑(g - Ψ x.2) x.1 := by
  obtain ⟨f, hf, hfs⟩ := exists_weightedPath_smul (e := e) (a := a) (b := b) hA n hχ hsupp c
  obtain ⟨u, p, hu⟩ := hsolve f hfs 0
  refine ⟨(orderPath a b hA n u, p), ?_⟩
  rw [show g = orderPath a b hA n f from
    BoundedContinuousFunction.ext fun t => (hg t).trans (hf t).symm]
  exact (hK.isWeak_extend hA hD hB' hQ hΨ hM u f p 0 hu).1

/-- Weighted solutions solve the data of the border in the order. -/
theorem exists_solution_border [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {μ ν : ℕ} {ψ : Fin μ → weightedPaths e a b} {Qf : PairPath M → Fin ν → ℝ}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin ν → ℝ)}
    (hQ : ∀ u : weightedPaths e a b, Q (orderPath a b hA n u) = Qf u)
    {N : Matrix (Fin ν) (Fin μ) ℝ} {Ψ : (Fin μ → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hΨ : ∀ p, Ψ p = orderPath a b hA n (∑ j, p j • ψ j))
    {Mc : (Fin μ → ℝ) →L[ℝ] (Fin ν → ℝ)} (hM : ∀ p, Mc p = N.mulVec p)
    (hsolve : ∀ (f : weightedPaths e a b), HasCompactSupport (orderPath a b hA n f) →
      ∀ y, ∃ (u : weightedPaths e a b) (p : Fin μ → ℝ),
        Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
          ((f : PairPath M), y))
    (y : Fin ν → ℝ) :
    ∃ x : (ℝ →ᵇ Completion (PairFields e)) × (Fin μ → ℝ),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B' ⇑(-Ψ x.2) x.1 ∧
        Q x.1 + Mc x.2 = y := by
  obtain ⟨u, p, hu⟩ := hsolve 0 (by simpa using HasCompactSupport.zero) y
  refine ⟨(orderPath a b hA n u, p), ?_⟩
  have h := hK.isWeak_extend hA hD hB' hQ hΨ hM u 0 p y hu
  rw [map_zero, zero_sub] at h
  exact h

/-- **Unique solvability for all bounded data.**  Let a border with weighted vectors act on the
bounded paths of the order as `Q`.  If the ends have end operators after the weight, every
weighted path of compact support and every data of the border have weighted solutions, and only
the trivial one is homogeneous, then the bordered equation in the order has exactly one solution
for all data. -/
theorem existsUnique_orderPath [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Gp Gm : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hp : IsEndOperator toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bp Gp)
    (hm : IsEndOperator toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) Bm Gm)
    (hBp : ∀ η > 0, ∃ c, ∀ t, c ≤ t →
      ‖B t - deriv (weightExponent a b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) - Bp‖ ≤ η)
    (hBm : ∀ η > 0, ∃ c, ∀ t, t ≤ -c →
      ‖B t - deriv (weightExponent a b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) - Bm‖ ≤ η)
    {μ ν : ℕ} {ψ : Fin μ → weightedPaths e a b} {Qf : PairPath M → Fin ν → ℝ}
    {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin ν → ℝ)}
    (hQ : ∀ u : weightedPaths e a b, Q (orderPath a b hA n u) = Qf u)
    {N : Matrix (Fin ν) (Fin μ) ℝ} {Ψ : (Fin μ → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hΨ : ∀ p, Ψ p = orderPath a b hA n (∑ j, p j • ψ j))
    {Mc : (Fin μ → ℝ) →L[ℝ] (Fin ν → ℝ)} (hM : ∀ p, Mc p = N.mulVec p)
    (hsolve : ∀ (f : weightedPaths e a b), HasCompactSupport (orderPath a b hA n f) →
      ∀ y, ∃ (u : weightedPaths e a b) (p : Fin μ → ℝ),
        Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
          ((f : PairPath M), y))
    (hinj : ∀ (u : weightedPaths e a b) (p : Fin μ → ℝ),
      Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) = 0 → u = 0 ∧ p = 0)
    (w : (ℝ →ᵇ Completion (PairFields e)) × (Fin ν → ℝ)) :
    ∃! x : (ℝ →ᵇ Completion (PairFields e)) × (Fin μ → ℝ),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B' ⇑(w.1 - Ψ x.2) x.1 ∧
        Q x.1 + Mc x.2 = w.2 := by
  obtain ⟨B₀, hB₀⟩ := exists_sub_rate B a b
  refine existsUnique_of_scale (solvableOperator_extendedHessianEnd hA) (B := B₀) (B' := B')
    (fun t x => (hB' t x).trans (by rw [hB₀])) hp hm (by simpa only [hB₀] using hBp)
    (by simpa only [hB₀] using hBm) ?_ ?_ ?_ w
  · exact fun χ c hχ hsupp g hg =>
      hK.exists_solution_smul hA hD hB' hQ hΨ hM hsolve hχ hsupp c hg
  · exact hK.exists_solution_border hA hD hB' hQ hΨ hM hsolve
  · exact fun x => hK.eq_zero_of_extend hA hD hB' hQ hΨ hM hinj x

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder

end
