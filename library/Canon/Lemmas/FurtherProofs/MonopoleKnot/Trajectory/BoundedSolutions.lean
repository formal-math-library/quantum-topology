/-
Bounded solutions of the linear equation along a path, with a condition.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.DetectedCokernel
import Canon.Lemmas.Analysis.SemilinearFlow.OrderZero
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Onto
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Primitive

/-!
# Bounded solutions along a path

Let the path `p` converge exponentially to `x` and `y`, let the operators `T - K x` and `T - K y`
have no kernel, and let the adjoint equation along the path have no decaying solutions.  Then
`v' = f + T v - K(p t) v` has a bounded solution for each bounded `f`, in every order.  Linear
conditions make it unique if they do so for the decaying solutions of the equation with `f = 0`.

## Main result

* `FurtherProofs.MonopoleKnot.IsExponentialPath.existsUnique_isSolution`
-/

open Filter Function Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (HasSmoothCore IsBoundedTerm IsDiagonal IsEigenvalueAt
  IsOrderZero SolvesPath weightedPaths)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v)

include hb

/-- The diagonal operator on smooth vectors. -/
theorem inner_of_isDiagonal (hT : SolvableOperator T) {x p : Completion S}
    (h : IsDiagonal b lam x p) (u : S) : ⟪p, (u : Completion S)⟫ = -⟪x, (T u : Completion S)⟫ := by
  refine (b.hasSum_inner_mul_inner p u).unique ?_
  rw [← inner_neg_right]
  refine (b.hasSum_inner_mul_inner x _).congr_fun fun k => ?_
  obtain ⟨v, hv, hTv⟩ := hb k
  have h1 := h k
  have h2 : ⟪b k, (T u : Completion S)⟫ = -lam k * ⟪b k, (u : Completion S)⟫ := by
    rw [hv, Completion.inner_coe, Completion.inner_coe, ← hT.isSymmetric, hTv, real_inner_smul_left]
  rw [inner_neg_right, h2, real_inner_comm, h1, real_inner_comm (b k) x]
  ring

/-- If `T - Q` has no kernel, no eigenvalue of `- T + Q` is imaginary. -/
theorem not_isEigenvalueAt_extension (hc : HasSmoothCore hT) {Q : End ℝ S}
    (hQ : IsBoundedTerm hT Q) (hs : Q.IsSymmetric) (hinj : Injective (T - Q)) (τ : ℝ) :
    ¬ IsEigenvalueAt b lam hQ.extension 0 τ := by
  rintro ⟨x, y, p, q, h0, hp, hq, h1, h2⟩
  obtain ⟨ι', b', e, μ, heb, heig, hμ, -⟩ := exists_endBasis hc hQ hs hinj
  have key {x p : Completion S} (hp : IsDiagonal b lam x p) (k : ι') :
      ⟪p + hQ.extension x, b' k⟫ = μ k * ⟪x, b' k⟫ := by
    rw [← real_inner_smul_right, ← heig k, inner_add_left, inner_add_right, ← heb k,
      hQ.inner_extension hs]
    simp only [toCompletion_apply, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right]
    rw [inner_of_isDiagonal hb hT hp]
  have h3 (k : ι') : ⟪x, b' k⟫ = 0 ∧ ⟪y, b' k⟫ = 0 := by
    have h4 := key hp k
    have h5 := key hq k
    rw [h1, zero_smul, zero_sub, inner_neg_left, real_inner_smul_left] at h4
    rw [h2, zero_smul, zero_add, real_inner_smul_left] at h5
    have h6 : 0 < μ k ^ 2 := by have := hμ k; positivity
    constructor
    · have : (μ k ^ 2 + τ ^ 2) * ⟪x, b' k⟫ = 0 := by linear_combination -μ k * h4 + τ * h5
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    · have : (μ k ^ 2 + τ ^ 2) * ⟪y, b' k⟫ = 0 := by linear_combination -μ k * h5 - τ * h4
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have h4 {x : Completion S} (h : ∀ k, ⟪x, b' k⟫ = 0) : x = 0 :=
    InstantonKnot.eq_of_forall_inner_basis (b := b') fun k => by
      rw [real_inner_comm, h, inner_zero_right]
  exact h0 ⟨h4 fun k => (h3 k).1, h4 fun k => (h3 k).2⟩

variable (hc : HasSmoothCore hT) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)

include hc hfin

/-- Bounded solutions of the equation without right side are smooth and decay, if no eigenvalue of
the limits is imaginary. -/
theorem exists_mem_weightedPaths_of_isSolution {K : ℝ → End ℝ S}
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hB : IsOrderZero hT K B)
    {B₀ B₁ : Completion S →L[ℝ] Completion S} (h₀ : Tendsto B atBot (𝓝 B₀))
    (h₁ : Tendsto B atTop (𝓝 B₁)) (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ)
    (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) {v : ℝ →ᵇ Completion S}
    (hs : IsSolution b lam (fun t => -B t (v t)) v) :
    ∃ r > 0, ∃ q ∈ weightedPaths hT (-r) r, SolvesPath T K 0 q ∧
      ∀ t, (q t : Completion S) = v t := by
  obtain ⟨r, hr, -, hv⟩ := SemilinearFlow.exists_mem_weightedBounded hfin B.continuous h₀ h₁ hB₀ hB₁
    one_pos (f := 0) (zero_mem _) (by simpa using hs)
  refine ⟨r, hr, hB.exists_mem_weightedPaths hc (zero_mem _) hv ?_⟩
  choose w hw hw' using hb
  have h2 := IsSolution.isWeak (i := toCompletion) (A := -(toCompletion ∘ₗ T)) (e := w)
    (f := -mulOp B v) (fun k => (hw k).symm)
    (fun k => by simp [hw', hw, ← Completion.coe_neg, ← Completion.coe_smul])
    (fun x y => by simp [hT.isSymmetric x y]) hs
  convert h2.change B using 1
  funext t
  simp

namespace IsExponentialPath

variable {x y : S} {p : ℝ → S} (h : IsExponentialPath hT x y p) {K : S → End ℝ S}
  (hK : IsSmoothTerm hT K) (hx : Injective (T - K x)) (hy : Injective (T - K y))
  (h0 : ∀ r > 0, ∀ g ∈ weightedPaths hT (-r) r, SolvesPath T (fun t => K (p (-t))) 0 g → g = 0)
  {m : ℕ} {L : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
  (hL : ∀ t u, L t (hT.embed m u) = hT.embed m (K (p t) u)) {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {ℓ : (ℝ →ᵇ Completion S) →L[ℝ] V}
  (h1 : ∀ c, ∃ r > 0, ∃ v ∈ weightedPaths hT (-r) r, SolvesPath T (fun t => K (p t)) 0 v ∧
    ∀ w : ℝ →ᵇ Completion S, (∀ t, w t = hT.embed m (v t)) → ℓ w = c)
  (h2 : ∀ r > 0, ∀ v ∈ weightedPaths hT (-r) r, SolvesPath T (fun t => K (p t)) 0 v →
    ∀ w : ℝ →ᵇ Completion S, (∀ t, w t = hT.embed m (v t)) → ℓ w = 0 → v = 0)

include h hK hx hy h0 hL h1 h2

/-- **Bounded solutions with conditions.** The equation along the path has exactly one bounded
solution with a given value of `ℓ`, if this holds for the decaying solutions of the equation without
right side. -/
theorem existsUnique_isSolution (f : ℝ →ᵇ Completion S) (c : V) :
    ∃! v : ℝ →ᵇ Completion S, IsSolution b lam (f - mulOp L v) v ∧ ℓ v = c := by
  obtain ⟨B, hB, κ, hκ, C, hm, hp⟩ := h.exists_isOrderZero hK
  have hB₀ := not_isEigenvalueAt_extension hb hc (hK.isBoundedTerm x) (hK.isSymmetric x) hx
  have hB₁ := not_isEigenvalueAt_extension hb hc (hK.isBoundedTerm y) (hK.isSymmetric y) hy
  have hBt (t : ℝ) : B t = (hK.isBoundedTerm (p t)).extension :=
    ContinuousLinearMap.ext fun v => by
      induction v using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih u => rw [hB.apply_coe, IsBoundedTerm.extension_coe]
  have hl₀ : Tendsto B atBot (𝓝 (hK.isBoundedTerm x).extension) :=
    (hK.tendsto_extension (h.tendsto_atBot 2)).congr fun t => (hBt t).symm
  have hl₁ : Tendsto B atTop (𝓝 (hK.isBoundedTerm y).extension) :=
    (hK.tendsto_extension (h.tendsto_atTop 2)).congr fun t => (hBt t).symm
  have hR := hT.injective_inclusion_pow m
  obtain ⟨ρ, hρ⟩ := SemilinearFlow.exists_inner_inclusion_pow (hT := hT) hb m
  have hLB (t : ℝ) (v : Completion S) : (hT.inclusion ^ m) (L t v) =
      B t ((hT.inclusion ^ m) v) :=
    congrFun ((hT.denseRange_embed m).equalizer ((hT.inclusion ^ m) ∘L L t).continuous
      (B t ∘L hT.inclusion ^ m).continuous (funext fun u => by
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
        rw [hL, inclusion_pow_embed_self, inclusion_pow_embed_self, hB.apply_coe])) v
  -- there are no obstructions in order zero
  have hadj (t : ℝ) : ContinuousLinearMap.adjoint (B t) = B t :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => by
      rw [hBt, (hK.isBoundedTerm (p t)).inner_extension (hK.isSymmetric _)]).symm
  have hA (g : ℝ →ᵇ Completion S)
      (hg : IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) g) : g = 0 := by
    obtain ⟨r, hr, q, hq, hqs, hqg⟩ := exists_mem_weightedPaths_of_isSolution hb hc hfin
      (isOrderZero_comp_neg hB) (hl₁.comp tendsto_neg_atBot_atTop)
      (hl₀.comp tendsto_neg_atTop_atBot) hB₁ hB₀ (v := g.compContinuous ⟨_, continuous_neg⟩)
      fun k t => by
        refine ((hg k (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
        simp only [hadj, Pi.neg_apply, BoundedContinuousFunction.compContinuous_apply,
          ContinuousMap.coe_mk, inner_neg_right]
        ring
    have h3 := h0 r hr q hq hqs
    ext t
    have h4 := hqg (-t)
    rw [h3, Pi.zero_apply, Completion.coe_zero] at h4
    simpa using h4.symm
  -- a solution
  obtain ⟨_, v, hv⟩ := SemilinearFlow.exists_isSolution_of_detects hfin hB₀ hB₁ hκ hm hp (P := ℝ)
    (A := 0) (fun _ _ g _ hg _ => hA g hg) (mulOp (.const ℝ (hT.inclusion ^ m)) f)
  obtain ⟨w, -, hw⟩ := SemilinearFlow.exists_isSolution_order hfin hR hρ hLB (f := f) (v := v)
    (by simpa using hv)
  -- a solution without right side
  obtain ⟨r, hr, v₁, hv₁, hs₁, hc₁⟩ := h1 (c - ℓ w)
  obtain ⟨v₁', -, hd₁⟩ := InstantonKnot.exists_derivative hc hv₁
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_embed_le_exp hr hv₁ m
  have hb₁ (t : ℝ) : ‖hT.embed m (v₁ t)‖ ≤ C₁ :=
    (hC₁ t).trans (mul_le_of_le_one_right hC₁0 (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le) (abs_nonneg t))))
  let w₁ : ℝ →ᵇ Completion S := .ofNormedAddCommGroup (fun t => hT.embed m (v₁ t))
    (contDiff_embed_of_mem hv₁ m).continuous C₁ hb₁
  have hw₁ : IsSolution b lam (fun t => -L t (w₁ t)) w₁ := by
    refine Eq.mp (congrArg (IsSolution b lam · w₁) (funext fun t => ?_))
      (SemilinearFlow.isSolution_embed hb (hd₁ m))
    have h3 : v₁' t = 0 + T (v₁ t) - K (p t) (v₁ t) := by
      refine Completion.coe_injective S ((hd₁ 0 t).unique ?_)
      exact hs₁ t
    have h4 : L t (w₁ t) = hT.embed m (K (p t) (v₁ t)) := hL t (v₁ t)
    rw [h3, h4, ← map_neg]
    congr 1
    abel
  obtain ⟨u, hu, hw'⟩ : ∃ u : ℝ →ᵇ Completion S, (∀ t, u t = w t + w₁ t) ∧ ℓ u = c :=
    ⟨w + w₁, fun _ => rfl, by rw [map_add, hc₁ w₁ fun _ => rfl, add_sub_cancel]⟩
  have hus : IsSolution b lam (f - mulOp L u) u := by
    rw [show ⇑u = ⇑w + ⇑w₁ from funext hu]
    refine Eq.mp (congrArg (IsSolution b lam · _) (funext fun t => ?_)) (hw.add hw₁)
    simp only [Pi.add_apply, Pi.sub_apply, mulOp_apply, hu, map_add]
    abel
  refine ⟨u, ⟨hus, hw'⟩, fun v' hv' => ?_⟩
  -- the difference of two solutions is smooth
  obtain ⟨r, hr, q, hq, hqs, hqd⟩ := exists_mem_weightedPaths_of_isSolution hb hc hfin hB hl₀ hl₁
    hB₀ hB₁ (v := mulOp (.const ℝ (hT.inclusion ^ m)) (v' - u)) fun k t => by
      simp only [mulOp_apply, BoundedContinuousFunction.const_apply, hρ]
      refine ((hv'.1.sub hus k t).const_mul (ρ k)).congr_deriv ?_
      rw [← hLB, inner_neg_right, hρ]
      simp only [Pi.sub_apply, mulOp_apply, BoundedContinuousFunction.coe_sub, map_sub,
        inner_sub_right]
      ring
  have h3 (t : ℝ) : (v' - u) t = hT.embed m (q t) := hR (by
    rw [inclusion_pow_embed_self, hqd]
    rfl)
  have h4 := h2 r hr q hq hqs _ h3 (by rw [map_sub, hv'.2, hw', sub_self])
  refine sub_eq_zero.1 (BoundedContinuousFunction.ext fun t => ?_)
  rw [h3, h4, Pi.zero_apply, map_zero]
  rfl

end IsExponentialPath

end FurtherProofs.MonopoleKnot
