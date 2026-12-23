/-
Connections on the product of the line with a three-manifold which are flat far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CriticalForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NeckIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Held.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionLinearization

/-!
# Flat ends

A connection on the product of the line with a closed three-manifold, which does not depend on time
far out on both sides and is flat there, is bounded, and its energy is finite.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_norm_le_of_isConstantAt`
* `FurtherProofs.PropertyP.IsProductPart.eventually_curvature_eq_zero`
* `FurtherProofs.PropertyP.integrable_energyDensity_of_eventually`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [Nonempty N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A : Fin 4 → M → ℍ[ℝ]} {γ γ' : Fin 3 → N → ℍ[ℝ]}

/-- **The energy density** of a connection which is flat outside a compact set is integrable. -/
theorem integrable_energyDensity_of_eventually [T2Space M] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A)
    (h : ∀ᶠ x in cocompact M, ∀ i k, curvature he A i k x = 0) :
    Integrable (energyDensity he A) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine hA.continuous_energyDensity.integrable_of_hasCompactSupport
    (hasCompactSupport_iff_eventuallyEq.2 ?_)
  rw [coclosedCompact_eq_cocompact]
  filter_upwards [h] with x hx
  simp [energyDensity, hx]

/-- Connections which do not depend on time far out are flat there, if their limit is flat. -/
private theorem exists_forall_curvature_eq_zero (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hγ : ∀ i, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (γ i))
    (hγ0 : ∀ i k y, curvature hf γ i k y = 0) (hγA : ∀ᶠ t in atTop, IsConstantAt R j A γ t) :
    ∃ b, ∀ x, b < τ x → ∀ i k, curvature he A i k x = 0 := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hγA
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_isProductEnd (b - 1)
  have h1 : ∀ t, 1 ≤ t → IsConstantAt R j₁ A γ t := fun t ht => by
    have h2 := hb (t + (b - 1)) (by linarith)
    simp only [IsConstantAt, productForm, hj₁] at h2 ⊢
    exact h2
  refine ⟨b, fun x hx i k => ?_⟩
  have hx' : 1 < τ x - (b - 1) := by linarith
  obtain ⟨y, hy⟩ := h₁.exists_eq (one_pos.trans hx')
  have h2 := fun i => curvature_productForm_of_isConstantAt hf hγ h1 hx' y i
  have h3 := h₁.energyDensity_productForm (A := A) hf he (p := (τ x - (b - 1), y))
    (one_pos.trans hx') fun i => (hA i).mdifferentiable (by simp) _
  have h4 := sq_norm_curvature_le he A i k x
  rw [← hy, ← h3] at h4
  simp only [energyDensity, h2, hγ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Finset.sum_const_zero] at h4
  rw [← hy]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h4.antisymm (sq_nonneg _)))

variable (h : IsProductPart G f e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ)
  (hA : IsConnection I q A) (hγ : IsConnection J q γ) (hγ' : IsConnection J q γ')
  (hγA : ∀ᶠ t in atTop, IsConstantAt R j A γ t) (hγA' : ∀ᶠ t in atBot, IsConstantAt R j A γ' t)
include h he hA hγ hγ' hγA hγA'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [T2Space N] in
/-- **Connections which do not depend on time far out** are bounded. -/
theorem IsProductPart.exists_norm_le_of_isConstantAt : ∃ L : ℝ, ∀ i x, ‖A i x‖ ≤ L := by
  obtain ⟨σ, hσ, -, hσt, -⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨j', h', hj'⟩ := h.exists_neg
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_isProductEnd 1
  obtain ⟨j₂, h₂, hj₂⟩ := h'.exists_isProductEnd 1
  have h0 : ∀ t z, ‖toForm (A - A) z‖ ≤ 0 * Real.exp (-(1 * |t|)) := fun t z => by
    rw [sub_self, zero_mul]
    exact (norm_eq_zero.2 (PiLp.ext fun i => rfl)).le
  exact hσt.exists_norm_le_of_hasFormLimit h₁ h₂ hσ hA hγ hγ'.neg
    (h.hasFormLimit h₁ hj₁ hγA one_pos fun z => h0 _ z) (h'.hasFormLimit h₂ hj₂
      ((tendsto_neg_atTop_atBot.eventually hγA').mono fun _ h3 => h3.neg hj') one_pos
        fun z => h0 _ z)

/-- **Connections which do not depend on time far out** and whose limits are flat are flat outside a
compact set. -/
theorem IsProductPart.eventually_curvature_eq_zero {hf : IsLocalFrameOn J E' ∞ f univ}
    (hγ0 : ∀ i k y, curvature hf γ i k y = 0) (hγ0' : ∀ i k y, curvature hf γ' i k y = 0) :
    ∀ᶠ x in cocompact M, ∀ i k, curvature he A i k x = 0 := by
  obtain ⟨j', h', hj'⟩ := h.exists_neg
  obtain ⟨b, hb⟩ := exists_forall_curvature_eq_zero h hf he (fun i => (hA i).1) (fun i => (hγ i).1)
    hγ0 hγA
  obtain ⟨b', hb'⟩ := exists_forall_curvature_eq_zero h' (isLocalFrameOn_neg_fun hf) he
    (fun i => (hA i).1) (fun i => (hγ'.neg i).1)
    (fun i k y => (curvature_neg_frame hf _ γ' _ _ _).trans (hγ0' i k y))
    ((tendsto_neg_atTop_atBot.eventually hγA').mono fun _ h3 => h3.neg hj')
  filter_upwards [(h.isExhaustion.isCompact_le √(1 + max |b| |b'| ^ 2)).compl_mem_cocompact]
    with x hx
  have h1 : max |b| |b'| < |τ x| := by
    by_contra! h1
    refine hx (Real.sqrt_le_sqrt (add_le_add_right ?_ 1))
    exact sq_le_sq.2 (h1.trans (le_abs_self _))
  rcases lt_abs.1 h1 with h4 | h4
  · exact hb x ((le_abs_self b).trans_lt ((le_max_left _ _).trans_lt h4))
  · exact hb' x ((le_abs_self b').trans_lt ((le_max_right _ _).trans_lt h4))

end FurtherProofs.PropertyP
