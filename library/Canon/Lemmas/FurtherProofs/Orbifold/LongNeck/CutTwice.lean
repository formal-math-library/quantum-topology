/-
Cutting off twice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutJets

/-!
# Cutting off twice

The product of two cut-offs which live on three orbifolds is a cut-off on the first and the last.
On a single orbifold to cut off is to multiply.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.self`: a cut-off on one orbifold.
* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.cutLp_cutLp_eq`,
  `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.cutJets_cutJets_eq`: cutting off twice.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

namespace MetricFrame.IsSharedCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁] [OrbifoldSpace I₁ N₁]
  [MeasurableSpace N₁] [BorelSpace N₁] [I₁.Boundaryless] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂]
  [OrbifoldSpace I₂ N₂] [MeasurableSpace N₂] [BorelSpace N₂] [I₂.Boundaryless] {n : ℕ}
  {T : MetricFrame I M n} {T₁ : MetricFrame I₁ N₁ n} {T₂ : MetricFrame I₂ N₂ n}
  {j : OpenPartialHomeomorph N₁ M} {j₂ : OpenPartialHomeomorph N₂ N₁}
  {j₃ : OpenPartialHomeomorph N₂ M} {δ δ₂ δ₃ : ℝ} {χ : N₁ → ℝ} {χ' : M → ℝ} {χ₂ : N₂ → ℝ}
  {χ₂' : N₁ → ℝ} {χ₃ : N₂ → ℝ} {χ₃' : M → ℝ}

omit [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace N₁] [BorelSpace N₁]
  [I₁.Boundaryless] in
/-- **A cut-off on one orbifold.** -/
protected theorem self (hχ : IsSmoothFunction I₁ χ) (h1 : ∀ x, |χ x| ≤ 1) (hδ : 0 ≤ δ)
    (h : ∀ x, ∑ i, T₁.frameDeriv i χ x ^ 2 ≤ δ ^ 2) :
    T₁.IsSharedCutoff T₁ (.refl N₁) δ χ χ where
  toIsIdentification := (MetricBundle.trivial T₁ ℝ).isIdentification_refl.toIsIdentification
  contMDiff := hχ
  contMDiff' := hχ
  tsupport_subset := subset_univ _
  tsupport_subset' := subset_univ _
  apply_eq _ _ := rfl
  abs_le := h1
  nonneg := hδ
  sum_sq_frameDeriv_le := h

variable [I.Boundaryless] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Cutting off square integrable functions twice.** -/
theorem cutLp_cutLp_eq (h : T₁.IsSharedCutoff T j δ χ χ') (h₂ : T₂.IsSharedCutoff T₁ j₂ δ₂ χ₂ χ₂')
    (h₃ : T₂.IsSharedCutoff T j₃ δ₃ χ₃ χ₃') (hχ : ∀ x, χ₂ x * χ (j₂ x) = χ₃ x)
    (hj : ∀ x, χ₃ x ≠ 0 → j (j₂ x) = j₃ x) (f : Lp W 2 T.volume) :
    h₂.cutLp W (h.cutLp W f) = h₃.cutLp W f := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp_cutLp h₂ f, h₃.coeFn_cutLp f] with x h1 h2
  rw [h1, h2, hχ]
  by_cases hx : χ₃ x = 0
  · rw [hx, zero_smul, zero_smul]
  · rw [hj x hx]

/-- Nothing is left if the product of the cut-offs vanishes. -/
theorem cutLp_cutLp_eq_zero (h : T₁.IsSharedCutoff T j δ χ χ')
    (h₂ : T₂.IsSharedCutoff T₁ j₂ δ₂ χ₂ χ₂') (hχ : ∀ x, χ₂ x * χ (j₂ x) = 0)
    (f : Lp W 2 T.volume) : h₂.cutLp W (h.cutLp W f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp_cutLp h₂ f, Lp.coeFn_zero W 2 T₂.volume] with x h1 h2
  rw [h1, h2, hχ, zero_smul, Pi.zero_apply]

variable [T2Space N₁] [T2Space N₂] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V}

/-- **Cutting off sections of class `L²_1` twice.** -/
theorem cutJets_cutJets_eq (h : T₁.IsSharedCutoff T j δ χ χ')
    (h₂ : T₂.IsSharedCutoff T₁ j₂ δ₂ χ₂ χ₂') (h₃ : T₂.IsSharedCutoff T j₃ δ₃ χ₃ χ₃')
    (hF : F₁.IsIdentification F j) (hF₂ : F₂.IsIdentification F₁ j₂)
    (hF₃ : F₂.IsIdentification F j₃) (hχ : ∀ x, χ₂ x * χ (j₂ x) = χ₃ x)
    (hj : ∀ x, χ₃ x ≠ 0 → j (j₂ x) = j₃ x) (J : F.jets) :
    h₂.cutJets hF₂ (h.cutJets hF J) = h₃.cutJets hF₃ J := by
  refine MetricBundle.jets_induction (P := fun J => h₂.cutJets hF₂ (h.cutJets hF J) =
    h₃.cutJets hF₃ J) (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Subtype.ext ?_) J
  have h4 := h₂.isJet_cutJets hF₂ (h.isJet_cutJets hF hJ)
  refine MetricBundle.IsJet.eq ?_ (h₃.isJet_cutJets hF₃ hJ)
  convert h4 using 2 with x
  rw [smul_smul, hχ]
  by_cases hx : χ₃ x = 0
  · rw [hx, zero_smul, zero_smul]
  · rw [hj x hx]

/-- Nothing is left if the product of the cut-offs vanishes. -/
theorem cutJets_cutJets_eq_zero (h : T₁.IsSharedCutoff T j δ χ χ')
    (h₂ : T₂.IsSharedCutoff T₁ j₂ δ₂ χ₂ χ₂') (hF : F₁.IsIdentification F j)
    (hF₂ : F₂.IsIdentification F₁ j₂) (hχ : ∀ x, χ₂ x * χ (j₂ x) = 0) (J : F.jets) :
    h₂.cutJets hF₂ (h.cutJets hF J) = 0 := by
  refine MetricBundle.jets_induction (P := fun J => h₂.cutJets hF₂ (h.cutJets hF J) = 0)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Subtype.ext ?_) J
  refine MetricBundle.IsJet.eq ((congrArg (F₂.IsJet _) (funext fun x => ?_)).mp
    (h₂.isJet_cutJets hF₂ (h.isJet_cutJets hF hJ))) .zero
  rw [smul_smul, hχ, zero_smul]
  rfl

/-- A section which is cut off vanishes off the support of the cut-off. -/
theorem cutJets_mem_tsupport (h : T₁.IsSharedCutoff T j δ χ χ') (hF : F₁.IsIdentification F j)
    (J : F.jets) : h.cutJets hF J ∈ F₁.supportedJets (tsupport χ) := by
  rw [MetricBundle.mem_supportedJets, h.jetValue_cutJets hF]
  filter_upwards [h.coeFn_cutLp (F.jetValue J), h.coeFn_jetGradient_cutJets hF J] with x h1 h2 hx
  have h3 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [h1, h2, h3.self_of_nhds, T₁.tensorDeriv_eq_zero (c := 0) h3]
  simp

/-- The support of a section which is cut off. -/
theorem cutJets_mem_preimage (h : T₁.IsSharedCutoff T j δ χ χ') (hF : F₁.IsIdentification F j)
    {S : Set M} {J : F.jets} (hJ : J ∈ F.supportedJets S) :
    h.cutJets hF J ∈ F₁.supportedJets (j ⁻¹' S) := by
  rw [MetricBundle.mem_supportedJets, h.jetValue_cutJets hF]
  filter_upwards [h.coeFn_cutLp (F.jetValue J), h.coeFn_jetGradient_cutJets hF J,
    h.toIsIdentification.ae_comp (MetricBundle.mem_supportedJets.1 hJ)] with x h1 h2 h3 hx
  rw [h1, h2]
  by_cases hxj : x ∈ j.source
  · rw [(h3 hxj hx).1, (h3 hxj hx).2, smul_zero, smul_zero, map_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · rw [h.eq_zero hxj, zero_smul, zero_smul, h.tensorDeriv_eq_zero hxj]
    exact ⟨rfl, zero_add _⟩

/-- A section does not change where the cut-off is one. -/
theorem cutJets_sub_mem (h : T₁.IsSharedCutoff T₁ (.refl N₁) δ χ χ) {K : Set N₁}
    (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (J : F₁.jets) :
    h.cutJets F₁.isIdentification_refl J - J ∈ F₁.supportedJets Kᶜ := by
  rw [MetricBundle.mem_supportedJets, map_sub, map_sub, h.jetValue_cutJets]
  filter_upwards [h.coeFn_cutLp (F₁.jetValue J),
    h.coeFn_jetGradient_cutJets F₁.isIdentification_refl J,
    Lp.coeFn_sub (h.cutLp V (F₁.jetValue J)) (F₁.jetValue J),
    Lp.coeFn_sub (F₁.jetGradient (h.cutJets F₁.isIdentification_refl J)) (F₁.jetGradient J)]
    with x h1 h2 h3 h4 hx
  have h5 := hK x (not_not.1 hx)
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, T₁.tensorDeriv_eq_zero h5, h5.self_of_nhds]
  simp

end MetricFrame.IsSharedCutoff

end FurtherProofs.Orbifold
