/-
Complex linear deformation operators.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation

/-!
# Complex linear deformation operators

If the complex structure on the values of forms has no torsion, then the deformation operators of
all connections are complex linear.  The weight `exp (δ τ)` does not change this.

## Main results

* `FurtherProofs.PropertyP.deformationOperator_comp_leftJets`: the deformation operator.
* `FurtherProofs.PropertyP.weightTerm_comp_leftLp`: the weight.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open MeasureTheory Set Manifold
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [Fintype G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {s : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}
  (ht : IsTwist e q) (hs : IsComplexField he G s)

/-- **The deformation operator is complex linear** if the complex structure has no torsion. -/
theorem deformationOperator_comp_leftJets (h0 : ∀ x, leftCommutator he s x = 0)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    deformationOperator ht hA hm ∘L leftJets ht hs =
      leftLp q hs ∘L deformationOperator ht hA hm := by
  ext1 J
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_deformationOperator ht hA hm (leftJets ht hs J),
    coeFn_twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q) J,
    coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q)
      (deformationOperator ht hA hm J), coeFn_deformationOperator ht hA hm J] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  have h5 : (leftJets ht hs J).1.1 x = _ := h2
  have h6 := DFunLike.congr_fun (h0 x) (J.1.1 x).1
  simp only [leftCommutator, add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, zero_apply] at h6
  rw [h5, h4]
  simp only [hs.frameDeriv_formLeft, deformationPotential_eq he A, add_apply, formBracket_formLeft,
    map_add, map_sum, deformationSymbol_formLeft, Finset.sum_add_distrib] at h6 ⊢
  rw [← sub_eq_zero, ← h6]
  abel

omit [Fintype G] [SigmaCompactSpace M] in
/-- The values of forms and the complex structure. -/
theorem twistedValue_comp_leftJets :
    twistedValue (twistForm q) imaginaryForms he ∘L leftJets ht hs =
      leftLp q hs ∘L twistedValue (twistForm q) imaginaryForms he := by
  ext1 J
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_jetValue he (leftJets ht hs J).1,
    coeFn_twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q) J,
    coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q)
      (twistedValue (twistForm q) imaginaryForms he J), coeFn_jetValue he J.1] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  exact (congrArg Prod.fst h2).trans (congrArg (formLeft (s x)) h4.symm)

variable {τ : M → ℝ} (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (δ : ℝ)

omit [Fintype G] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- **The weight is complex linear.** -/
theorem weightTerm_comp_leftLp :
    weightTerm ht he hτ hτG δ ∘L leftLp q hs = leftLp q hs ∘L weightTerm ht he hτ hτG δ := by
  ext1 f
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol δ)
      (hτ.isTwistedField_weight ht hτG δ) (leftLp q hs f),
    coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q) f,
    coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol δ)
      (hτ.isTwistedField_weight ht hτG δ) f,
    coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q)
      (weightTerm ht he hτ hτG δ f)] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  have h5 : (leftLp q hs f).1 x = _ := h2
  have h6 : (weightTerm ht he hτ hτG δ f).1 x = _ := h3
  rw [h5, h6]
  simp only [symbolAt, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    deformationSymbol_formLeft, map_smul, map_sum]

end FurtherProofs.PropertyP
