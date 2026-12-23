import Canon.Lemmas.Links2.Proofs.ReshetikhinTuraev.WeightedValue
import Canon.Lemmas.Links2.Proofs.SpinModular.SurgeryFactor
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.PairSplit

/-!
# The value of a surgery link beside weighted loops

`HandleCalculus.pairValue` is the number of a framed link `F` of `ℝ³` in the Kirby colour beside
framed loops `K` in weighted colours, divided by a power of each Gauss sum. It is written here with
the official value `Published2.LinkCombination.IsValue` of a link coloured by linear combinations of
objects and the normalisation of the official invariant `ReshetikhinTuraev.IsStabilisedValue`.

## Main results

* `Published2.Links.PairValue.isValue_iff_eq_pairSum`: the number before the division is the
  official value of the union of `K` and `F`.
* `Published2.Links.PairValue.eq_pairValue_iff`: the number itself is that official value, normalised
  by the Gauss sums as for a 3-manifold that `F` presents.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Canon (SimpleClass SpatialFramedLink)

universe w v u

namespace Published2.Links.PairValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- The weighted value of a framed link does not change when the colours are renamed by a bijection
and replaced by isomorphic ones. -/
theorem weightedValue_congr {J J' : Type*} [Fintype J] [Fintype J'] (σ : J ≃ J') {V : J → C}
    {V' : J' → C} (hV : ∀ j, Nonempty (V j ≅ V' (σ j))) (L : SpatialFramedLink)
    (c : Fin L.numComponents → J' → k) :
    Canon.RibbonValue.weightedValue k L V (fun i j => c i (σ j)) =
      Canon.RibbonValue.weightedValue k L V' c := by
  classical
  have hd := Canon.RibbonValue.disjoint_emptyGraph (C := C) L.toFramedLink
  refine (Canon.RibbonValue.valueWithLoops_of_disjoint hd _ _).trans
    (Eq.trans ?_ (Canon.RibbonValue.valueWithLoops_of_disjoint hd _ _).symm)
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr σ) _ _ fun f => congrArg _ ?_
  exact Canon.RibbonValue.value_withLoops_reverse _ rfl rfl L (fun _ => false) _ _
    (fun i => (hV (f i)).map Iso.symm) hd hd

variable [Fintype (SimpleClass C)] {F K : SpatialFramedLink} {J : Type*} [Fintype J] {V : J → C}
  [HasBiproduct V]

/-- Let the duals of the objects `V j` represent every class of simple objects once. The official
value of the union of the framed links `K` and `F`, the components of `K` coloured by the linear
combinations `W` and those of `F` by the sum of all `V j`, each times its dimension, is the number
`HandleCalculus.pairSum` of `F` in the Kirby colour beside `K` in the weighted colours `W`. -/
theorem isValue_iff_eq_pairSum (h : K.IsApart F) (σ : J ≃ SimpleClass C)
    (hV : ∀ j, Nonempty (((V j)ᘁ : C) ≅ (σ j).rep)) (W : Fin K.numComponents → SimpleClass C → k)
    (z : k) :
    LinkCombination.IsValue k (TensorCat.otherTwist C) V (SpatialFramedLink.sphereLink (K.join F h))
      (fun i => Sum.elim (fun i j => W i (σ j))
        (fun _ j => TensorCat.ribbonScalarDim k (TensorCat.otherTwist C) (V j))
        (finSumFinEquiv.symm i)) z ↔ z = HandleCalculus.pairSum k F K W := by
  rw [ReshetikhinTuraev.isValue_iff_eq_weightedValue (.refl _) rfl,
    HandleCalculus.pairSum_eq_valueWithLoops_join h]
  refine iff_of_eq (congrArg (z = ·) (Eq.trans ?_ (weightedValue_congr σ hV (K.join F h) _)))
  congr 1
  funext i j
  rcases finSumFinEquiv.symm i with i | i
  · rfl
  · obtain ⟨e⟩ := hV j
    exact (TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) (V j)).symm.trans
      ((Canon.qdim_rightDual (k := k) (V j)).symm.trans (Canon.qdim_congr e))

/-- Let the duals of the objects `V j` represent every class of simple objects of a fusion category
once. The number `HandleCalculus.pairValue` of the framed link `F` beside the framed loops `K` in
the weighted colours `W` is the official value of the union of `K` and `F`, with `K` coloured by `W`
and `F` by the sum of all `V j`, each times its dimension, and normalised for `F` by the official Gauss
sums. This holds for every `F` and every `K` disjoint from it. -/
theorem eq_pairValue_iff [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
    (hC : TensorCat.IsFusion k C) (h : K.IsApart F) (σ : J ≃ SimpleClass C)
    (hV : ∀ j, Nonempty (((V j)ᘁ : C) ≅ (σ j).rep)) (W : Fin K.numComponents → SimpleClass C → k)
    (x : k) :
    x = HandleCalculus.pairValue k F K W ↔
      ∃ z, LinkCombination.IsValue k (TensorCat.otherTwist C) V
          (SpatialFramedLink.sphereLink (K.join F h))
          (fun i => Sum.elim (fun i j => W i (σ j))
            (fun _ j => TensorCat.ribbonScalarDim k (TensorCat.otherTwist C) (V j))
            (finSumFinEquiv.symm i)) z ∧
        x = ReshetikhinTuraev.stabilisedEvaluation k (TensorCat.otherTwist C)
          (SpatialFramedLink.sphereLink F) z := by
  simp only [isValue_iff_eq_pairSum h σ hV, exists_eq_left]
  exact iff_of_eq (congrArg (x = ·) (SpinModular.stabilisedEvaluation_eq k C hC F _).symm)

end Published2.Links.PairValue
