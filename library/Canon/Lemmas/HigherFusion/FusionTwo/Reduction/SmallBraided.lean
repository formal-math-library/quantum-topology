import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.SmallModel

/-!
# Braided fusion categories in the universe of the field

A braided fusion category in any universes is braided equivalent to one whose objects and
morphisms lie in the universe of the field: the spaces of morphisms are finite-dimensional and the
simple objects are finitely many.

## Main results

* `HigherFusion.exists_isBraidedEquivalent_small`: the model in the universe of the field.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace HigherFusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- **A braided fusion category has a model in the universe of the field.** -/
theorem exists_isBraidedEquivalent_small [IsFusion k C] :
    ∃ (B : Type w) (_ : Category.{w} B) (_ : Preadditive B) (_ : Linear k B)
      (_ : MonoidalCategory B) (_ : BraidedCategory B),
      IsFusion k B ∧ IsBraidedEquivalent k B C := by
  have : IsLocallyFinite k C := (inferInstance : IsFusion k C).toIsLocallyFinite
  have : LocallySmall.{w} C := ⟨fun X Y =>
    haveI := IsLocallyFinite.finite_hom (k := k) X Y
    Module.Finite.small.{w} k (X ⟶ Y)⟩
  obtain ⟨D, iD, iP, iL, iM, hCD⟩ := exists_isTensorEquivalent_of_locallySmall.{w, w, v, u} k C
  have hD : IsFusion k D := hCD.isFusion
  obtain ⟨B, iB, iBP, iBL, iBM, hB, hBD⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, w, w} k D
  obtain ⟨G, hGm, hGt, hGe⟩ := hBD.trans hCD.symm
  let _ : BraidedCategory B := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  exact ⟨B, iB, iBP, iBL, iBM, inferInstance, hB, G, inferInstance, hGt, hGe⟩

end HigherFusion
