/-
Fusion categories with a simple unit among those of Freed and Teleman.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.Links.TensorCategory.FusionCategory

/-!
# Fusion categories whose unit is simple

The fusion categories of Freed and Teleman may have a unit that is a sum of simple objects.  Those
whose unit has no endomorphisms but the scalars are the fusion categories in the strict sense.

## Main results

* `HigherFusion.isFusion_iff_isFusionCat`, `HigherFusion.isFusionCategory_iff_isFusionCat`: the
  comparison, for the two forms of the strict notion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w u

namespace HigherFusion

/-- A finite tensor category with duals is a fusion category in the strict sense exactly if it is
one in the wide sense and its unit has no endomorphisms but the scalars. -/
theorem isFusion_iff_isFusionCat {k : Type w} [Field k] {Φ : FinTensorCat.{w, w, u} k} :
    IsFusion k Φ.carrier ↔
      IsFusionCat Φ ∧ Function.Surjective (algebraMap k (End (𝟙_ Φ.carrier))) := by
  constructor
  · exact fun h => ⟨⟨h.toIsMultifusion, fun hz => one_ne_zero (h.unit_end.1 (hz.eq_of_src _ _))⟩,
      h.unit_end.2⟩
  · rintro ⟨⟨hm, h0⟩, hs⟩
    have : Nontrivial (End (𝟙_ Φ.carrier)) :=
      ⟨𝟙 _, 0, fun h => h0 ((IsZero.iff_id_eq_zero _).2 h)⟩
    exact { hm with unit_end := ⟨(algebraMap k (End (𝟙_ Φ.carrier))).injective, hs⟩ }

/-- **Fusion categories in the strict sense**, `CategoryTheory.IsFusionCategory`, are the fusion
categories in the wide sense whose unit has no endomorphisms but the scalars. -/
theorem isFusionCategory_iff_isFusionCat {k : Type w} [Field k] {C : Type u} [Category.{w} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] (hC : IsFiniteAbelian k C)
    (hT : IsRightExactBilinear k (curriedTensor C)) :
    IsFusionCategory k C ↔
      IsFusionCat (FinTensorCat.mk C hC hT ⟨‹RigidCategory C›⟩) ∧
        Function.Surjective (algebraMap k (End (𝟙_ C))) :=
  Iff.trans ⟨fun _ => Published.TensorCategory.isFusion_of_isFusionCategory k C,
    fun _ => Published.TensorCategory.isFusionCategory_of_isFusion k C⟩
    (isFusion_iff_isFusionCat
      (Φ := { carrier := C, isFiniteAbelian := hC, tensor_bilinear := hT, rigid := ⟨‹_›⟩ }))

end HigherFusion
