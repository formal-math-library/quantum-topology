/-
Dual bases at the vertices over the representatives of a generic degree.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.BasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.BentVertices
import Canon.Lemmas.TensorCat.Ambidexterity.DualBases

/-!
# Bases at trivalent vertices

In a relative spherical category an object of generic degree has dual bases over every generic
simple object, and those over a full set of representatives of its degree resolve its identity.

## Main results

* `SpineCalculus.exists_dualBases_of_generic`: dual bases at an object of generic degree.
* `SpineCalculus.sum_dualBases_of_generic`: the resolution of the identity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

section Duals

omit [Preadditive C] in
/-- Isomorphic objects have isomorphic right duals. -/
theorem nonempty_rightDual_iso {V W : C} (e : V ≅ W) : Nonempty ((Vᘁ : C) ≅ (Wᘁ : C)) :=
  ⟨⟨rightAdjointMate e.inv, rightAdjointMate e.hom,
    by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id],
    by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]⟩⟩

end Duals

variable [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (hC : IsAmbidextrousSpherical k 𝒞 X d)

include hC in
/-- Morphisms between non-isomorphic generic simple objects vanish. -/
theorem hom_eq_zero_of_isEmpty (U V : C) (hU : IsGenericSimple k 𝒞 X U)
    (hV : IsGenericSimple k 𝒞 X V) (he : IsEmpty (U ≅ V)) (f : U ⟶ V) : f = 0 := by
  by_contra hf
  have := hC.isIso_of_ne_zero hU hV f hf
  exact he.false (asIso f)

/-- An object of generic degree has dual bases over every generic simple object. -/
theorem exists_dualBases_of_generic {U P : C} (hU : IsGenericSimple k 𝒞 X U) {g : G}
    (hg : g ∉ X) (hP : 𝒞 g P) : Nonempty (hC.isTrivalentAmbidextrous.DualBases hU P) := by
  obtain ⟨n, W, p, i, hW, hs⟩ := hC.splitsThrough hg hP
  have hp := hC.isTrivalentAmbidextrous.isPerfPair_pairing (hom_eq_zero_of_isEmpty hC)
    hC.dim_ne_zero hW i p hs hU
  have : FiniteDimensional k (U ⟶ P) := by
    have := fun t => hC.isTrivalentAmbidextrous.finiteDimensional_hom (hom_eq_zero_of_isEmpty hC)
      hU (hW t)
    refine FiniteDimensional.of_injective
      (LinearMap.pi fun t => Linear.rightComp k U (p t)) fun f f' hf => ?_
    have hf' : ∀ t, f ≫ p t = f' ≫ p t := fun t => congrFun hf t
    rw [← Category.comp_id f, ← Category.comp_id f', ← hs, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [← Category.assoc, hf', Category.assoc]
  exact hC.isTrivalentAmbidextrous.exists_dualBases hU hp

/-- Dual bases over a representing family of the degree of an object resolve its identity. -/
theorem sum_dualBases_of_generic {g : G} (hg : g ∉ X) {P : C} (hP : 𝒞 g P) {ν : Type*}
    [Fintype ν] {S : ν → C} (hS : IsRepresentingFamily k 𝒞 g S)
    (D : ∀ j, hC.isTrivalentAmbidextrous.DualBases
      (show IsGenericSimple k 𝒞 X (S j) from ⟨(hS.1 j).2, g, hg, (hS.1 j).1⟩) P) :
    ∑ j, d (S j) • ∑ r, (D j).out r ≫ (D j).into r = 𝟙 P := by
  obtain ⟨n, W, p, i, hW, hs⟩ := exists_simple_splitting hC.toIsRelativeSpherical hg hP
  exact FurtherTheory.IsTrivalentAmbidextrous.sum_dualBases (hom_eq_zero_of_isEmpty hC) _ hS.2.1 i p
    hs (fun t => hS.2.2 _ (hW t).1 (hW t).2) D

end SpineCalculus
