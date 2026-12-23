/-
The identity of an object resolved through labels of one sign.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Splittings
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.RibbonDiagram.Basic

/-!
# Resolution of the identity through signed labels

In a premodular category in which every simple object is isomorphic to the object of a label,
the identity of every object is a sum of composites through objects of labels, and as well a sum
of composites through their duals.

## Main results

* `LatticeConjectures.Skein.exists_sum_comp_signed_eq_id`: the resolution of the identity.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple RibbonDiagramB

namespace LatticeConjectures.Skein

variable {M : Type w} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

omit [BraidedCategory C] in
/-- A simple representative is the object of a label, or its dual, as the sign prescribes. -/
theorem nonempty_out_iso_signed [IsMultifusion ℂ C]
    (hsurj : ∀ X : C, Simple X → ∃ m, Nonempty (X ≅ S m)) (a : SimpleClass C) (b : Bool) :
    ∃ m, Nonempty (a.out ≅ signedObj (S m, b)) := by
  cases b
  · obtain ⟨m, ⟨e⟩⟩ := hsurj (SimpleClass.dual ℂ a).out (SimpleClass.simple_out _)
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ (SimpleClass.dual ℂ a)
    rw [SimpleClass.dual_dual] at p
    let ed : ((SimpleClass.dual ℂ a).outᘁ : C) ≅ ((S m)ᘁ : C) :=
      { hom := e.invᘁ
        inv := e.homᘁ
        hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
        inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id] }
    exact ⟨m, ⟨rightDualIso p inferInstance ≪≫ ed⟩⟩
  · exact hsurj a.out (SimpleClass.simple_out a)

/-- **Resolution of the identity.** The identity of every object is a sum of composites through
the objects of labels with a prescribed sign. -/
theorem exists_sum_comp_signed_eq_id (hC : IsPremodular ℂ θ)
    (hsurj : ∀ X : C, Simple X → ∃ m, Nonempty (X ≅ S m)) (X : C) (b : Bool) :
    ∃ (n : ℕ) (m : Fin n → M) (p : ∀ i, X ⟶ signedObj (S (m i), b))
      (q : ∀ i, signedObj (S (m i), b) ⟶ X), ∑ i, p i ≫ q i = 𝟙 X := by
  have := hC.1
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  obtain ⟨dec⟩ := nonempty_decomposition_out ℂ (C := C) X
  choose m e using fun j => nonempty_out_iso_signed (S := S) hsurj (dec.idx j) b
  refine ⟨dec.n, m, fun j => dec.π j ≫ (e j).some.hom, fun j => (e j).some.inv ≫ dec.ι j, ?_⟩
  simpa using dec.total

end LatticeConjectures.Skein
