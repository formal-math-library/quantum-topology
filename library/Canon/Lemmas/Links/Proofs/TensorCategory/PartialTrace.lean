import Canon.CategoryTheory.Monoidal.Spherical.TraceIdeal
import Canon.Lemmas.SharedLemmas.Bridges.PartialTrace

/-!
# Partial traces against double duals

For exact pairings of `W` with `W'` and of `W'` with `W''` the operations `TensorCat.ptrRight` and
`TensorCat.ptrLeft` close a strand that begins at one of the objects `W`, `W''` and ends at the
other; in a linear category they are the linear maps `TensorCat.ptrRightLinear` and
`TensorCat.ptrLeftLinear`. In a pivotal category `W''` is isomorphic to `W`, and they are the
partial traces `CategoryTheory.PivotalCategory.rightPartialTrace` and
`CategoryTheory.PivotalCategory.leftPartialTrace` over `W`.
-/

universe v u

namespace Published.Links.LinearPartialTrace

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- For the left dual of an object, whose second exact pairing comes from the pivotal structure, the
right partial trace is that of the pivotal category. -/
theorem ptrRight_leftDual (W : C) {P Z : C} (f : P ⊗ W ⟶ Z ⊗ W) :
    letI : ExactPairing W (ᘁW : C) := exactPairingCongrLeft (PivotalCategory.pivot W)
    ptrRight W (ᘁW : C) W f = PivotalCategory.rightPartialTrace W f := by
  let _ : ExactPairing W (ᘁW : C) := exactPairingCongrLeft (PivotalCategory.pivot W)
  simp only [ptrRight, tensorRightHomEquiv, Equiv.coe_fn_mk, Category.assoc]
  rfl

/-- For the left dual of an object the left partial trace, too, is that of the pivotal category. -/
theorem ptrLeft_leftDual (W : C) {P Z : C} (f : W ⊗ P ⟶ W ⊗ Z) :
    letI : ExactPairing W (ᘁW : C) := exactPairingCongrLeft (PivotalCategory.pivot W)
    ptrLeft W (ᘁW : C) W f = PivotalCategory.leftPartialTrace W f := by
  let _ : ExactPairing W (ᘁW : C) := exactPairingCongrLeft (PivotalCategory.pivot W)
  simp only [ptrLeft, tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc]
  rfl

/-- **Partial traces agree.** In a pivotal category the two partial traces over `W`, for any exact
pairings of `W` with `W'` and of `W'` with `W''`, are those of the pivotal category, after an
isomorphism `W'' ≅ W`. -/
theorem exists_iso_ptr_eq_partialTrace (W W' W'' : C) [ExactPairing W W'] [ExactPairing W' W''] :
    ∃ e : W'' ≅ W,
      (∀ (P Z : C) (f : P ⊗ W ⟶ Z ⊗ W''),
        ptrRight W W' W'' f = PivotalCategory.rightPartialTrace W (f ≫ Z ◁ e.hom)) ∧
      ∀ (P Z : C) (f : W'' ⊗ P ⟶ W ⊗ Z),
        ptrLeft W W' W'' f = PivotalCategory.leftPartialTrace W (e.inv ▷ P ≫ f) := by
  let _ : ExactPairing W (ᘁW : C) := exactPairingCongrLeft (PivotalCategory.pivot W)
  obtain ⟨a, ha⟩ := SharedLemmas.exists_iso_areMates (Y₁ := W') (Y₂ := (ᘁW : C)) (Iso.refl W)
  obtain ⟨b, hb⟩ := SharedLemmas.exists_iso_areMates (Y₁ := W) (Y₂ := W'') a
  refine ⟨b, fun P Z f => ?_, fun P Z f => ?_⟩
  · have h := ptrRight_mate ha hb f
    rwa [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, ptrRight_leftDual] at h
  · have h := ptrLeft_mate ha hb (b.inv ▷ P ≫ f)
    rwa [← comp_whiskerRight_assoc, b.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.refl_hom,
      id_whiskerRight, Category.comp_id, ptrLeft_leftDual] at h

end Published.Links.LinearPartialTrace
