/-
Isomorphisms of objects of an abelian category up to projective summands.
-/
import Canon.Lemmas.TensorCat.DualProjective
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Stable isomorphism

Two objects of an abelian category are stably isomorphic when they become isomorphic after adding
projective objects.

* `FurtherProofs.UnitExt.StableIso`: the relation, an equivalence relation.
* `FurtherProofs.UnitExt.StableIso.whiskerRight`, `FurtherProofs.UnitExt.StableIso.whiskerLeft`:
  it is kept by tensoring in a rigid category.
* `FurtherProofs.UnitExt.stableIso_of_shortExact`: Schanuel's lemma.
-/

noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject

namespace FurtherProofs.UnitExt

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid category tensoring on the right keeps projective objects. -/
theorem projective_tensorObj_right (P X : C) [Projective P] : Projective (P ⊗ X) :=
  TensorCat.projective_tensor_of_exactPairing P X (Xᘁ) ((Xᘁ : C)ᘁ)

/-- In a rigid category tensoring on the left keeps projective objects. -/
theorem projective_tensorObj_left (X P : C) [Projective P] : Projective (X ⊗ P) := by
  have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁ(ᘁX : C)) (ᘁX))
  exact (tensorLeftAdjunction (ᘁX) X).map_projective P inferInstance

end Rigid

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Two objects are stably isomorphic when they become isomorphic after adding projective
objects. -/
def StableIso (X Y : C) : Prop :=
  ∃ P Q : C, Projective P ∧ Projective Q ∧ Nonempty (X ⊞ P ≅ Y ⊞ Q)

namespace StableIso

variable {X Y Z : C}

/-- Isomorphic objects are stably isomorphic. -/
theorem of_iso (e : X ≅ Y) : StableIso X Y :=
  ⟨0, 0, inferInstance, inferInstance, ⟨biprod.mapIso e (Iso.refl _)⟩⟩

/-- An object is stably isomorphic to its sum with a projective object. -/
theorem of_biprod (X P : C) [Projective P] : StableIso (X ⊞ P) X :=
  ⟨0, P, inferInstance, inferInstance, ⟨(isoBiprodZero (isZero_zero C)).symm⟩⟩

/-- Stable isomorphism is symmetric. -/
theorem symm (h : StableIso X Y) : StableIso Y X := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := h
  exact ⟨Q, P, hQ, hP, ⟨e.symm⟩⟩

/-- Stable isomorphism is transitive. -/
theorem trans (h : StableIso X Y) (h' : StableIso Y Z) : StableIso X Z := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := h
  obtain ⟨P', Q', hP', hQ', ⟨e'⟩⟩ := h'
  refine ⟨P ⊞ P', Q' ⊞ Q, inferInstance, inferInstance, ⟨?_⟩⟩
  exact (biprod.associator X P P').symm ≪≫ biprod.mapIso e (Iso.refl P') ≪≫
    biprod.associator Y Q P' ≪≫ biprod.mapIso (Iso.refl Y) (biprod.braiding Q P') ≪≫
    (biprod.associator Y P' Q).symm ≪≫ biprod.mapIso e' (Iso.refl Q) ≪≫ biprod.associator Z Q' Q

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- Tensoring on the right keeps stable isomorphisms. -/
theorem whiskerRight (h : StableIso X Y) (Z : C) : StableIso (X ⊗ Z) (Y ⊗ Z) := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := h
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight Z)
  exact ⟨P ⊗ Z, Q ⊗ Z, projective_tensorObj_right P Z, projective_tensorObj_right Q Z,
    ⟨((tensorRight Z).mapBiprod X P).symm ≪≫ (tensorRight Z).mapIso e ≪≫
      (tensorRight Z).mapBiprod Y Q⟩⟩

/-- Tensoring on the left keeps stable isomorphisms. -/
theorem whiskerLeft (h : StableIso X Y) (Z : C) : StableIso (Z ⊗ X) (Z ⊗ Y) := by
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := h
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft Z)
  exact ⟨Z ⊗ P, Z ⊗ Q, projective_tensorObj_left Z P, projective_tensorObj_left Z Q,
    ⟨((tensorLeft Z).mapBiprod X P).symm ≪≫ (tensorLeft Z).mapIso e ≪≫
      (tensorLeft Z).mapBiprod Y Q⟩⟩

end Monoidal

end StableIso

/-- **Schanuel's lemma.** The first terms of two short exact sequences with projective middle
terms and isomorphic last terms are stably isomorphic. -/
theorem stableIso_of_shortExact {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (e : S.X₃ ≅ T.X₃) (hP : Projective S.X₂) (hQ : Projective T.X₂) : StableIso S.X₁ T.X₁ := by
  have := hS.mono_f
  have := hT.mono_f
  have := hS.epi_g
  have := hT.epi_g
  let p := S.g ≫ e.hom
  obtain ⟨s, hs⟩ : ∃ s : S.X₂ ⟶ T.X₂, s ≫ T.g = p := ⟨_, Projective.factorThru_comp p T.g⟩
  obtain ⟨t, ht⟩ : ∃ t : T.X₂ ⟶ S.X₂, t ≫ p = T.g := ⟨_, Projective.factorThru_comp T.g p⟩
  have li : ∀ {Z : C} (f : Z ⟶ S.X₂), f ≫ p = 0 → ∃ g : Z ⟶ S.X₁, g ≫ S.f = f := fun f hf =>
    have h0 : f ≫ S.g = 0 := by rw [← cancel_mono e.hom, Category.assoc, zero_comp]; exact hf
    ⟨hS.exact.lift f h0, hS.exact.lift_f f h0⟩
  have lj : ∀ {Z : C} (f : Z ⟶ T.X₂), f ≫ T.g = 0 → ∃ g : Z ⟶ T.X₁, g ≫ T.f = f := fun f hf =>
    ⟨hT.exact.lift f hf, hT.exact.lift_f f hf⟩
  have hp : S.f ≫ p = 0 := by simp [p]
  obtain ⟨α, hα⟩ := li (𝟙 _ - s ≫ t) (by simp [hs, ht])
  obtain ⟨β, hβ⟩ := lj (𝟙 _ - t ≫ s) (by simp [hs, ht])
  obtain ⟨σ, hσ⟩ := lj (S.f ≫ s) (by simp [hs, hp])
  obtain ⟨τ, hτ⟩ := li (T.f ≫ t) (by simp [ht])
  refine ⟨T.X₂, S.X₂, hQ, hP, ⟨?_⟩⟩
  refine
    { hom := biprod.desc (biprod.lift (-σ) S.f) (biprod.lift β t)
      inv := biprod.desc (biprod.lift (-τ) T.f) (biprod.lift α s)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_)
    · rw [← cancel_mono S.f]
      simp [hτ, hα, reassoc_of% hσ]
    · simp [hσ]
    · rw [← cancel_mono S.f]
      simp [hτ, hα, reassoc_of% hβ]
    · simp [hβ]
  · refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_)
    · rw [← cancel_mono T.f]
      simp [hσ, hβ, reassoc_of% hτ]
    · simp [hτ]
    · rw [← cancel_mono T.f]
      simp [hσ, hβ, reassoc_of% hα]
    · simp [hα]

end FurtherProofs.UnitExt

end
