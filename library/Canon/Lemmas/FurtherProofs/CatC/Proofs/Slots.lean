/-
Functors of several variables that depend on one of them.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.Restriction
import Canon.Lemmas.FurtherProofs.CatC.Proofs.RightExact
import Mathlib.CategoryTheory.Limits.Pi

/-!
# Functors of one of several variables

A right exact functor of several variables that depends on one of them only factors through the
projection to it, which is a Kelly product of this variable.

## Main results

* `FurtherProofs.CatC.isKelly_eval`: projections are Kelly products.
-/

open CategoryTheory CategoryTheory.Limits

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)]

/-- A functor that runs through one of the factors, with given constants in the others. -/
theorem exists_isSlot (i : ι) (c : ∀ j, A j) :
    ∃ φ : A i ⥤ ∀ j, A j, Nonempty (φ ⋙ Pi.eval A i ≅ 𝟭 (A i)) ∧
      ∀ j ≠ i, Nonempty (φ ⋙ Pi.eval A j ≅ (Functor.const (A i)).obj (c j)) := by
  classical
  let F : ∀ j, A i ⥤ A j := Function.update (fun j => (Functor.const (A i)).obj (c j)) i (𝟭 (A i))
  have h : F i = 𝟭 (A i) := Function.update_self ..
  have h' (j : ι) (hj : j ≠ i) : F j = (Functor.const (A i)).obj (c j) :=
    Function.update_of_ne hj ..
  exact ⟨Functor.pi' F, ⟨eqToIso h⟩, fun j hj => ⟨eqToIso (h' j hj)⟩⟩

variable [∀ i, HasInitial (A i)]

/-- A product of categories with initial objects has an initial object. -/
theorem hasInitial_pi : HasInitial (∀ i, A i) :=
  ⟨fun _ => pi.hasColimit_of_hasColimit_comp_eval⟩

variable [∀ i, Preadditive (A i)]

/-- A functor that runs through one of the factors, with a transformation from its composite with
the projection to the identity. -/
theorem exists_counit (i : ι) :
    ∃ (φ : A i ⥤ ∀ j, A j) (α : φ ⋙ Pi.eval A i ≅ 𝟭 (A i))
      (γ : Pi.eval A i ⋙ φ ⟶ 𝟭 (∀ j, A j)), IsSlot i φ ∧ ∀ x, γ.app x i = α.hom.app (x i) := by
  classical
  obtain ⟨φ, ⟨α⟩, hφ⟩ := exists_isSlot i fun j => (⊥_ (A j))
  let γ : ∀ j, (Pi.eval A i ⋙ φ) ⋙ Pi.eval A j ⟶ 𝟭 (∀ j, A j) ⋙ Pi.eval A j :=
    Function.update (fun _ => 0) i (Functor.whiskerLeft (Pi.eval A i) α.hom)
  have hγ : γ i = Functor.whiskerLeft (Pi.eval A i) α.hom := Function.update_self ..
  exact ⟨φ, α, NatTrans.pi' γ, ⟨⟨α⟩, fun j hj => ⟨_, hφ j hj⟩⟩, NatTrans.congr_app hγ⟩

variable [∀ i, Linear ℂ (A i)] {S : Set ι}

/-- A functor of several variables is constant in those on which it does not depend. -/
theorem IsMultiRex.exists_iso_const {E : Type*} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    {T : (∀ i, A i) ⥤ E} (hT : IsMultiRex S T) {i : ι} (hi : i ∉ S) {φ : A i ⥤ ∀ j, A j}
    (hφ : IsSlot i φ) : ∃ c, Nonempty (φ ⋙ T ≅ (Functor.const _).obj c) := by
  refine ⟨_, nonempty_iso_const (F := φ ⋙ T) (fun f => hT.isIso_map _ fun j hj => ?_)
    initialIsInitial⟩
  obtain ⟨c, ⟨e⟩⟩ := hφ.const j (ne_of_mem_of_not_mem hj hi)
  exact (NatIso.isIso_map_iff e f).2 (IsIso.id c)

/-- A functor of several variables that depends on one of them only factors through the
projection. -/
theorem IsMultiRex.exists_iso_eval {E : Type*} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    {i : ι} {T : (∀ i, A i) ⥤ E} (hT : IsMultiRex {i} T) :
    ∃ G : A i ⥤ E, IsRex G ∧ Nonempty (Pi.eval A i ⋙ G ≅ T) := by
  obtain ⟨φ, α, γ, hφ, hγ⟩ := exists_counit (A := A) i
  have := (NatTrans.isIso_iff_isIso_app (Functor.whiskerRight γ T)).2 fun x =>
    hT.isIso_map (γ.app x) fun j hj => by
      obtain rfl : j = i := hj
      rw [hγ]
      exact NatIso.hom_app_isIso α _
  exact ⟨φ ⋙ T, hT.isRex i rfl φ hφ, ⟨asIso (Functor.whiskerRight γ T)⟩⟩

/-- A projection is a Kelly product of one variable. -/
theorem isKelly_eval (i : ι) : IsKelly {i} (Pi.eval A i) where
  isMultiRex :=
    ⟨fun j hj φ hφ => by
      obtain rfl : j = i := hj
      exact IsRex.of_iso hφ.eval.some.symm ⟨inferInstance, inferInstance, inferInstance⟩,
    fun f hf => hf i rfl⟩
  existsUnique _ _ := by
    obtain ⟨φ, α, γ, -, hγ⟩ := exists_counit (A := A) i
    exact (Function.bijective_iff_existsUnique _).1 <|
      bijective_whiskerLeft_of_zigzag α.hom (𝟙 (φ ⋙ Pi.eval A i)) γ
        (fun x => (Category.id_comp _).trans (hγ x)) (fun _ => inferInstance)
        (fun _ => inferInstance)
  exists_extension hT := hT.exists_iso_eval

end FurtherProofs.CatC
