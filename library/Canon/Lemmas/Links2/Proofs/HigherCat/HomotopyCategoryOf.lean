/-
Two ways to say that a category is the homotopy category of a Segal space.
-/
import Canon.HigherCat.DwyerKan.Witnesses.CompleteReflect
import Canon.Published2.SegalSpace.HomotopyCategory

/-!
# Being the homotopy category of a Segal space

The predicate `HigherCat.IsHomotopyCategory X ob e` says that the category `C` is the homotopy
category of `X` on the objects `ob x`.  When these are all the objects, each once, it is the
official predicate `Published2.SegalSpace.IsHomotopyCategory` (`isHomotopyCategory_iff`).
-/

universe w v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.Links.HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {C : Type w} [Category.{v} C]
  (φ : X.Obj ≃ C) (ψ : ∀ x y : X.Obj, SegalSpace.ArrowClass X x y ≃ (φ x ⟶ φ y))

/-- The bijection of classes of arrows and morphisms, written for two objects of the category. -/
def classEquiv (x y : C) : SegalSpace.ArrowClass X (φ.symm x) (φ.symm y) ≃ (x ⟶ y) :=
  (ψ (φ.symm x) (φ.symm y)).trans
    ((eqToIso (φ.apply_symm_apply x)).homCongr (eqToIso (φ.apply_symm_apply y)))

/-- A morphism is the composite of two others exactly when it is so under `ψ`. -/
theorem classEquiv_comp_iff {x y z : C} (f : SegalSpace.ArrowClass X (φ.symm x) (φ.symm y))
    (g : SegalSpace.ArrowClass X (φ.symm y) (φ.symm z))
    (h : SegalSpace.ArrowClass X (φ.symm x) (φ.symm z)) :
    classEquiv φ ψ x y f ≫ classEquiv φ ψ y z g = classEquiv φ ψ x z h ↔
      ψ _ _ f ≫ ψ _ _ g = ψ _ _ h := by
  simp only [classEquiv, Equiv.trans_apply, ← Iso.homCongr_comp, EmbeddingLike.apply_eq_iff_eq]

/-- The identities correspond exactly when they do so under `ψ`. -/
theorem classEquiv_id_iff (x : C) (f : SegalSpace.ArrowClass X (φ.symm x) (φ.symm x)) :
    classEquiv φ ψ x x f = 𝟙 x ↔ ψ _ _ f = 𝟙 _ := by
  rw [classEquiv, Equiv.trans_apply, ← Equiv.eq_symm_apply]
  simp

/-- **For a bijection `φ` of the objects the two ways to say that a category is the homotopy
category of `X` agree.** -/
theorem isHomotopyCategory_iff : SegalSpace.IsHomotopyCategory X φ ψ ↔
    HigherCat.IsHomotopyCategory X φ.symm (classEquiv φ ψ) := by
  constructor
  · rintro ⟨hid, hcomp⟩
    refine ⟨fun x => (classEquiv_id_iff φ ψ x _).2 (hid _), fun x y z t =>
      (classEquiv_comp_iff φ ψ _ _ _).2 ((hcomp _ _ _).1 ⟨t, rfl, rfl, rfl⟩), fun x y z f g => ?_⟩
    obtain ⟨t, h₁, h₂, -⟩ := (hcomp ((classEquiv φ ψ x y).symm f) ((classEquiv φ ψ y z).symm g)
      ((classEquiv φ ψ x z).symm (f ≫ g))).2 ((classEquiv_comp_iff φ ψ _ _ _).1 (by simp))
    exact ⟨t, (Equiv.eq_symm_apply _).1 h₁, (Equiv.eq_symm_apply _).1 h₂⟩
  · rintro ⟨hid, hcomp, hex⟩
    refine ⟨fun x => ?_, fun {x y z} f g h => ?_⟩
    · obtain ⟨x, rfl⟩ := φ.symm.surjective x
      exact (classEquiv_id_iff φ ψ x _).1 (hid x)
    · obtain ⟨x, rfl⟩ := φ.symm.surjective x
      obtain ⟨y, rfl⟩ := φ.symm.surjective y
      obtain ⟨z, rfl⟩ := φ.symm.surjective z
      refine Iff.trans ⟨?_, fun e => ?_⟩ (classEquiv_comp_iff φ ψ f g h)
      · rintro ⟨t, rfl, rfl, rfl⟩
        exact hcomp x y z t
      · obtain ⟨t, h₁, h₂⟩ := hex x y z (classEquiv φ ψ x y f) (classEquiv φ ψ y z g)
        exact ⟨t, (classEquiv φ ψ x y).injective h₁, (classEquiv φ ψ y z).injective h₂,
          (classEquiv φ ψ x z).injective ((hcomp x y z t).symm.trans
            ((congrArg₂ (· ≫ ·) h₁ h₂).trans e))⟩

end Published2.Links.HigherCat
