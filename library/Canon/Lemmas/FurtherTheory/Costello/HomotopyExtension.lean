/-
Extension of open theories as a left adjoint of restriction.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Independence
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Extension of open theories as a left adjoint

In characteristic zero the restriction of open–closed theories to open ones has a left adjoint on
the homotopy categories.  It is fully faithful: an open theory is the open part of its extension.

* `FurtherTheory.Costello.exists_adjunction_of_isHomotopyInitial`: universal theories form a left
  adjoint of restriction.
* `FurtherTheory.Costello.exists_adjunction_openInclusion`: the statement for open theories.
* `FurtherTheory.Costello.exists_pushforward_of_isFlat`: a flat open theory is extended by its
  push-forward, which is left adjoint to restriction of theories.
-/

universe w u v₁ v₂ v₃ u₁ u₂

namespace FurtherTheory.Costello

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization

section General

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {hf : f.IsHSplit}

/-- If every theory on `A` has a universal extension of which it is the restriction, these form a
fully faithful left adjoint of restriction. -/
theorem exists_adjunction_of_isHomotopyInitial
    (h : ∀ Φ : FieldTheory.{w, v₁, v₃, u₁} R A, ∃ (E : FieldTheory.{w, v₂, v₃, u₂} R B)
      (u : (theoryQuasiIso R A).Q.obj Φ ⟶
        (homotopyRestrict f hf).obj ((theoryQuasiIso R B).Q.obj E)),
      IsIso u ∧ IsHomotopyInitial u) :
    ∃ (F : HomotopyCategory.{w, v₁, v₃, u₁} R A ⥤ HomotopyCategory.{w, v₂, v₃, u₂} R B)
      (adj : F ⊣ homotopyRestrict f hf), IsIso adj.unit := by
  have h' : ∀ X : HomotopyCategory.{w, v₁, v₃, u₁} R A,
      ∃ (Y : HomotopyCategory.{w, v₂, v₃, u₂} R B) (u : X ⟶ (homotopyRestrict f hf).obj Y),
        IsIso u ∧ IsHomotopyInitial u := fun X => by
    obtain ⟨Φ, rfl⟩ := (Localization.Construction.objEquiv (theoryQuasiIso R A)).surjective X
    obtain ⟨E, u, hu⟩ := h Φ
    exact ⟨_, u, hu⟩
  choose Y u hu hi using h'
  let e (X : HomotopyCategory.{w, v₁, v₃, u₁} R A) (Z : HomotopyCategory.{w, v₂, v₃, u₂} R B) :
      (Y X ⟶ Z) ≃ (X ⟶ (homotopyRestrict f hf).obj Z) := Equiv.ofBijective _ (hi X Z)
  have he : ∀ X Z Z' (g : Z ⟶ Z') (k : Y X ⟶ Z),
      e X Z' (k ≫ g) = e X Z k ≫ (homotopyRestrict f hf).map g := fun X Z Z' g k => by
    simp [e]
  refine ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he, ?_⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have : (Adjunction.adjunctionOfEquivLeft e he).unit.app X = u X := by
    simp [Adjunction.adjunctionOfEquivLeft, e]
  rw [this]
  exact hu X

end General

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- **Open theories extend.**  Restriction from open–closed to open theories has a left adjoint on
the homotopy categories, and an open theory is the open part of its extension. -/
theorem exists_adjunction_openInclusion :
    ∃ (F : HomotopyCategory.{u, u, u, u} K (Open K d L) ⥤
        HomotopyCategory.{u, u, u, u} K (OpenClosed K d L))
      (adj : F ⊣ homotopyRestrict (openInclusion K d L) (isHSplit_openInclusion K d L)),
      IsIso adj.unit := by
  refine exists_adjunction_of_isHomotopyInitial fun Φ => ?_
  obtain ⟨⟨P, p, E, η, h⟩, h'⟩ := DerivedExtension.exists_isHomotopyInitial_openInclusion Φ
  obtain ⟨hP, hE, hp, hη, hu⟩ := h' P p E η h
  refine ⟨⟨E, hE⟩, _, ?_, hu⟩
  have := Localization.inverts (theoryQuasiIso K (Open K d L)).Q (theoryQuasiIso K (Open K d L))
    (ObjectProperty.homMk η : (⟨P, hP⟩ : FieldTheory.{u, u, u, u} K (Open K d L)) ⟶
      (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj ⟨E, hE⟩) hη
  exact IsIso.comp_isIso' inferInstance this

/-- **The push-forward of a flat open theory** is an open–closed theory that restricts to it up to
quasi-isomorphism, and its morphisms to a theory are those of the open theory to the restriction. -/
theorem exists_pushforward_of_isFlat (Φ : FieldTheory.{u, u, u, u} K (Open K d L))
    (hΦ : IsFlat Φ.obj) :
    ∃ (E : FieldTheory.{u, u, u, u} K (OpenClosed K d L))
      (η : Φ ⟶ (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj E),
      theoryQuasiIso K (Open K d L) η ∧ ∀ Ψ : FieldTheory.{u, u, u, u} K (OpenClosed K d L),
        Function.Bijective fun g : E ⟶ Ψ =>
          η ≫ (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).map g := by
  obtain ⟨E, η, h, -⟩ := DerivedExtension.exists_isPushforward_coend
    (DerivedExtension.openSplitting K d L) Φ.obj
  obtain ⟨-, hE, -, hη, -⟩ := (DerivedExtension.exists_isHomotopyInitial_openInclusion Φ).2 Φ.obj
    (𝟙 Φ.obj) E η ⟨hΦ, DerivedExtension.quasiIso_of_isIso _, h⟩
  refine ⟨⟨E, hE⟩, ObjectProperty.homMk η, hη, fun Ψ => ⟨fun g g' e => ?_, fun k => ?_⟩⟩
  · exact ObjectProperty.hom_ext _ ((h Ψ.obj).1 (congrArg (fun k => k.hom) e))
  · obtain ⟨g, hg⟩ := (h Ψ.obj).2 k.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

end FurtherTheory.Costello
