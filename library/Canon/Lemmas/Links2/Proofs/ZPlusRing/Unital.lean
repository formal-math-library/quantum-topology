import Canon.RingTheory.ZPlusRing
import Canon.RingTheory.ZPlusRing.Basic
import Canon.Other.Proofs.Category.BasedRing.Basic

/-!
# Unital `ℤ₊`-rings: the predicate of the proofs and the official notions

The proofs on fusion rings use the predicates `Canon.IsZPlusBasis`, `Canon.IsZPlusRing` and
`Canon.IsUnitalZPlusRing` on a basis of a ring over the integers. The library states the same
notions twice: as the predicates `IsZPlusBasis`, `IsZPlusRing` and `IsUnitalZPlusRing`, and as the
structure `ZPlusRing` with the predicate `ZPlusRing.IsUnital`. This file proves that all of them
agree, for every ring and every basis.
-/

namespace Published2.Links.ZPlusRing

open Module

variable {ι A : Type*} [Ring A]

/-- The `ℤ₊`-bases of the proofs are the official ones. -/
theorem isZPlusBasis_iff (b : Basis ι ℤ A) : Canon.IsZPlusBasis b ↔ b.IsZPlusBasis :=
  Iff.rfl

/-- A basis makes a ring a `ℤ₊`-ring in the sense of the proofs exactly when it is the basis of an
official `ℤ₊`-ring. -/
theorem isZPlusRing_iff (b : Basis ι ℤ A) :
    Canon.IsZPlusRing b ↔ ∃ R : _root_.ZPlusRing ι A, R.basis = b :=
  ⟨fun h => ⟨⟨b, h.isZPlusBasis, h.repr_one_nonneg⟩, rfl⟩, by
    rintro ⟨R, rfl⟩
    exact ⟨R.isZPlusBasis, R.repr_one_nonneg⟩⟩

/-- The bases that make a ring a `ℤ₊`-ring in the sense of the proofs correspond one to one to the
official `ℤ₊`-rings on it; the correspondence keeps the basis. -/
def equivZPlusRing : {b : Basis ι ℤ A // Canon.IsZPlusRing b} ≃ _root_.ZPlusRing ι A where
  toFun b := ⟨b, b.2.isZPlusBasis, b.2.repr_one_nonneg⟩
  invFun R := ⟨R.basis, R.isZPlusBasis, R.repr_one_nonneg⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A `ℤ₊`-ring is unital in the sense of the proofs exactly when the corresponding official
`ℤ₊`-ring is unital. -/
theorem isUnitalZPlusRing_iff_equivZPlusRing (b : {b : Basis ι ℤ A // Canon.IsZPlusRing b}) :
    Canon.IsUnitalZPlusRing b.1 ↔ (equivZPlusRing b).IsUnital :=
  ⟨fun h => h.one_mem_basis, fun h => ⟨b.2, h⟩⟩

/-- A basis makes a ring a unital `ℤ₊`-ring in the sense of the proofs exactly when it is the basis
of an official `ℤ₊`-ring that is unital. -/
theorem isUnitalZPlusRing_iff (b : Basis ι ℤ A) :
    Canon.IsUnitalZPlusRing b ↔ ∃ R : _root_.ZPlusRing ι A, R.basis = b ∧ R.IsUnital := by
  constructor
  · intro h
    exact ⟨equivZPlusRing ⟨b, h.toIsZPlusRing⟩, rfl, h.one_mem_basis⟩
  · rintro ⟨R, rfl, h⟩
    exact ⟨⟨R.isZPlusBasis, R.repr_one_nonneg⟩, h⟩

/-- The predicate of the proofs for unital `ℤ₊`-rings is equivalent to the official predicate on
bases. The official one leaves out that the coefficients of the identity are non-negative, which
follows when the identity is a basis element. -/
theorem isUnitalZPlusRing_iff_isUnitalZPlusRing (b : Basis ι ℤ A) :
    Canon.IsUnitalZPlusRing b ↔ IsUnitalZPlusRing b := by
  constructor
  · intro h
    exact ⟨h.isZPlusBasis, h.one_mem_basis⟩
  · rintro ⟨hb, i, hi⟩
    refine ⟨⟨hb, fun k => ?_⟩, i, hi⟩
    classical
    rw [← hi, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp

end Published2.Links.ZPlusRing
