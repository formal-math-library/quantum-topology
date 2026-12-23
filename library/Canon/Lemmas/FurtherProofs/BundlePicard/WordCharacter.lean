/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Characters of words

A line bundle on the stack of bundles on a curve has frames over the bundles glued by words in the
root elements of the group.  The comparison of these frames gives numbers for all words whose product
has no pole at some points.

## Main definitions

* `HopfAlgebra.CellDatum.IsRegularWord`: words without pole.
* `HopfAlgebra.CellDatum.IsWordCharacter`: characters of the words without pole.
* `HopfAlgebra.CellDatum.IsDualPair`: functions with a simple pole and a simple zero at a point.
* `HopfAlgebra.CellDatum.poleWord`: words whose poles cancel.
-/

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry (ArcGroup)
open LaurentSeries (degreeGE expand)

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

section

variable {A S : Type} [CommRing A] [Algebra ℂ A]

/-- The values at a point of the parameters. -/
def evalParam (A : Type) [CommRing A] [Algebra ℂ A] {R : Type} [CommRing R] [Algebra ℂ R]
    (y : R →ₐ[ℂ] ℂ) : R ⊗[ℂ] A →ₐ[ℂ] A :=
  (Algebra.TensorProduct.lid ℂ A).toAlgHom.comp (Algebra.TensorProduct.map y (AlgHom.id ℂ A))

/-- Expansions at the points of `S` are **dense**: the elements of `A` have finitely many poles and
approximate any series at finitely many points without further poles. -/
structure IsDenseFamily (ε : S → A →ₐ[ℂ] LaurentSeries ℂ) : Prop where
  finite_poles (a : A) : {s | ε s a ∉ degreeGE 0}.Finite
  exists_sub_mem (F : Finset S) (f : S → LaurentSeries ℂ) (n : ℤ) :
    ∃ a, (∀ s ∈ F, ε s a - f s ∈ degreeGE n) ∧ ∀ s ∉ F, ε s a ∈ degreeGE 0

/-- The element `p` has a simple pole at `s` and `z` a simple zero, with product `1` there, and both
have no other poles. -/
structure IsDualPair (ε : S → A →ₐ[ℂ] LaurentSeries ℂ) (s : S) (p z : A) : Prop where
  pole_mem : ε s p ∈ degreeGE (-1)
  zero_mem : ε s z ∈ degreeGE 1
  coeff_mul : (ε s p * ε s z).coeff 0 = 1
  mem_of_ne (s' : S) (h : s' ≠ s) : ε s' p ∈ degreeGE 0 ∧ ε s' z ∈ degreeGE 0

end

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y) {A S : Type} [CommRing A] [Algebra ℂ A]

/-- The product of the root elements of a word has no pole at the points of `S`. -/
def IsRegularWord {R : Type} [CommRing R] [Algebra ℂ R] (ε : S → A →ₐ[ℂ] LaurentSeries R)
    (w : List (ι × A)) : Prop :=
  ∀ s, pointsMap ℂ H (ε s) (D.word w) ∈ (ArcGroup.toLoopGroup ℂ H R).range

/-- A **character** of the words without pole at the points of `S`: it is multiplicative, and its
values at a word with parameters are a function without zeros. -/
structure IsWordCharacter (ε : S → A →ₐ[ℂ] LaurentSeries ℂ) (φ : List (ι × A) → ℂˣ) : Prop where
  map_append {w w' : List (ι × A)} (h : D.IsRegularWord ε w) (h' : D.IsRegularWord ε w') :
    φ (w ++ w') = φ w * φ w'
  map_zero {w : List (ι × A)} (h : ∀ p ∈ w, p.2 = 0) : φ w = 1
  exists_unit {R : Type} [CommRing R] [Algebra ℂ R] {w : List (ι × R ⊗[ℂ] A)}
    (h : D.IsRegularWord (fun s => expand (ε s) R) w) :
    ∃ u : Rˣ, ∀ y : R →ₐ[ℂ] ℂ, (φ (w.map (Prod.map id (evalParam A y))) : ℂ) = y u

/-- The word of the root elements `x_i(α p)`, `x_(-i)(β z)`, `x_i(-α (1 + α β)⁻¹ p)`.  If `p` has a simple
pole where `z` has a simple zero, its poles cancel. -/
def poleWord (i : ι) (p z : A) (α β : ℂ) : List (ι × A) :=
  [(i, α • p), (D.opp i, β • z), (i, -(α / (1 + α * β)) • p)]

end HopfAlgebra.CellDatum
