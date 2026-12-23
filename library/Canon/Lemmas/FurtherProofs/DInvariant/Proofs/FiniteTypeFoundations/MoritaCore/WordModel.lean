import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FindSyntax
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Tables of words

An endomorphism of a free group is given by the table of the reduced words of the images of the
generators.  Composition of tables models composition, so identities between products of given
automorphisms are finite computations.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.Represents.mul`: the table of a
  product.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.represents_prod`: the table of a
  product of a list. -/

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

variable {α : Type*}

/-- A table of words, one for each generator. -/
@[reducible] def WordTable (α : Type*) : Type _ := α → List (α × Bool)

variable [DecidableEq α] in
/-- The reduced words of the composite of two tables. -/
def WordTable.comp (L L' : WordTable α) : WordTable α := fun a =>
  FreeGroup.reduce
    ((L' a).flatMap fun p => cond p.2 (L p.1) (FreeGroup.invRev (L p.1)))

/-- The automorphism `φ` has the table `L`. -/
def Represents (φ : MulAut (FreeGroup α)) (L : WordTable α) : Prop :=
  ∀ a, φ (FreeGroup.of a) = FreeGroup.mk (L a)

/-- The image of a word under an automorphism with a given table. -/
theorem Represents.apply_mk {φ : MulAut (FreeGroup α)} {L : WordTable α} (h : Represents φ L)
    (w : List (α × Bool)) : φ (FreeGroup.mk w) =
      FreeGroup.mk (w.flatMap fun p => cond p.2 (L p.1) (FreeGroup.invRev (L p.1))) := by
  induction w with
  | nil => exact map_one φ
  | cons p w ih =>
    rw [show FreeGroup.mk (p :: w) = FreeGroup.mk [p] * FreeGroup.mk w from rfl, map_mul, ih,
      List.flatMap_cons, ← FreeGroup.mul_mk]
    congr 1
    obtain ⟨a, b⟩ := p
    cases b
    · rw [show FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ from rfl, map_inv, h]
      rfl
    · exact h a

variable [DecidableEq α] in
/-- **The table of a product.** -/
theorem Represents.mul {φ ψ : MulAut (FreeGroup α)} {L L' : WordTable α} (h : Represents φ L)
    (h' : Represents ψ L') : Represents (φ * ψ) (L.comp L') := fun a => by
  rw [MulAut.mul_apply, h', h.apply_mk, WordTable.comp, FreeGroup.reduce.self]

/-- The table of the unit. -/
def WordTable.id : WordTable α := fun a => [(a, true)]

/-- The table of the unit represents it. -/
theorem represents_one : Represents (1 : MulAut (FreeGroup α)) WordTable.id := fun _ => rfl

variable [DecidableEq α] in
/-- **The table of the product of a list.** -/
theorem represents_prod {ι : Type*} (φ : ι → MulAut (FreeGroup α)) (L : ι → WordTable α)
    (h : ∀ i, Represents (φ i) (L i)) (l : List ι) :
    Represents (l.map φ).prod ((l.map L).foldl WordTable.comp WordTable.id) := by
  induction l using List.reverseRecOn with
  | nil => exact represents_one
  | append_singleton l i ih =>
    rw [List.map_append, List.prod_append, List.map_append, List.foldl_append]
    simpa using ih.mul (h i)

variable [DecidableEq α] in
/-- Automorphisms with equal reduced tables are equal. -/
theorem Represents.ext {φ ψ : MulAut (FreeGroup α)} {L L' : WordTable α} (h : Represents φ L)
    (h' : Represents ψ L') (he : ∀ a, FreeGroup.reduce (L a) = FreeGroup.reduce (L' a)) :
    φ = ψ := by
  refine MulEquiv.ext fun x => DFunLike.congr_fun
    (FreeGroup.ext_hom φ.toMonoidHom ψ.toMonoidHom fun a => ?_) x
  change φ (FreeGroup.of a) = ψ (FreeGroup.of a)
  rw [h, h', ← FreeGroup.reduce.self (L := L a), he, FreeGroup.reduce.self]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
