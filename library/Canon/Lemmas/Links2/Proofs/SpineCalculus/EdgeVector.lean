/-
The changes of the charges of a complex of tetrahedra are the official ones.
-/
import Canon.Lemmas.Links2.Proofs.SpineCalculus.ListedComplex
import Canon.Published2.ChargeLattice
import Canon.Published2.FacePairing
import Canon.Published2.GluingOrientation

/-!
# The vectors of the edges of a listed complex

Values on the edges of a triangulation change the charges of its tetrahedra.  In the proofs about
state sums the charges are residues, and the change is twice the official one.

## Main results

* `Published2.Links.ListedComplex.isOrientation_sign`: the orientation of a listed complex.
* `Published2.Links.ListedComplex.edgeVector_eq`: the change of the charges.
-/

noncomputable section

open Finset SpineCalculus TuraevViro
open scoped Classical

namespace Published2.Links.ListedComplex

variable (K : TetComplex) (ℓ : K.Tet → Equiv.Perm (Fin 4)) (I : Prop)

/-- The value on a pair of opposite edges is a sum over the two edges.  The pairs `02|13` and
`03|12` are numbered in different orders. -/
theorem typeValue_eq {M : Type*} [AddCommMonoid M] (l : K.Edge → M) (t : K.Tet) (i : Fin 3) :
    K.typeValue ℓ l t i = ∑ y with y.parameterIndex = Equiv.swap 1 2 i,
      l (edgeMap K ℓ I ((glued K ℓ I).edge t y)) := by
  have h (p q : Fin 4) (hpq : p ≠ q) : l (edgeMap K ℓ I ((glued K ℓ I).edge t
      ⟨{p, q}, card_pair hpq⟩)) = l (K.listEdge ℓ t p q) :=
    congrArg l (setEdge_pair K ℓ t rfl)
  have h' : TetEdge.parameterIndex ⟨{0, 1}, rfl⟩ = 0 ∧ TetEdge.parameterIndex ⟨{2, 3}, rfl⟩ = 0 ∧
      TetEdge.parameterIndex ⟨{0, 2}, rfl⟩ = 1 ∧ TetEdge.parameterIndex ⟨{1, 3}, rfl⟩ = 1 ∧
      TetEdge.parameterIndex ⟨{0, 3}, rfl⟩ = 2 ∧ TetEdge.parameterIndex ⟨{1, 2}, rfl⟩ = 2 := by
    decide
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h'
  rw [sum_filter, QuantumHyperbolic.sum_tetEdge _ 1]
  simp only [Equiv.Perm.coe_one, id, h₀, h₁, h₂, h₃, h₄, h₅]
  fin_cases i <;> simp [TetComplex.typeValue, TetComplex.oppositePair, Equiv.swap_apply_def] <;>
    exact congrArg₂ (· + ·) (h _ _ (by decide)).symm (h _ _ (by decide)).symm

/-- The signs of the listings orient the triangulation. -/
theorem isOrientation_sign : GluingOrientation.IsOrientation
    (FacePairing.facePairing (glued K ℓ I)) fun t => Equiv.Perm.sign (ℓ t) := by
  rintro ⟨t, a⟩
  obtain ⟨f, b, h⟩ := (glued K ℓ I).exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  have hs : Equiv.Perm.sign ((glued K ℓ I).perm f) =
      -(Equiv.Perm.sign (ℓ (K.side (f, true)).1) * Equiv.Perm.sign (ℓ (K.side (f, false)).1)) := by
    simp [K.sign_perm]
  have key : ∀ u v : ℤˣ, u = -(-(u * v) * v) ∧ u = -(-(v * u) * v) := by decide
  cases b
  · change Equiv.Perm.sign (ℓ ((glued K ℓ I).neighbourSide _ _).1) =
      -(Equiv.Perm.sign ((glued K ℓ I).gluingPerm _ _) * _)
    rw [GluedTetrahedra.neighbourSide_side_false, GluedTetrahedra.gluingPerm_side_false, hs]
    exact (key _ _).1
  · change Equiv.Perm.sign (ℓ ((glued K ℓ I).neighbourSide _ _).1) =
      -(Equiv.Perm.sign ((glued K ℓ I).gluingPerm _ _) * _)
    rw [GluedTetrahedra.neighbourSide_side_true, GluedTetrahedra.gluingPerm_side_true,
      Equiv.Perm.sign_symm, hs]
    exact (key _ _).2

/-- **The vectors of the edges.**  In a triangulation oriented by the signs of its listings,
`SpineCalculus.TetComplex.edgeVector` is twice the official change of the charges, modulo `N`. -/
theorem edgeVector_eq (N : ℕ) (l : K.Edge → ℤ) (t : K.Tet) (x : TetEdge) :
    K.edgeVector ℓ N (fun e => (l e : ZMod N)) t (Equiv.swap 1 2 x.parameterIndex) =
      2 * (ChargeLattice.chargeChange (glued K ℓ I) (fun t => Equiv.Perm.sign (ℓ t))
        (l ∘ edgeMap K ℓ I) t x : ZMod N) := by
  have h : ∀ i : Fin 3, Equiv.swap 1 2 (Equiv.swap 1 2 i + 2) = i + 1 ∧
      Equiv.swap 1 2 (Equiv.swap 1 2 i + 1) = i + 2 := by decide
  rw [TetComplex.edgeVector, TetComplex.listSign_eq, typeValue_eq K ℓ I, typeValue_eq K ℓ I,
    (h _).1, (h _).2, ChargeLattice.chargeChange]
  push_cast
  simp only [mul_assoc, Function.comp_apply]

end Published2.Links.ListedComplex
