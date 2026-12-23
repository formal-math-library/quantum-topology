/-
The odd Khovanov chains have a bigraded basis indexed by the enhanced states.
-/
import Canon.Khovanov.Odd.Homology
import Canon.Khovanov.Basic
import Canon.Lemmas.Khovanov.Odd.LabelBasis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.StdBasis

/-!
# The basis of enhanced states of the odd complex

An enhanced state gives, at its state, the wedge of the circles labelled `x`.  These chains form
a basis of the odd chain group, and the chains of bidegree `(i, j)` are spanned by the enhanced
states of height `i + n₋` and degree `j - n₊ + 2 n₋`, as in the even theory.
-/

namespace KhovanovOdd

open Module Diagram OddKhovanov KhovanovB

universe u

variable (R : Type u) [CommRing R] (D : PD)

/-- The labelled wedges at one state. -/
noncomputable abbrev circleBasis (s : D.State) :
    Basis (D.Circle s → Bool) R (CircleExterior R D s) :=
  labelBasis (Finsupp.basisSingleOne (R := R) (ι := D.Circle s))

/-- The basis of the odd chain group indexed by the enhanced states. -/
noncomputable def chainBasis : Basis (EnhancedState D) R (∀ s, CircleExterior R D s) :=
  (Pi.basis (circleBasis R D)).reindex (EnhancedState.equivSigma D).symm

variable {R D}

/-- The coordinate of a chain at an enhanced state is the coordinate of its component at the
state. -/
theorem chainBasis_repr (f : (∀ s, CircleExterior R D s)) (x : EnhancedState D) :
    (chainBasis R D).repr f x = (circleBasis R D x.state).repr (f x.state) x.label := by
  unfold chainBasis
  rw [Basis.repr_reindex_apply, Pi.basis_repr]
  rfl

/-- The basis vector of an enhanced state is its wedge placed at its state. -/
theorem chainBasis_apply (x : EnhancedState D) :
    chainBasis R D x = LinearMap.single R (CircleExterior R D) x.state
      (circleBasis R D x.state x.label) := by
  unfold chainBasis
  rw [Basis.reindex_apply, Pi.basis_apply]
  rfl

/-- The degree of an enhanced state in terms of the number of labels `x`. -/
theorem qDegree_eq (x : EnhancedState D) :
    x.qDegree = (Fintype.card (D.Circle x.state) : ℤ) -
      2 * ((Finset.univ.filter fun C => x.label C = true).card : ℤ) + x.height := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (D.Circle x.state)))
    (fun C => x.label C = true)
  simp only [Bool.not_eq_true] at h
  rw [Finset.card_univ] at h
  unfold EnhancedState.qDegree
  omega

/-- The chains of bidegree `(i, j)` are those supported on the enhanced states of height
`i + n₋` and degree `j - n₊ + 2 n₋`. -/
theorem mem_chainPiece_iff (o : D.Orientation) (i j : ℤ) (f : (∀ s, CircleExterior R D s)) :
    f ∈ chainPiece R D o i j ↔ ∀ x, (chainBasis R D).repr f x ≠ 0 →
      x.height = i + (Finset.univ.filter fun c => D.sign o c = -1).card ∧
      x.qDegree = j - (Finset.univ.filter fun c => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card := by
  simp only [chainPiece, Submodule.mem_pi, Set.mem_univ, true_implies,
    mem_iSup_exteriorPower_iff (Finsupp.basisSingleOne (R := R))]
  constructor
  · intro h x hx
    rw [chainBasis_repr] at hx
    have h' := h x.state x.label hx
    rw [qDegree_eq]
    unfold EnhancedState.height
    simp only [PD.Crossing] at *
    omega
  · intro h s l hl
    have h' := h ⟨s, l⟩ (by rwa [chainBasis_repr])
    rw [qDegree_eq] at h'
    unfold EnhancedState.height at h'
    simp only [PD.Crossing] at *
    omega

end KhovanovOdd
