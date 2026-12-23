/-
The grid τ-invariant is unchanged by a grid move.
-/
import Canon.Grid.Tau
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.StabilizationSlide

/-!
# Invariance of `τ` under the grid moves

The `τ`-invariant of a grid diagram is unchanged by each of the four grid moves, for all grid
diagrams, of knots and of links.

For a grid diagram `G`, `Grid.Diagram.nonTorsionDegrees G` is the set of the integers `a` such
that the minus grid homology of `G` over the field with two elements has a bihomogeneous class of
Alexander grading `a` (in every component) that is killed by no power of any variable.  The
`τ`-invariant of `G` is minus the supremum of this set
(`Grid.Diagram.tau_eq_neg_sSup_nonTorsionDegrees`).

Let `(G, m, e)` and `(G', m', e')` be marked grid diagrams with the same minus and hat homology
over the field with two elements (`Grid.Diagram.MinusHatEquiv`), the marked columns `m i` and
`m' i` lying on the components number `i`.  The isomorphism of the minus homologies carries the
classes of constant Alexander grading `a` to classes of constant Alexander grading `a` and
commutes with the variables of the marked columns; as the variable of any column acts as the
variable of the marked column of its component (`Grid.Diagram.rename_smul_eq_rename_smul`), it
carries the classes that no power of any variable kills to such classes.  Hence the two diagrams
have the same Alexander gradings of non-torsion classes and the same `τ`-invariant
(`Grid.Diagram.MinusHatEquiv.tau_eq`).

A labelled grid move between validly labelled diagrams gives the same minus and hat homology
(`Grid.Diagram.isMoveInvariant_minusHatEquiv`, `Grid.Diagram.IsMoveInvariant.of_lMove`), so a
labelled grid move that starts from a diagram labelled by the numbers of its components does not
change `τ` (`Grid.Diagram.tau_eq_of_lMove`).

* A cyclic permutation and a commutation are labelled moves for suitable labels of the second
  diagram: `Grid.Diagram.tau_eq_of_isCyclicPermutation`, `Grid.Diagram.tau_eq_of_isCommutation`.
* A stabilization in which the new column stands next to the `X` of the split row is a labelled
  stabilization, the new column getting the label of the component of the split row:
  `Grid.Diagram.tau_eq_of_isStabilizationX`.  Every stabilization is obtained from one of these by
  commutations of columns and cyclic permutations
  (`Grid.Diagram.IsStabilization.exists_isStabilizationX`).
* A destabilization is the inverse of a stabilization.

## Main definitions

* `Grid.Diagram.nonTorsionDegrees`: the Alexander gradings of the non-torsion classes.

## Main results

* `Grid.Diagram.tau_eq_of_move`: a grid move does not change `τ`.
-/

namespace Grid

namespace Diagram

/-- The Alexander gradings of the non-torsion classes of a grid diagram `G`: the integers `a`
such that the minus grid homology of `G` over the field with two elements has a bihomogeneous
class, of some Maslov grading and of Alexander grading `a` in every component, that is killed by
no power of the variable of any column. -/
def nonTorsionDegrees {n : ℕ} (G : Diagram n) : Set ℤ :=
  {a : ℤ | ∃ d : ℤ, ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
    ∀ (i : Fin n) (m : ℕ), (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0}

/-- The `τ`-invariant of a grid diagram is minus the supremum of the Alexander gradings of its
non-torsion classes. -/
theorem tau_eq_neg_sSup_nonTorsionDegrees {n : ℕ} (G : Diagram n) :
    G.tau = -sSup G.nonTorsionDegrees := rfl

section MinusHat

variable {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n} {m' : Fin l → Fin n'}
  {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l}

/-- If two marked grid diagrams have the same minus and hat homology over the field with two
elements, and the marked column `m' i` of the second lies on its component number `i`, then every
Alexander grading of a non-torsion class of the first is one of the second. -/
theorem MinusHatEquiv.nonTorsionDegrees_subset
    (h : G.MinusHatEquiv (ZMod 2) G' m m' e e' (fun _ => 1) (fun _ => 1))
    (hm' : ∀ i, e' (G'.comp (m' i)) = i) : G.nonTorsionDegrees ⊆ G'.nonTorsionDegrees := by
  obtain ⟨⟨Φ, hΦ, hpiece⟩, -⟩ := h
  have hS' : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n' => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero rfl _
  rintro a ⟨d, ξ, hξ, hnt⟩
  refine ⟨d, Φ ξ, ?_, fun i' r hzero => ?_⟩
  · have h1 := hpiece d (fun _ => (a : ℚ))
    rw [← h1]
    exact ⟨ξ, hξ, rfl⟩
  · have hcomp : ∀ _ : Unit, G'.comp i' = G'.comp (m' (e' (G'.comp i'))) := fun _ =>
      e'.injective (hm' _).symm
    have h2 := G'.rename_smul_eq_rename_smul (ZMod 2) hS' (fun _ : Unit => i')
      (fun _ : Unit => m' (e' (G'.comp i'))) hcomp (MvPolynomial.X () ^ r) (Φ ξ)
    have h3 := hΦ (MvPolynomial.X (e' (G'.comp i')) ^ r) ξ
    rw [map_pow, MvPolynomial.rename_X] at h2 h3
    rw [map_pow, MvPolynomial.rename_X] at h2 h3
    rw [h2, ← h3] at hzero
    exact hnt _ r (Φ.injective (hzero.trans (map_zero Φ).symm))

/-- Two marked grid diagrams with the same minus and hat homology over the field with two
elements, whose marked columns number `i` lie on the components number `i`, have the same
`τ`-invariant. -/
theorem MinusHatEquiv.tau_eq
    (h : G.MinusHatEquiv (ZMod 2) G' m m' e e' (fun _ => 1) (fun _ => 1))
    (hm : ∀ i, e (G.comp (m i)) = i) (hm' : ∀ i, e' (G'.comp (m' i)) = i) : G.tau = G'.tau := by
  rw [tau_eq_neg_sSup_nonTorsionDegrees, tau_eq_neg_sSup_nonTorsionDegrees,
    Set.Subset.antisymm (h.nonTorsionDegrees_subset hm') (h.symm.nonTorsionDegrees_subset hm)]

end MinusHat

variable {n : ℕ}

/-- A labelled grid move that starts from a diagram whose columns are labelled by the numbers of
their components does not change `τ`. -/
theorem tau_eq_of_lMove {n' l : ℕ} {G : Diagram n} {G' : Diagram n'} (e : G.Component ≃ Fin l)
    {lab' : Fin n' → Fin l} (hL : LMove l ⟨n, G, fun c => e (G.comp c)⟩ ⟨n', G', lab'⟩) :
    G.tau = G'.tau := by
  obtain ⟨e', he'⟩ := hL.exists_equiv e fun _ => rfl
  obtain ⟨m, hm⟩ := G.exists_marking e fun _ => rfl
  obtain ⟨m', hm'⟩ := G'.exists_marking e' he'
  have hE := (isMoveInvariant_minusHatEquiv (ZMod 2)).of_lMove hL e (fun _ => rfl) e' he' m hm
    m' hm' (isSignFunction_of_two_eq_zero rfl fun _ : EmptyRectB n => (1 : ℤˣ))
    (isSignFunction_of_two_eq_zero rfl fun _ : EmptyRectB n' => (1 : ℤˣ))
  exact hE.tau_eq hm fun i => by rw [he', hm']

/-- `τ` is unchanged by a cyclic permutation. -/
theorem tau_eq_of_isCyclicPermutation {G G' : Diagram n} (h : G.IsCyclicPermutation G') :
    G.tau = G'.tau := by
  obtain ⟨a, b, hO, hX⟩ := h
  exact tau_eq_of_lMove (Fintype.equivFin G.Component)
    (lab' := fun c => Fintype.equivFin G.Component (G.comp (finCycle b c)))
    (Or.inl ⟨_, G, G', _, _, rfl, rfl, Or.inl ⟨a, b, hO, hX, fun _ => rfl⟩⟩)

/-- `τ` is unchanged by a commutation, of two adjacent columns or of two adjacent rows. -/
theorem tau_eq_of_isCommutation {G G' : Diagram n} (h : G.IsCommutation G') : G.tau = G'.tau := by
  rcases h with ⟨i, j, h1, h2, h3, hO, hX⟩ | ⟨i, j, h1, h2, h3, hO, hX⟩
  · refine tau_eq_of_lMove (Fintype.equivFin G.Component)
      (lab' := fun c => Fintype.equivFin G.Component (G.comp (Equiv.swap i j c)))
      (Or.inl ⟨_, G, G', _, _, rfl, rfl,
        Or.inr (Or.inl ⟨i, j, h1, h2, h3, hO, hX, fun c => ?_⟩)⟩)
    change Fintype.equivFin G.Component (G.comp (Equiv.swap i j (Equiv.swap i j c))) =
      Fintype.equivFin G.Component (G.comp c)
    rw [Equiv.swap_apply_self]
  · exact tau_eq_of_lMove (Fintype.equivFin G.Component)
      (lab' := fun c => Fintype.equivFin G.Component (G.comp c))
      (Or.inl ⟨_, G, G', _, _, rfl, rfl, Or.inr (Or.inr ⟨i, j, h1, h2, h3, hO, hX, rfl⟩)⟩)

/-- `τ` is unchanged by a commutation of two adjacent columns. -/
theorem tau_eq_of_isColumnCommutation {G G' : Diagram n} (h : G.IsColumnCommutation G') :
    G.tau = G'.tau :=
  tau_eq_of_isCommutation (isCommutation_iff.2 (Or.inl h))

/-- `τ` is unchanged by a stabilization in which the new column stands next to the column of the
`X` of the row that is split. -/
theorem tau_eq_of_isStabilizationX {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilizationX G') : G.tau = G'.tau := by
  obtain ⟨j, p, rO, rX, hr, ⟨c, hc, hp⟩, hO, hX, hOp, hXp⟩ := h
  refine tau_eq_of_lMove (Fintype.equivFin G.Component)
    (lab' := p.insertNth (Fintype.equivFin G.Component (G.comp (G.O.symm j)))
      fun c => Fintype.equivFin G.Component (G.comp c))
    (Or.inr ⟨_, G, G', _, _,
      ⟨j, p, rO, rX, hr, ⟨c, Or.inr hc, hp⟩, hO, hX, hOp, hXp, fun c => ?_, ?_⟩,
      Or.inl ⟨rfl, rfl⟩⟩)
  · rw [Fin.insertNth_apply_succAbove]
  · rw [Fin.insertNth_apply_same]

/-- `τ` is unchanged by a stabilization. -/
theorem tau_eq_of_isStabilization {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') : G.tau = G'.tau := by
  obtain ⟨G'', hx, hchain⟩ := h.exists_isStabilizationX
  rw [tau_eq_of_isStabilizationX hx]
  clear h
  induction hchain with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with h1 | h1
    · exact ih.trans (tau_eq_of_isColumnCommutation h1)
    · exact ih.trans (tau_eq_of_isCyclicPermutation h1)

/-- **The `τ`-invariant of a grid diagram is unchanged by a grid move**: a cyclic permutation, a
commutation, a stabilization or a destabilization. -/
theorem tau_eq_of_move {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} (h : Move G G') :
    G.tau = G'.tau := by
  cases h with
  | cyclicPermutation h => exact tau_eq_of_isCyclicPermutation h
  | commutation h => exact tau_eq_of_isCommutation h
  | stabilization h => exact tau_eq_of_isStabilization h
  | destabilization h => exact (tau_eq_of_isStabilization h).symm

end Diagram

end Grid
