/-
The grid moves give filtered quasi-isomorphisms of the grid complexes of marked diagrams.
-/
import Canon.Lemmas.Grid.CommutationFiltered
import Canon.Lemmas.Grid.FilteredEquiv
import Canon.Lemmas.Grid.MoveInvariant
import Canon.Lemmas.Grid.RemarkFiltered
import Canon.Lemmas.Grid.StabilizationFiltered
import Canon.Lemmas.Grid.StabilizationXMinusHat
import Canon.Lemmas.Grid.SymmetryFiltered

/-!
# The grid moves and the filtered quasi-isomorphism type of the grid complex

The relation `Grid.Diagram.FilteredEquiv` between marked grid diagrams is invariant under the
grid moves (`Grid.Diagram.isMoveInvariant_filteredEquiv`): it holds between a validly marked
diagram and itself with other signs or another marking, its transpose, a cyclic permutation, a
commutation of two adjacent columns and a stabilization next to an `X`.
-/

namespace Grid

namespace Diagram

open Equiv

variable {n l : ℕ} {k : Type*} [CommRing k]

/-- **Commutation of two adjacent columns**: the signed count of all pentagons is a filtered
quasi-isomorphism. -/
theorem filteredEquiv_of_swap {G G' : Diagram n} {i j : Fin n} (hij : (i : ℕ) + 1 = j)
    (harc : OnOneArc (G.O i) (G.X i) (G.O j) (G.X j))
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c))
    (hme : ∀ i, e (G.comp (m i)) = i) {S S' : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.FilteredEquiv k G' m (Equiv.swap i j ∘ m) e e' S S' :=
  have hme' : ∀ a, e' (G'.comp ((Equiv.swap i j ∘ m) a)) = a := fun a => by
    rw [Function.comp_apply, hee', hme]
  (filteredEquiv_of_swap_of_signs hij harc hO hX e e' hee' hme hS).trans
    (G'.filteredEquiv_of_isSignFunction _ e' hme' hS hS') hme' hS

/-- **Stabilization next to an `X`**: the column `c` of `G` is the column `p.succAbove c` of
`G'`, where `p` is the new column. -/
theorem filteredEquiv_of_stabilizationX {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n}
    {p rO rX : Fin (n + 1)}
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    (hc : ∃ c : Fin n, G.X c = j ∧
      ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p))
    (hO : ∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i))
    (hX : ∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i))
    (hOp : G'.O p = rX) (hXp : G'.X p = rO)
    {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c))
    (hme : ∀ i, e (G.comp (m i)) = i)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.FilteredEquiv k G' m (p.succAbove ∘ m) e e' S S' := by
  have h : G.StabX G' j p rO rX := StabX.of_exists_column hr hc hO hX hOp hXp
  have hme' : ∀ a, e' (G'.comp ((p.succAbove ∘ m) a)) = a := fun a => by
    rw [Function.comp_apply, hee', hme]
  obtain ⟨T, T', hTT', hT₁, hT₂⟩ :=
    exists_signAssignment_isSignRestriction_three n (G.X.symm j).succ j.succ
  exact ((G.filteredEquiv_of_isSignFunction m e hme hS (T.isSignFunction k)).trans
    (h.filteredEquiv e e' hee' hme (T.isSignFunction k) (T'.isSignFunction k) hTT' hT₁ hT₂)
    hme (T.isSignFunction k)).trans
    (G'.filteredEquiv_of_isSignFunction (p.succAbove ∘ m) e' hme' (T'.isSignFunction k) hS')
    hme' (T'.isSignFunction k)

/-- **The relation `FilteredEquiv` is invariant under the grid moves.** -/
theorem isMoveInvariant_filteredEquiv (k : Type*) [CommRing k] :
    IsMoveInvariant (l := l) k (fun G G' m m' e e' S S' => G.FilteredEquiv k G' m m' e e' S S')
    where
  symm h := h.symm
  trans h h' hme' hS' := h.trans h' hme' hS'
  of_isSignFunction G m e hme _ _ hS₁ hS₂ := G.filteredEquiv_of_isSignFunction m e hme hS₁ hS₂
  of_comp_eq G _ _ e hme hme₂ _ hS := G.filteredEquiv_of_comp_eq e hme hme₂ hS
  of_transpose e e' eT eT' heT heT' hme hme' _ _ _ _ hS hS' hT hT' h :=
    filteredEquiv_of_transpose e e' eT eT' heT heT' hme hme' hS hS' hT hT' h
  of_finCycle a b hO hX m e e' hee' hme _ _ hS hS' :=
    filteredEquiv_of_finCycle a b hO hX m e e' hee' hme hS hS'
  of_swap hij harc hO hX _ e e' hee' hme _ _ hS hS' :=
    filteredEquiv_of_swap hij harc hO hX e e' hee' hme hS hS'
  of_stabilizationX hr hc hO hX hOp hXp _ e e' hee' hme _ _ hS hS' :=
    filteredEquiv_of_stabilizationX hr hc hO hX hOp hXp e e' hee' hme hS hS'

end Diagram

end Grid
