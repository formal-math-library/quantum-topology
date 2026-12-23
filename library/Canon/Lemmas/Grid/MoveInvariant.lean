/-
Relations between marked grid diagrams that are invariant under the grid moves.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.ValidLabelling

/-!
# Relations between marked grid diagrams invariant under the grid moves

A marked grid diagram is a grid diagram `G` with a numbering `e` of its components by `Fin l`, a
marked column `m i` on the component number `i`, and signs `S` for its empty rectangles.  The
invariance theorems for grid homology and for the grid complex have the same shape: a relation
between marked diagrams holds for two diagrams that present the same link with numbered
components.  `Grid.Diagram.IsMoveInvariant` lists what such a relation has to satisfy, move by
move.
-/

namespace Grid

namespace Diagram

open Equiv

variable {l : ℕ}

/-- A relation between marked grid diagrams of any grid numbers, whose components are numbered
by `Fin l`: the arguments are the two diagrams, their marked columns, the numberings of their
components and their signs. -/
abbrev MarkedRel (l : ℕ) : Type :=
  ∀ {n n' : ℕ} (G : Diagram n) (G' : Diagram n'), (Fin l → Fin n) → (Fin l → Fin n') →
    (G.Component ≃ Fin l) → (G'.Component ≃ Fin l) → (EmptyRectB n → ℤˣ) → (EmptyRectB n' → ℤˣ) →
      Prop

/-- A relation between marked grid diagrams is invariant under the grid moves, for signs that
can serve over `k`: it is symmetric, transitive through validly marked diagrams, it holds
between two validly marked diagrams whose transposes it relates, and it holds between a validly
marked diagram and

* itself with other signs, and itself with another valid marking;
* a cyclic permutation of it;
* the diagram with two adjacent columns commuted;
* a stabilization of it next to an `X`. -/
structure IsMoveInvariant (k : Type*) [CommRing k] (E : MarkedRel l) : Prop where
  /-- The relation is symmetric. -/
  symm : ∀ {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ},
    E G G' m m' e e' S S' → E G' G m' m e' e S' S
  /-- The relation is transitive through a validly marked diagram with signs that can serve. -/
  trans : ∀ {n n' n'' : ℕ} {G : Diagram n} {G' : Diagram n'} {G'' : Diagram n''}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} {m'' : Fin l → Fin n''}
    {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l} {e'' : G''.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} {S'' : EmptyRectB n'' → ℤˣ},
    E G G' m m' e e' S S' → E G' G'' m' m'' e' e'' S' S'' →
      (∀ i, e' (G'.comp (m' i)) = i) → IsSignFunction k S' → E G G'' m m'' e e'' S S''
  /-- Independence of the signs. -/
  of_isSignFunction : ∀ {n : ℕ} (G : Diagram n) (m : Fin l → Fin n) (e : G.Component ≃ Fin l),
    (∀ i, e (G.comp (m i)) = i) → ∀ {S₁ S₂ : EmptyRectB n → ℤˣ},
      IsSignFunction k S₁ → IsSignFunction k S₂ → E G G m m e e S₁ S₂
  /-- Independence of the marking. -/
  of_comp_eq : ∀ {n : ℕ} (G : Diagram n) {m m₂ : Fin l → Fin n} (e : G.Component ≃ Fin l),
    (∀ i, e (G.comp (m i)) = i) → (∀ i, e (G.comp (m₂ i)) = i) → ∀ {S : EmptyRectB n → ℤˣ},
      IsSignFunction k S → E G G m m₂ e e S S
  /-- Transport along the transposition: the relation holds between two validly marked diagrams
  when it holds between their transposes, the column `c` being matched with the column
  `G.O c`. -/
  of_transpose : ∀ {n n' : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (eT : G.transpose.Component ≃ Fin l) (eT' : G'.transpose.Component ≃ Fin l),
    (∀ c, eT (G.transpose.comp (G.O c)) = e (G.comp c)) →
    (∀ c, eT' (G'.transpose.comp (G'.O c)) = e' (G'.comp c)) →
    (∀ i, e (G.comp (m i)) = i) → (∀ i, e' (G'.comp (m' i)) = i) →
    ∀ {S T : EmptyRectB n → ℤˣ} {S' T' : EmptyRectB n' → ℤˣ}, IsSignFunction k S →
      IsSignFunction k S' → IsSignFunction k T → IsSignFunction k T' →
        E G.transpose G'.transpose (G.O ∘ m) (G'.O ∘ m') eT eT' T T' → E G G' m m' e e' S S'
  /-- Cyclic permutations. -/
  of_finCycle : ∀ {n : ℕ} {G G' : Diagram n} (a b : Fin n),
    G'.O = finCycle a * G.O * finCycle b → G'.X = finCycle a * G.X * finCycle b →
      ∀ (m : Fin l → Fin n) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l),
        (∀ c, e' (G'.comp c) = e (G.comp (finCycle b c))) → (∀ i, e (G.comp (m i)) = i) →
          ∀ {S S' : EmptyRectB n → ℤˣ}, IsSignFunction k S → IsSignFunction k S' →
            E G G' m ((finCycle b).symm ∘ m) e e' S S'
  /-- Commutations of two adjacent columns. -/
  of_swap : ∀ {n : ℕ} {G G' : Diagram n} {i j : Fin n}, (i : ℕ) + 1 = j →
    OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) →
      G'.O = G.O * Equiv.swap i j → G'.X = G.X * Equiv.swap i j →
        ∀ {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l),
          (∀ c, e' (G'.comp (Equiv.swap i j c)) = e (G.comp c)) → (∀ i, e (G.comp (m i)) = i) →
            ∀ {S S' : EmptyRectB n → ℤˣ}, IsSignFunction k S → IsSignFunction k S' →
              E G G' m (Equiv.swap i j ∘ m) e e' S S'
  /-- Stabilizations next to an `X`. -/
  of_stabilizationX : ∀ {n : ℕ} {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n}
    {p rO rX : Fin (n + 1)},
    ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) →
      (∃ c : Fin n, G.X c = j ∧
        ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)) →
        (∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i)) →
          (∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i)) →
            G'.O p = rX → G'.X p = rO →
              ∀ {m : Fin l → Fin n} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l),
                (∀ c, e' (G'.comp (p.succAbove c)) = e (G.comp c)) →
                  (∀ i, e (G.comp (m i)) = i) →
                    ∀ {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ},
                      IsSignFunction k S → IsSignFunction k S' →
                        E G G' m (p.succAbove ∘ m) e e' S S'

end Diagram

end Grid
