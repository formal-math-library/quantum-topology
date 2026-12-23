/-
The data of a column along a chain of labels.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Column
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Goods
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Triple

/-!
# Chains of labels

A chain of labels `x 0, …, x N` begins at the label of the unit object; each vertex between its ends
has one neighbour outside of the chain, and two steps along the chain are the only way between their
ends. The weights and eigenvalues of the steps out of the chain are the data of a first column.

* `TubaWenzl.IsChain`: the hypotheses.
* `TubaWenzl.IsChain.path`: the chain as a path.
* `TubaWenzl.IsChain.good_path`: the chain is good if the Jucys–Murphy elements separate the steps
  along it from those to the side.
* `TubaWenzl.IsChain.exists_column`: the data of a column.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl

/-- A chain of labels `x j`, `j ≤ N`, in which each vertex `x (j + 1)` between the ends has one more
neighbour `s j`, and two steps along the chain are the only way between their ends. -/
structure IsChain {ι : Type z} (nb : ι → Finset ι) (x s : ℕ → ι) (N : ℕ) : Prop where
  mem : ∀ j < N, x (j + 1) ∈ nb (x j)
  ne : ∀ j, j + 1 < N → x (j + 2) ≠ x j
  unique : ∀ j, j + 1 < N → ∀ y ∈ nb (x j), x (j + 2) ∈ nb y → y = x (j + 1)
  side_mem : ∀ j, j + 1 < N → s j ∈ nb (x (j + 1))
  side_ne : ∀ j, j + 1 < N → s j ≠ x j ∧ s j ≠ x (j + 2)
  nb_eq : ∀ j, j + 1 < N → ∀ y ∈ nb (x (j + 1)), y = x j ∨ y = x (j + 2) ∨ y = s j

namespace IsChain

variable {ι : Type z} {nb : ι → Finset ι} {x s : ℕ → ι} {N : ℕ}

/-- The vertex after `x j` as a neighbour. -/
abbrev next (h : IsChain nb x s N) {j : ℕ} (hj : j < N) : nb (x j) := ⟨x (j + 1), h.mem j hj⟩

/-- The vertex at the side of `x (j + 1)` as a neighbour. -/
abbrev side (h : IsChain nb x s N) {j : ℕ} (hj : j + 1 < N) : nb (x (j + 1)) :=
  ⟨s j, h.side_mem j hj⟩

/-- The chain as a path. -/
def path (h : IsChain nb x s N) : ∀ j, j ≤ N → GraphPath nb (x 0) j (x j)
  | 0, _ => .nil
  | j + 1, hj => (h.path j (Nat.le_of_succ_le hj)).cons (h.next hj)

/-- The chain is straight. -/
theorem isStraight_path (h : IsChain nb x s N) : ∀ j hj, (h.path j hj).IsStraight (x 2)
  | 0, _ => trivial
  | 1, _ => trivial
  | j + 2, hj => ⟨h.isStraight_path (j + 1) (Nat.le_of_succ_le hj), fun h0 => by subst h0; rfl,
      h.ne j hj, fun y hy => Subtype.ext (h.unique j hj y y.2 hy)⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {L : ι → C} {X : C}
  {P : Param k} {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}
  {c : T.OnGraph p γ nb L (x 0)}

/-- **The Jucys–Murphy elements commute with the chain** if they separate the steps along it from
those to the side. -/
theorem good_path (h : IsChain nb x s N)
    (hne : ∀ j (hj : j + 1 < N), (∀ i hi, i ≤ j + 1 → c.Good (h.path i hi)) →
      c.val (h.path (j + 1) hj.le) (h.next hj) ≠ c.val (h.path (j + 1) hj.le) (h.side hj)) :
    ∀ j hj, c.Good (h.path j hj) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | _ | j
    · exact c.good_nil
    · exact Tower.OnGraph.good_one _
    · refine Tower.OnGraph.good_cons (ih j (by omega) (by omega)) (ih (j + 1) (by omega) _)
        (h.ne j hj) (hne j hj fun i hi hij => ih i (by omega) hi) fun z hz hz' => ?_
      rcases h.nb_eq j hj z z.2 with e | e | e
      · exact absurd (Subtype.ext e) hz'
      · exact absurd (Subtype.ext e) hz
      · exact congrArg _ (Subtype.ext e)

omit [IsAlgClosed k] [IsTensor k C] in
/-- All beginnings of the chain are good. -/
theorem allGood_path (h : IsChain nb x s N) (hg : ∀ j hj, c.Good (h.path j hj)) :
    ∀ j hj, c.AllGood (h.path j hj)
  | 0, _ => trivial
  | j + 1, hj => ⟨h.allGood_path hg j _, hg (j + 1) hj⟩

variable [CharZero k]
  (hw : ∀ a : GraphPath nb (x 0) 2 (x 2), (T.g 0 : End (lpow X 2)) * c.idem a =
    (-(P.q : k)⁻¹) • c.idem a)
  (hs : ∀ a : GraphPath nb (x 0) 2 (s 0), (T.g 0 : End (lpow X 2)) * c.idem a =
    (P.q : k) • c.idem a)

include hs in
omit [CharZero k] in
/-- The eigenvalue of the first step to the side. -/
theorem val_side_zero (h : IsChain nb x s N) (hN : 1 < N) :
    c.val (h.path 1 hN.le) (h.side hN) = P.q := by
  have hj := T.jm_succ_mul_of_g_mul (n := 0) (a := 0) (hs ((h.path 1 hN.le).cons (h.side hN)))
    (c.e_mul_idem _ _ _ (h.side_ne 0 hN).1) (by simp [Tower.jm])
  refine (Tower.OnGraph.val_eq_of_jm_mul (Tower.OnGraph.good_one _) hj).trans ?_
  ring

include hw hs in
/-- **The data of a column** along a chain with at least two steps, the Jucys–Murphy elements
commuting with its idempotents. The residues `b` and `e` and the eigenvalue `v` at its end are
free. -/
theorem exists_column {m : ℕ} (h : IsChain nb x s (m + 1)) (hm : 1 ≤ m)
    (hg : ∀ j hj, c.Good (h.path j hj)) {b e v : k}
    (g : P.IsTriple (m + 1) (c.weight (h.path m m.le_succ) (h.next m.lt_succ_self))⁻¹ b e v)
    (hv : e ≠ 0 → v ≠ P.up m) :
    ∃ D : Column P (m + 1), D.out (m + 1) = b ∧ D.side (m + 1) = e ∧ D.val (m + 1) = v ∧
      ∀ j (hj : j < m), D.val (j + 1) = c.val (h.path (j + 1) (by omega)) (h.side (by omega)) := by
  classical
  let out : ℕ → k := fun j =>
    if hj : j < m + 1 then c.weight (h.path j hj.le) (h.next hj) else b
  let side : ℕ → k
    | 0 => 0
    | j + 1 => if hj : j + 1 < m + 1 then c.weight (h.path (j + 1) hj.le) (h.side hj) else e
  let val : ℕ → k
    | 0 => 0
    | j + 1 => if hj : j + 1 < m + 1 then c.val (h.path (j + 1) hj.le) (h.side hj) else v
  have hup (j : ℕ) (hj : j < m + 1) : c.val (h.path j hj.le) (h.next hj) = P.up j :=
    Tower.OnGraph.val_eq_up hw (hg j _) (h.isStraight_path (j + 1) hj)
  refine ⟨{ out := out, side := side, val := val, two_le := by omega, out_zero := ?_, val_one := ?_,
            out_ne := ?_, side_ne := ?_, step := ?_, gen := ?_ }, ?_, ?_, ?_, ?_⟩
  · exact (dif_pos (Nat.succ_pos m)).trans (Tower.OnGraph.weight_nil _)
  · exact (dif_pos (show 0 + 1 < m + 1 by omega)).trans (h.val_side_zero hs (by omega))
  · intro j hj
    simp only [out, dif_pos hj]
    exact (Tower.OnGraph.weight_back (hg j _) _).1
  · intro j h1 hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [side, dif_pos hj]
    exact (Tower.OnGraph.weight_back (hg (j + 1) _) _).1
  · intro j hj he
    simp only [side, val] at he ⊢
    split_ifs at he ⊢ with h'
    · rw [← hup j (by omega)]
      exact Tower.OnGraph.val_ne_val (hg j _) (h.next _) (hg (j + 1) _) _ (h.side_ne j h').1
    · obtain rfl : j = m := by omega
      exact hv he
  · intro j h1 hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [out, side, val, Nat.add_sub_cancel, dif_pos (show j < m + 1 by omega)]
    split_ifs with h'
    · have := Tower.OnGraph.isTriple hw (h.isStraight_path (j + 1) hj) (h.allGood_path hg _ hj)
        (out := {h.next h'}) (rest := {h.side h'}) (v := c.val (h.path (j + 1) hj) (h.side h'))
        (fun z hz => Finset.mem_singleton.1 hz ▸ h.isStraight_path (j + 2) h')
        (Finset.disjoint_singleton.2 fun e => (h.side_ne j h').2 (congrArg Subtype.val e).symm)
        (fun hz => (h.side_ne j h').1 (congrArg Subtype.val (Finset.mem_singleton.1 hz)).symm)
        (fun z => by
          simp only [Finset.mem_singleton, Subtype.ext_iff]
          exact h.nb_eq j h' z z.2)
        (fun z hz => by rw [Finset.mem_singleton.1 hz]; rfl)
      rwa [Finset.sum_singleton, Finset.sum_singleton] at this
    · obtain rfl : j = m := by omega
      exact g
  · exact dif_neg (lt_irrefl _)
  · exact dif_neg (lt_irrefl _)
  · exact dif_neg (lt_irrefl _)
  · exact fun j hj => dif_pos _

end IsChain

end TubaWenzl
