import Canon.Grid.Moves
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.LabelledMoves
import Mathlib.Logic.Relation
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Grid diagrams with the same link and the same order of interleaved rows

Two grid diagrams of the same grid number with the same permutation `Grid.Diagram.next` differ by
a permutation of their rows.  If this permutation keeps the order of every pair of rows that
cannot be exchanged by a commutation, then it is a product of commutations of adjacent rows.
Such commutations do not move the columns, so they are labelled moves for any labels of the
columns.
-/

namespace Grid

namespace Diagram

open Equiv

variable {n : ℕ}

/-- The grid diagram `G` with its rows `r` and `s` exchanged. -/
def swapRows (G : Diagram n) (r s : Fin n) : Diagram n where
  O := swap r s * G.O
  X := swap r s * G.X
  O_ne_X i h := G.O_ne_X i ((swap r s).injective h)

/-- Exchanging two rows does not change the permutation `next` of the columns. -/
theorem next_swapRows (G : Diagram n) (r s : Fin n) : (G.swapRows r s).next = G.next := by
  simp only [next, swapRows, mul_inv_rev, swap_inv, mul_assoc]
  rw [← mul_assoc (swap r s), swap_mul_self, one_mul]

/-- The column of the `X` in the row of the `O` of column `G.O.symm r` is the column of the `X`
of the row `r`. -/
theorem next_O_symm (G : Diagram n) (r : Fin n) : G.next (G.O.symm r) = G.X.symm r := by
  simp [next]

/-- Two adjacent rows whose decorations are not interleaved are exchanged by a commutation,
which keeps the labels of the columns. -/
theorem isLabelledCommutation_swapRows {l : ℕ} (G : Diagram n) (lab : Fin n → Fin l)
    {r s : Fin n} (hrs : (s : ℕ) = r + 1)
    (h : OnOneArc (G.O.symm r) (G.next (G.O.symm r)) (G.O.symm s) (G.next (G.O.symm s))) :
    G.IsLabelledCommutation lab (G.swapRows r s) lab := by
  rw [next_O_symm, next_O_symm] at h
  exact Or.inr ⟨r, s, Fin.lt_def.2 (by omega), by omega, h, rfl, rfl, rfl⟩

/-- A grid diagram is determined by the rows of its `O`s and its permutation `next`. -/
theorem eq_of_O_eq_of_next_eq {G G' : Diagram n} (hO : G.O = G'.O) (hnext : G.next = G'.next) :
    G = G' := by
  have hX : G.X = G'.X := by
    have h : G.X⁻¹ * G.O = G'.X⁻¹ * G.O := by simpa only [next, hO] using hnext
    exact inv_injective (mul_right_cancel h)
  cases G
  cases G'
  simp_all

/-- The sum over the columns of the product of the heights of the `O` of the column in the two
diagrams; it grows when two adjacent rows of the first diagram that stand in the wrong order are
exchanged. -/
def rowWeight (G G' : Diagram n) : ℤ := ∑ c, ((G.O c : ℕ) : ℤ) * ((G'.O c : ℕ) : ℤ)

/-- The weight of two diagrams of grid number `n` is at most `n ^ 3`. -/
theorem rowWeight_le (G G' : Diagram n) : rowWeight G G' ≤ (n : ℤ) ^ 3 := by
  have h : ∀ c ∈ (Finset.univ : Finset (Fin n)),
      ((G.O c : ℕ) : ℤ) * ((G'.O c : ℕ) : ℤ) ≤ (n : ℤ) * n := fun c _ =>
    mul_le_mul (by exact_mod_cast (G.O c).isLt.le) (by exact_mod_cast (G'.O c).isLt.le)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  calc rowWeight G G' ≤ (Finset.univ : Finset (Fin n)).card • ((n : ℤ) * n) :=
        Finset.sum_le_card_nsmul _ _ _ h
    _ = (n : ℤ) ^ 3 := by simp; ring

/-- Exchanging the adjacent rows `r` and `s = r + 1` of the first diagram changes the weight by
the difference of the heights, in the second diagram, of the two `O`s in these rows. -/
theorem rowWeight_swapRows (G G' : Diagram n) {r s : Fin n} (hrs : (s : ℕ) = r + 1) :
    rowWeight (G.swapRows r s) G' = rowWeight G G' +
      (((G'.O (G.O.symm r) : ℕ) : ℤ) - ((G'.O (G.O.symm s) : ℕ) : ℤ)) := by
  have hne : r ≠ s := fun h => by rw [h] at hrs; omega
  unfold rowWeight
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, ← Equiv.sum_comp G.O.symm]
  rw [Fintype.sum_eq_add r s hne]
  · simp only [swapRows, Perm.coe_mul, Function.comp_apply, apply_symm_apply, swap_apply_left,
      swap_apply_right]
    rw [hrs]
    push_cast
    ring
  · rintro x ⟨hxr, hxs⟩
    simp only [swapRows, Perm.coe_mul, Function.comp_apply, apply_symm_apply,
      swap_apply_of_ne_of_ne hxr hxs, sub_self]

/-- Two grid diagrams with the same permutation `next` of the columns whose rows stand in the
same order, as far as pairs of rows are concerned that a commutation cannot exchange (their
decorations are interleaved or share a column), are joined by a sequence of commutations of
rows, which keep any labels of the columns. -/
theorem lMoveEquiv_of_next_eq {l : ℕ} {G G' : Diagram n} (lab : Fin n → Fin l)
    (hnext : G.next = G'.next)
    (hord : ∀ c c' : Fin n, ¬ OnOneArc c (G.next c) c' (G.next c') →
      (G.O c < G.O c' ↔ G'.O c < G'.O c')) :
    G.LMoveEquiv lab G' lab := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℤ) ^ 3 - rowWeight G G' = d :=
    ⟨_, (Int.toNat_of_nonneg (sub_nonneg.2 (rowWeight_le G G'))).symm⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases hmono : StrictMono fun r : Fin n => G'.O (G.O.symm r)
    · -- the rows stand in the same order: the diagrams are equal
      have hid : (fun r : Fin n => G'.O (G.O.symm r)) = id :=
        le_antisymm hmono.le_id hmono.id_le
      have hO : G.O = G'.O := by
        ext c
        have := congrFun hid (G.O c)
        simp only [symm_apply_apply, id_eq] at this
        rw [this]
      rw [eq_of_O_eq_of_next_eq hO hnext]
      exact LMoveEquiv.refl _ _
    · -- two adjacent rows stand in the wrong order
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · exact absurd (fun a => a.elim0) hmono
        · exact ⟨m, rfl⟩
      rw [Fin.strictMono_iff_lt_succ] at hmono
      simp only [not_forall, not_lt] at hmono
      obtain ⟨i, hi⟩ := hmono
      set r : Fin (m + 1) := i.castSucc with hr
      set s : Fin (m + 1) := i.succ with hs
      have hrs : (s : ℕ) = r + 1 := by simp [hr, hs]
      have hrs' : r < s := Fin.lt_def.2 (by omega)
      have hlt : G'.O (G.O.symm s) < G'.O (G.O.symm r) :=
        lt_of_le_of_ne hi fun h => hrs'.ne' (G.O.symm.injective (G'.O.injective h))
      -- the two rows are exchanged by a commutation
      have harc : OnOneArc (G.O.symm r) (G.next (G.O.symm r)) (G.O.symm s)
          (G.next (G.O.symm s)) := by
        by_contra h
        have := (hord _ _ h).1 (by simpa using hrs')
        exact lt_asymm this hlt
      have hcomm := G.isLabelledCommutation_swapRows lab hrs harc
      refine (LMoveEquiv.of_commutation hcomm).trans ?_
      have hw := rowWeight_swapRows G G' hrs
      have hlt' : ((G'.O (G.O.symm s) : ℕ) : ℤ) < ((G'.O (G.O.symm r) : ℕ) : ℤ) := by
        exact_mod_cast hlt
      obtain ⟨d', hd'⟩ :
          ∃ d' : ℕ, (↑(m + 1) : ℤ) ^ 3 - rowWeight (G.swapRows r s) G' = d' :=
        ⟨_, (Int.toNat_of_nonneg (sub_nonneg.2 (rowWeight_le _ G'))).symm⟩
      refine ih d' (by omega) ((G.next_swapRows r s).trans hnext) ?_ hd'
      -- the order of the rows that cannot be exchanged is still the same
      intro c c' hcc'
      rw [next_swapRows] at hcc'
      rw [← hord c c' hcc']
      have hcases : ¬ (G.O c = r ∧ G.O c' = s) ∧ ¬ (G.O c = s ∧ G.O c' = r) := by
        constructor
        · rintro ⟨h1, h2⟩
          apply hcc'
          rw [← h1, ← h2] at harc
          simpa using harc
        · rintro ⟨h1, h2⟩
          apply hcc'
          rw [← h1, ← h2] at harc
          simp only [symm_apply_apply] at harc
          have hne := G.next_ne c
          simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at harc hne ⊢
          omega
      simp only [swapRows, Perm.coe_mul, Function.comp_apply]
      have key : ∀ a b : Fin (m + 1), ¬ (a = r ∧ b = s) → ¬ (a = s ∧ b = r) →
          (swap r s a < swap r s b ↔ a < b) := by
        intro a b h1 h2
        simp only [swap_apply_def]
        split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
      exact key _ _ hcases.1 hcases.2

end Diagram

end Grid
