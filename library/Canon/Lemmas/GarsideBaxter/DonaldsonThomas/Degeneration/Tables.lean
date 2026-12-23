import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.Quadrilateral

/-!
# Tables of exponents with given gaps

The sums of positive integers over rectangles at the origin are a table whose gaps are these
integers, so it satisfies the strict Monge inequality up to its sign.  With a strictly increasing
first column added it also has given steps.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.rectangleSum`: the sums over rectangles.
* `GarsideBaxter.DonaldsonThomas.extendWeight`: weights on triples, one elsewhere.
-/

open FockGoncharov

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ}

/-- The sum of `W` over the rectangle with the corner `(r, l)` at the origin. -/
def rectangleSum (W : ℕ → ℕ → ℕ) (r l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, ∑ b ∈ Finset.range l, (W i b : ℤ)

/-- The gap of a table of rectangle sums. -/
theorem rectangleSum_square (W : ℕ → ℕ → ℕ) (r l : ℕ) :
    rectangleSum W (r + 1) (l + 1) + rectangleSum W r l - rectangleSum W (r + 1) l -
      rectangleSum W r (l + 1) = W r l := by
  simp only [rectangleSum, Finset.sum_range_succ, Finset.sum_add_distrib]
  ring

/-- Rectangle sums of positive integers are strictly supermodular. -/
theorem rectangleSum_lt {W : ℕ → ℕ → ℕ} (hW : ∀ i b, 0 < W i b) {r r' l l' : ℕ} (hr : r < r')
    (hl : l < l') :
    rectangleSum W r l' + rectangleSum W r' l < rectangleSum W r l + rectangleSum W r' l' := by
  have h : ∀ s, rectangleSum W s l' - rectangleSum W s l =
      ∑ i ∈ Finset.range s, ∑ b ∈ Finset.Ico l l', (W i b : ℤ) := fun s => by
    rw [rectangleSum, rectangleSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_Ico_eq_sub _ hl.le).symm
  have hlt : ∑ i ∈ Finset.range r, ∑ b ∈ Finset.Ico l l', (W i b : ℤ) <
      ∑ i ∈ Finset.range r', ∑ b ∈ Finset.Ico l l', (W i b : ℤ) := by
    refine Finset.sum_lt_sum_of_subset (Finset.range_subset_range.2 hr.le) (Finset.mem_range.2 hr)
      (by simp) ?_ fun i _ _ => Finset.sum_nonneg fun b _ => by positivity
    exact Finset.sum_pos (fun b _ => by exact_mod_cast hW r b) ⟨l, Finset.mem_Ico.2 ⟨le_rfl, hl⟩⟩
  rw [← h, ← h] at hlt
  linarith

/-- Rectangle sums grow with the height. -/
theorem rectangleSum_mono (W : ℕ → ℕ → ℕ) {r r' : ℕ} (hr : r ≤ r') (l : ℕ) :
    rectangleSum W r l ≤ rectangleSum W r' l :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hr) fun i _ _ =>
    Finset.sum_nonneg fun b _ => by positivity

/-- A table with the sums subtracted is Monge with the gaps `W`. -/
theorem isMonge_neg_rectangleSum {W : ℕ → ℕ → ℕ} (hW : ∀ i b, 0 < W i b) (n : ℕ) :
    IsMonge m n fun r l => -rectangleSum W r l := fun r r' l l' hr _ hl _ => by
  linarith [rectangleSum_lt hW hr hl]

/-- Weights given on the triples of positive integers with sum `m`, one elsewhere. -/
def extendWeight (w : TripleIndex m → ℕ) (a : Fin 3 → ℕ) : ℕ :=
  if h : a ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 then w ⟨a, h⟩ else 1

/-- The extension is positive. -/
theorem extendWeight_pos {w : TripleIndex m → ℕ} (hw : ∀ a, 0 < w a) (a : Fin 3 → ℕ) :
    0 < extendWeight w a := by
  unfold extendWeight
  split
  · exact hw _
  · exact one_pos

/-- The extension has the given values. -/
theorem extendWeight_coe (w : TripleIndex m → ℕ) (a : TripleIndex m) :
    extendWeight w a.1 = w a :=
  dif_pos a.2

/-- A triple of positive integers with sum `m` as successors. -/
theorem exists_eq_succ (a : TripleIndex m) :
    ∃ x y z : ℕ, x + y + z + 3 = m ∧ a.1 = ![x + 1, y + 1, z + 1] := by
  obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  refine ⟨a.1 0 - 1, a.1 1 - 1, a.1 2 - 1, by omega, funext fun i => ?_⟩
  fin_cases i <;> simp <;> omega

end GarsideBaxter.DonaldsonThomas
