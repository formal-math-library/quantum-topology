/-
Coordinates and subdivision weights on a chamber of a truncated tetrahedron.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates and weights on a chamber

A chamber of a truncated tetrahedron consists of the barycentric coordinates `y` that decrease and
have `y 0 ≤ 2 / 3`.  It is a prism: the normalised differences of the last three coordinates are a
point `q` of a triangle, and the position of `y 0` between its least value and `2 / 3` is a height
`s`.  The prism is cut into simplices by subdividing the triangle barycentrically and each prism
over a small triangle in three: a vertex is a label `(J, top)`, `J` a nonempty set of corners of
the triangle, and the simplices are the chains of labels.

* `toCoords`, `ofCoords`: the two changes of coordinates.
* `weight`: the barycentric coordinates in the subdivision.
* `weight_spec`, `weight_eq`: they invert the linear maps of the simplices.
-/

noncomputable section

open Finset Set

namespace TuraevViro.GluedTetrahedra.CuspedTriangulation

/-- The coordinates on a chamber: a point of a triangle and a height. -/
abbrev Coords : Type := (Fin 3 → ℝ) × ℝ

/-- The prism of coordinates. -/
def prism : Set Coords := {c | c.1 ∈ stdSimplex ℝ (Fin 3) ∧ c.2 ∈ Icc (0 : ℝ) 1}

/-- The decreasing barycentric coordinates that avoid the corner cut off at the first vertex. -/
def chamber : Set (Fin 4 → ℝ) := {y | y ∈ stdSimplex ℝ (Fin 4) ∧ Antitone y ∧ y 0 ≤ 2 / 3}

/-- The coordinates in the triangle of the last three barycentric coordinates. -/
def meanPoint (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 + q 1 / 2 + q 2 / 3, q 1 / 2 + q 2 / 3, q 2 / 3]

/-- The least first barycentric coordinate over a point of the triangle. -/
def leastHead (a : ℝ) : ℝ := a / (1 + a)

/-- The barycentric coordinates with given coordinates in the prism. -/
def ofCoords (c : Coords) : Fin 4 → ℝ :=
  Fin.cons (leastHead (meanPoint c.1 0) + c.2 * (2 / 3 - leastHead (meanPoint c.1 0))) fun k =>
    (1 - (leastHead (meanPoint c.1 0) + c.2 * (2 / 3 - leastHead (meanPoint c.1 0)))) *
      meanPoint c.1 k

/-- The coordinates in the prism of barycentric coordinates. -/
def toCoords (y : Fin 4 → ℝ) : Coords :=
  (![(y 1 - y 2) / (1 - y 0), 2 * (y 2 - y 3) / (1 - y 0), 3 * y 3 / (1 - y 0)],
    (y 0 - leastHead (y 1 / (1 - y 0))) / (2 / 3 - leastHead (y 1 / (1 - y 0))))

theorem leastHead_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : leastHead a ≤ 1 / 2 := by
  rw [leastHead, div_le_iff₀ (by linarith)]
  linarith

theorem leastHead_nonneg {a : ℝ} (h0 : 0 ≤ a) : 0 ≤ leastHead a :=
  div_nonneg h0 (by linarith)

theorem meanPoint_bounds {q : Fin 3 → ℝ} (hq : q ∈ stdSimplex ℝ (Fin 3)) :
    meanPoint q 2 ≥ 0 ∧ meanPoint q 2 ≤ meanPoint q 1 ∧ meanPoint q 1 ≤ meanPoint q 0 ∧
      meanPoint q 0 + meanPoint q 1 + meanPoint q 2 = 1 ∧ meanPoint q 0 ≤ 1 := by
  have h := hq.2
  rw [Fin.sum_univ_three] at h
  have h0 := hq.1 0
  have h1 := hq.1 1
  have h2 := hq.1 2
  simp only [meanPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem meanPoint_zero_mem {q : Fin 3 → ℝ} (hq : q ∈ stdSimplex ℝ (Fin 3)) :
    0 ≤ meanPoint q 0 ∧ meanPoint q 0 ≤ 1 := by
  obtain ⟨h1, h2, h3, -, h4⟩ := meanPoint_bounds hq
  exact ⟨by linarith, h4⟩

theorem ofCoords_mem {c : Coords} (hc : c ∈ prism) : ofCoords c ∈ chamber := by
  obtain ⟨h2, h21, h10, hsum, h01⟩ := meanPoint_bounds hc.1
  obtain ⟨hs0, hs1⟩ := hc.2
  set u := meanPoint c.1
  set y0 := leastHead (u 0) + c.2 * (2 / 3 - leastHead (u 0)) with hy0
  have hl0 := leastHead_nonneg (a := u 0) (by linarith)
  have hl1 := leastHead_le (a := u 0) (by linarith) h01
  have hle : y0 ≤ 2 / 3 := by nlinarith
  have hge : leastHead (u 0) ≤ y0 := by nlinarith
  have hfirst : (1 - y0) * u 0 ≤ y0 := by
    have : leastHead (u 0) * (1 + u 0) = u 0 := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have e : ofCoords c = Fin.cons y0 fun k => (1 - y0) * u k := rfl
  have v0 : ofCoords c 0 = y0 := rfl
  have v1 : ofCoords c 1 = (1 - y0) * u 0 := rfl
  have v2 : ofCoords c 2 = (1 - y0) * u 1 := rfl
  have v3 : ofCoords c 3 = (1 - y0) * u 2 := rfl
  refine ⟨⟨fun a => ?_, ?_⟩, ?_, by rw [v0]; exact hle⟩
  · fin_cases a <;> simp [v0, v1, v2, v3] <;> nlinarith
  · rw [Fin.sum_univ_four, v0, v1, v2, v3]
    linear_combination (1 - y0) * hsum
  · refine Fin.antitone_iff_succ_le.2 fun i => ?_
    fin_cases i <;> simp [v0, v1, v2, v3] <;> nlinarith

theorem chamber_first_lt_one {y : Fin 4 → ℝ} (hy : y ∈ chamber) : 0 < 1 - y 0 := by
  linarith [hy.2.2]

theorem toCoords_mean {y : Fin 4 → ℝ} (hy : y ∈ chamber) :
    meanPoint (toCoords y).1 0 = y 1 / (1 - y 0) ∧
      meanPoint (toCoords y).1 1 = y 2 / (1 - y 0) ∧
      meanPoint (toCoords y).1 2 = y 3 / (1 - y 0) := by
  have := (chamber_first_lt_one hy).ne'
  refine ⟨?_, ?_, ?_⟩ <;> simp [meanPoint, toCoords] <;> field_simp <;> ring

theorem toCoords_mem {y : Fin 4 → ℝ} (hy : y ∈ chamber) : toCoords y ∈ prism := by
  have hpos := chamber_first_lt_one hy
  have hs := hy.1.2
  rw [Fin.sum_univ_four] at hs
  have h01 : y 1 ≤ y 0 := hy.2.1 (Fin.zero_le _)
  have h12 : y 2 ≤ y 1 := hy.2.1 (by decide)
  have h23 : y 3 ≤ y 2 := hy.2.1 (by decide)
  have h3 := hy.1.1 3
  refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
  · fin_cases k <;> simp [toCoords] <;> refine div_nonneg ?_ hpos.le <;> linarith
  · simp only [toCoords, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp
    linarith
  · have ha0 : 0 ≤ y 1 / (1 - y 0) := div_nonneg (by linarith) hpos.le
    have ha1 : y 1 / (1 - y 0) ≤ 1 := (div_le_one hpos).2 (by linarith)
    have hl1 := leastHead_le ha0 ha1
    have hge : leastHead (y 1 / (1 - y 0)) ≤ y 0 := by
      rw [leastHead, div_le_iff₀ (by linarith)]
      linarith [div_mul_cancel₀ (y 1) hpos.ne']
    have := hy.2.2
    simp only [toCoords, Set.mem_Icc]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem ofCoords_toCoords {y : Fin 4 → ℝ} (hy : y ∈ chamber) : ofCoords (toCoords y) = y := by
  obtain ⟨e0, e1, e2⟩ := toCoords_mean hy
  have hpos := chamber_first_lt_one hy
  obtain ⟨h0, h1⟩ := meanPoint_zero_mem (toCoords_mem hy).1
  rw [e0] at h0 h1
  have hd : (2 : ℝ) / 3 - leastHead (y 1 / (1 - y 0)) ≠ 0 := by
    linarith [leastHead_le h0 h1]
  have hhead : leastHead (y 1 / (1 - y 0)) +
      (toCoords y).2 * (2 / 3 - leastHead (y 1 / (1 - y 0))) = y 0 := by
    simp only [toCoords]
    rw [div_mul_cancel₀ _ hd]
    ring
  funext a
  fin_cases a
  · show leastHead (meanPoint (toCoords y).1 0) + _ = _
    rw [e0]; exact hhead
  all_goals
    show (1 - (leastHead (meanPoint (toCoords y).1 0) + _)) * _ = _
    rw [e0, hhead]
  · show (1 - y 0) * meanPoint (toCoords y).1 0 = y 1
    rw [e0]; field_simp
  · show (1 - y 0) * meanPoint (toCoords y).1 1 = _
    rw [e1]; field_simp; rfl
  · show (1 - y 0) * meanPoint (toCoords y).1 2 = _
    rw [e2]; field_simp; rfl

theorem ofCoords_zero_eq_iff {c : Coords} (hc : c ∈ prism) :
    ofCoords c 0 = 2 / 3 ↔ c.2 = 1 := by
  obtain ⟨h0, h1⟩ := meanPoint_zero_mem hc.1
  have := leastHead_le h0 h1
  show leastHead _ + c.2 * _ = _ ↔ _
  constructor <;> intro h <;> nlinarith

theorem ofCoords_one (q : Fin 3 → ℝ) :
    ofCoords (q, 1) = Fin.cons (2 / 3) fun k => meanPoint q k / 3 := by
  simp only [ofCoords, one_mul, add_sub_cancel]
  congr 1
  funext k
  ring

/-- The exchange at a dimension fixes the point with these coordinates. -/
def Fixes (a : Fin 4) (c : Coords) : Prop :=
  Fin.cases (motive := fun _ => Prop) (c.2 = 0) (fun k => c.1 k = 0) a

theorem toCoords_ofCoords {c : Coords} (hc : c ∈ prism) : toCoords (ofCoords c) = c := by
  obtain ⟨-, -, -, -, h01⟩ := meanPoint_bounds hc.1
  have hpos := chamber_first_lt_one (ofCoords_mem hc)
  obtain ⟨h0, -⟩ := meanPoint_zero_mem hc.1
  have hl := leastHead_le h0 h01
  set k0 := leastHead (meanPoint c.1 0) + c.2 * (2 / 3 - leastHead (meanPoint c.1 0)) with hk0
  have v0 : ofCoords c 0 = k0 := rfl
  have v1 : ofCoords c 1 = (1 - k0) * meanPoint c.1 0 := rfl
  have v2 : ofCoords c 2 = (1 - k0) * meanPoint c.1 1 := rfl
  have v3 : ofCoords c 3 = (1 - k0) * meanPoint c.1 2 := rfl
  rw [v0] at hpos
  have hs := hc.1.2
  rw [Fin.sum_univ_three] at hs
  refine Prod.ext ?_ ?_
  · funext k
    fin_cases k <;>
      simp [toCoords, v0, v1, v2, v3, meanPoint] <;> field_simp <;> ring
  · simp only [toCoords, v0, v1]
    rw [mul_div_cancel_left₀ _ hpos.ne', hk0, add_sub_cancel_left,
      mul_div_cancel_right₀ _ (by linarith)]

theorem fixes_toCoords {y : Fin 4 → ℝ} (hy : y ∈ chamber) (a : Fin 4)
    (h : if a = 3 then y a = 0 else y a = y (a + 1)) : Fixes a (toCoords y) := by
  have hpos := chamber_first_lt_one hy
  fin_cases a
  · have h' : y 0 = y 1 := by simpa using h
    show (toCoords y).2 = 0
    simp only [toCoords, ← h', leastHead]
    field_simp
    simp
  · have h' : y 1 = y 2 := by simpa using h
    show (toCoords y).1 0 = 0
    simp [toCoords, h']
  · have h' : y 2 = y 3 := by simpa using h
    show (toCoords y).1 1 = 0
    simp [toCoords, h']
  · have h' : y 3 = 0 := by simpa using h
    show (toCoords y).1 2 = 0
    simp [toCoords, h']

/-- Two consecutive coordinates agree where a coordinate of the prism vanishes. -/
theorem ofCoords_eq_succ {c : Coords} (hc : c ∈ prism) (a : Fin 4) (h : Fixes a c) :
    if a = 3 then ofCoords c a = 0 else ofCoords c a = ofCoords c (a + 1) := by
  obtain ⟨h0, -⟩ := meanPoint_zero_mem hc.1
  set k0 := leastHead (meanPoint c.1 0) + c.2 * (2 / 3 - leastHead (meanPoint c.1 0)) with hk0
  have v0 : ofCoords c 0 = k0 := rfl
  have v1 : ofCoords c 1 = (1 - k0) * meanPoint c.1 0 := rfl
  have v2 : ofCoords c 2 = (1 - k0) * meanPoint c.1 1 := rfl
  have v3 : ofCoords c 3 = (1 - k0) * meanPoint c.1 2 := rfl
  fin_cases a
  · have h' : c.2 = 0 := h
    simp [v0, v1, hk0, h', leastHead]
    field_simp
    ring
  · have h' : c.1 0 = 0 := h
    simp [v1, v2, meanPoint, h']
  · have h' : c.1 1 = 0 := h
    simp [v2, v3, meanPoint, h']
  · have h' : c.1 2 = 0 := h
    simp [v3, meanPoint, h']

/-! ## Labels -/

/-- A label: a nonempty set of corners of the triangle, by its binary code less one, and whether
it is at the top. -/
abbrev Label : Type := Fin 7 × Bool

/-- The corners of the set with a given code. -/
def mem (i : Fin 7) (k : Fin 3) : Bool := ((i : ℕ) + 1).testBit k

/-- The number of corners. -/
def size (i : Fin 7) : ℕ := #{k | mem i k}

/-- The code of the first corners in an order. -/
def prefixSet (σ : Equiv.Perm (Fin 3)) (j : Fin 3) : Fin 7 :=
  ⟨((∑ l ∈ Finset.Iic j, 2 ^ (σ l : ℕ)) - 1) % 7, Nat.mod_lt _ (by norm_num)⟩

/-- One label is below another: its corners are among those of the other, and it is not higher. -/
def Below (l l' : Label) : Prop := (∀ k, mem l.1 k → mem l'.1 k) ∧ (l.2 → l'.2)

instance : DecidableRel Below := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Labels that lie in one simplex. -/
def Comparable (l l' : Label) : Prop := Below l l' ∨ Below l' l

instance : DecidableRel Comparable := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The rank of a label. -/
def rank (l : Label) : ℕ := size l.1 + l.2.toNat

theorem Below.rank_lt {l l' : Label} (h : Below l l') (hne : l ≠ l') : rank l < rank l' :=
  (by decide +kernel : ∀ l l' : Label, Below l l' → l ≠ l' → rank l < rank l') l l' h hne

/-- The exchange at a dimension fixes every vertex with this label. -/
def Avoids (a : Fin 4) (l : Label) : Prop :=
  Fin.cases (motive := fun _ => Prop) (l.2 = false) (fun k => mem l.1 k = false) a

theorem Avoids.mono {a : Fin 4} {l l' : Label} (h : Below l l') (ha : Avoids a l') :
    Avoids a l := by
  revert ha
  refine Fin.cases ?_ (fun k => ?_) a
  · intro (ha : l'.2 = false)
    show l.2 = false
    simpa [ha] using h.2
  · intro (ha : mem l'.1 k = false)
    show mem l.1 k = false
    simpa [ha] using h.1 k

/-- Comparable sets of corners are among the first corners of one order. -/
theorem exists_order (S : Finset (Fin 7))
    (h : ∀ i ∈ S, ∀ i' ∈ S, (∀ k, mem i k → mem i' k) ∨ ∀ k, mem i' k → mem i k) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i ∈ S, ∃ j, i = prefixSet σ j :=
  (by decide +kernel : ∀ S : Finset (Fin 7),
    (∀ i ∈ S, ∀ i' ∈ S, (∀ k, mem i k → mem i' k) ∨ ∀ k, mem i' k → mem i k) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ i ∈ S, ∃ j, i = prefixSet σ j) S h

/-! ## Weights -/

/-- The largest coordinate outside a set of corners, or zero. -/
def outside (q : Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  max (if mem i 0 then 0 else q 0) (max (if mem i 1 then 0 else q 1) (if mem i 2 then 0 else q 2))

/-- The least coordinate in a set of corners. -/
def inside (q : Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  min (if mem i 0 then q 0 else 1) (min (if mem i 1 then q 1 else 1) (if mem i 2 then q 2 else 1))

/-- The weight of a set of corners in the barycentric subdivision of the triangle. -/
def lam (q : Fin 3 → ℝ) (i : Fin 7) : ℝ := size i * max 0 (inside q i - outside q i)

/-- The weights of the sets of corners up to this one. -/
def cumul (q : Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  ∑ k, if mem i k then max 0 (q k - outside q i) else 0

/-- The weight of a set of corners at the bottom. -/
def bottomWeight (c : Coords) (i : Fin 7) : ℝ :=
  min (cumul c.1 i) (1 - c.2) - min (cumul c.1 i - lam c.1 i) (1 - c.2)

/-- The weights in the subdivided prism. -/
def weight (c : Coords) (l : Label) : ℝ :=
  if l.2 then lam c.1 l.1 - bottomWeight c l.1 else bottomWeight c l.1

/-- The point of the triangle of weights. -/
def qOf (w : Label → ℝ) (k : Fin 3) : ℝ := ∑ l, if mem l.1 k then w l / size l.1 else 0

/-- The height of weights. -/
def sOf (w : Label → ℝ) : ℝ := ∑ l, if l.2 then w l else 0

theorem continuous_weight (l : Label) : Continuous fun c : Coords => weight c l := by
  have ho : Continuous fun c : Coords => outside c.1 l.1 := by
    unfold outside; split_ifs <;> fun_prop
  have hi : Continuous fun c : Coords => inside c.1 l.1 := by
    unfold inside; split_ifs <;> fun_prop
  have hl : Continuous fun c : Coords => lam c.1 l.1 := by
    unfold lam; fun_prop
  have hc : Continuous fun c : Coords => cumul c.1 l.1 := by
    refine continuous_finsetSum _ fun k _ => ?_
    split_ifs <;> fun_prop
  unfold weight bottomWeight
  split_ifs <;> fun_prop

theorem exists_sorted (q : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), q (σ 1) ≤ q (σ 0) ∧ q (σ 2) ≤ q (σ 1) := by
  refine ⟨Tuple.sort fun k => -q k, ?_, ?_⟩ <;>
    exact neg_le_neg_iff.1 (Tuple.monotone_sort (fun k => -q k) (by decide))

/-- The six orders with their sets of first corners. -/
theorem perm_cases (σ : Equiv.Perm (Fin 3)) :
    [(0, 1, 2, 0, 2), (0, 2, 1, 0, 4), (1, 0, 2, 1, 2), (1, 2, 0, 1, 5), (2, 0, 1, 3, 4),
      (2, 1, 0, 3, 5)].contains (σ 0, σ 1, σ 2, prefixSet σ 0, prefixSet σ 1) ∧
      prefixSet σ 2 = 6 :=
  (by decide +kernel : ∀ σ : Equiv.Perm (Fin 3),
    [(0, 1, 2, 0, 2), (0, 2, 1, 0, 4), (1, 0, 2, 1, 2), (1, 2, 0, 1, 5), (2, 0, 1, 3, 4),
      (2, 1, 0, 3, 5)].contains (σ 0, σ 1, σ 2, prefixSet σ 0, prefixSet σ 1) ∧
      prefixSet σ 2 = 6) σ

theorem size_eq (i : Fin 7) : size i = ![1, 1, 2, 1, 2, 2, 3] i := by
  revert i
  decide

theorem lam_eq {q : Fin 3 → ℝ} (hq : q ∈ stdSimplex ℝ (Fin 3)) {σ : Equiv.Perm (Fin 3)}
    (h1 : q (σ 1) ≤ q (σ 0)) (h2 : q (σ 2) ≤ q (σ 1)) (i : Fin 7) :
    lam q i = (if i = prefixSet σ 0 then q (σ 0) - q (σ 1) else 0) +
      (if i = prefixSet σ 1 then 2 * (q (σ 1) - q (σ 2)) else 0) +
      (if i = prefixSet σ 2 then 3 * q (σ 2) else 0) := by
  have n0 := hq.1 0
  have n1 := hq.1 1
  have n2 := hq.1 2
  have b0 := (mem_Icc_of_mem_stdSimplex hq 0).2
  have b1 := (mem_Icc_of_mem_stdSimplex hq 1).2
  have b2 := (mem_Icc_of_mem_stdSimplex hq 2).2
  obtain ⟨h, e2⟩ := perm_cases σ
  simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    decide_eq_true_eq] at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨a, b, c, e0, e1⟩ := h <;>
    simp only [a, b, c] at h1 h2 ⊢ <;> rw [e0, e1, e2] <;> fin_cases i <;>
    simp +decide [lam, inside, outside, size_eq] <;> grind

theorem cumul_prefixSet {q : Fin 3 → ℝ} (hq : q ∈ stdSimplex ℝ (Fin 3))
    {σ : Equiv.Perm (Fin 3)} (h1 : q (σ 1) ≤ q (σ 0)) (h2 : q (σ 2) ≤ q (σ 1)) :
    cumul q (prefixSet σ 0) = q (σ 0) - q (σ 1) ∧
      cumul q (prefixSet σ 1) = q (σ 0) + q (σ 1) - 2 * q (σ 2) ∧
        cumul q (prefixSet σ 2) = 1 := by
  have n0 := hq.1 0
  have n1 := hq.1 1
  have n2 := hq.1 2
  have hs := hq.2
  rw [Fin.sum_univ_three] at hs
  obtain ⟨h, e2⟩ := perm_cases σ
  simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    decide_eq_true_eq] at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨a, b, c, e0, e1⟩ := h <;>
    simp only [a, b, c] at h1 h2 ⊢ <;> rw [e0, e1, e2] <;>
    simp +decide [cumul, outside, Fin.sum_univ_three] <;> grind

/-- The weights on the simplices over one small triangle: `b` at the bottom, `t` at the top. -/
def stair (σ : Equiv.Perm (Fin 3)) (b t : Fin 3 → ℝ) (l : Label) : ℝ :=
  ∑ j, if l.1 = prefixSet σ j then (if l.2 then t j else b j) else 0

theorem prefixSet_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (prefixSet σ) :=
  fun i j => (by decide +kernel : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3),
    prefixSet σ i = prefixSet σ j → i = j) σ i j

theorem stair_prefixSet (σ : Equiv.Perm (Fin 3)) (b t : Fin 3 → ℝ) (j : Fin 3) (top : Bool) :
    stair σ b t (prefixSet σ j, top) = if top then t j else b j := by
  rw [stair, Finset.sum_eq_single j]
  · simp
  · exact fun k _ hk => if_neg fun h => hk (prefixSet_injective σ h).symm
  · simp

theorem stair_eq_zero (σ : Equiv.Perm (Fin 3)) (b t : Fin 3 → ℝ) (l : Label)
    (h : ∀ j, l.1 ≠ prefixSet σ j) : stair σ b t l = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (h j)

theorem sum_stair (σ : Equiv.Perm (Fin 3)) (b t : Fin 3 → ℝ) :
    ∑ l, stair σ b t l = ∑ j, (b j + t j) := by
  simp only [stair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (prefixSet σ j)]
  · simp [add_comm]
  · exact fun i _ hi => Finset.sum_eq_zero fun _ _ => if_neg hi
  · simp

theorem sOf_stair (σ : Equiv.Perm (Fin 3)) (b t : Fin 3 → ℝ) : sOf (stair σ b t) = ∑ j, t j := by
  have h : ∀ l : Label, (if l.2 then stair σ b t l else 0) = stair σ 0 t l := fun ⟨i, top⟩ => by
    cases top <;> simp [stair]
  rw [sOf, Finset.sum_congr rfl fun l _ => h l, sum_stair]
  simp

theorem qOf_stair (σ : Equiv.Perm (Fin 3)) (b t : Fin 3 → ℝ) :
    qOf (stair σ b t) (σ 0) = b 0 + t 0 + (b 1 + t 1) / 2 + (b 2 + t 2) / 3 ∧
      qOf (stair σ b t) (σ 1) = (b 1 + t 1) / 2 + (b 2 + t 2) / 3 ∧
        qOf (stair σ b t) (σ 2) = (b 2 + t 2) / 3 := by
  have key : ∀ k, qOf (stair σ b t) k = ∑ j, if mem (prefixSet σ j) k then
      (b j + t j) / size (prefixSet σ j) else 0 := fun k => by
    have h : ∀ l : Label, (if mem l.1 k then stair σ b t l / size l.1 else 0) =
        stair σ (fun j => if mem (prefixSet σ j) k then b j / size (prefixSet σ j) else 0)
          (fun j => if mem (prefixSet σ j) k then t j / size (prefixSet σ j) else 0) l := by
      intro l
      obtain ⟨i, top⟩ := l
      by_cases hi : ∃ j, i = prefixSet σ j
      · obtain ⟨j, rfl⟩ := hi
        cases top <;> simp [stair_prefixSet]
      · push Not at hi
        simp [stair_eq_zero _ _ _ (i, top) hi]
    simp only [qOf, h, sum_stair]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  obtain ⟨h, e2⟩ := perm_cases σ
  simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    decide_eq_true_eq] at h
  simp only [key, Fin.sum_univ_three]
  rcases h with h | h | h | h | h | h <;> obtain ⟨a, a', a'', e0, e1⟩ := h <;>
    rw [a, a', a'', e0, e1, e2] <;> simp +decide [size_eq]

/-- The weights at the bottom of three consecutive masses below a level. -/
def staircase (L : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  ![min (L 0) B - min 0 B, min (L 0 + L 1) B - min (L 0) B,
    min (L 0 + L 1 + L 2) B - min (L 0 + L 1) B]

theorem weight_eq_stair {c : Coords} (hc : c ∈ prism) {σ : Equiv.Perm (Fin 3)}
    (h1 : c.1 (σ 1) ≤ c.1 (σ 0)) (h2 : c.1 (σ 2) ≤ c.1 (σ 1)) {L : Fin 3 → ℝ}
    (e0 : L 0 = c.1 (σ 0) - c.1 (σ 1)) (e1 : L 1 = 2 * (c.1 (σ 1) - c.1 (σ 2)))
    (e2 : L 2 = 3 * c.1 (σ 2)) :
    weight c = stair σ (staircase L (1 - c.2)) fun j => L j - staircase L (1 - c.2) j := by
  have hs : c.1 (σ 0) + c.1 (σ 1) + c.1 (σ 2) = 1 := by
    rw [← hc.1.2, ← Equiv.sum_comp σ c.1, Fin.sum_univ_three]
  obtain ⟨hc0, hc1, hc2⟩ := cumul_prefixSet hc.1 h1 h2
  have hlam := lam_eq hc.1 h1 h2
  funext ⟨i, top⟩
  by_cases hi : ∃ j, i = prefixSet σ j
  · obtain ⟨j, rfl⟩ := hi
    rw [stair_prefixSet]
    have hl : lam c.1 (prefixSet σ j) = L j := by
      rw [hlam]
      simp only [(prefixSet_injective σ).eq_iff]
      fin_cases j <;> simp [e0, e1, e2]
    have hb : bottomWeight c (prefixSet σ j) = staircase L (1 - c.2) j := by
      unfold bottomWeight
      rw [hl]
      fin_cases j <;> simp only [staircase, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc0, hc1, hc2] <;>
        congr 2 <;> linarith
    simp only [weight, hl, hb]
  · push Not at hi
    rw [stair_eq_zero _ _ _ _ hi]
    have hl : lam c.1 i = 0 := by simp [hlam, hi]
    simp [weight, bottomWeight, hl]

theorem staircase_bounds {L : Fin 3 → ℝ} (hL : ∀ j, 0 ≤ L j) {B : ℝ} (hB : 0 ≤ B)
    (hB1 : B ≤ L 0 + L 1 + L 2) :
    (∀ j, 0 ≤ staircase L B j ∧ staircase L B j ≤ L j) ∧ ∑ j, staircase L B j = B ∧
      ∀ i j, L i - staircase L B i ≠ 0 → staircase L B j ≠ 0 → j ≤ i := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  refine ⟨fun j => ?_, ?_, fun i j => ?_⟩
  · fin_cases j <;> simp [staircase] <;> grind
  · simp [staircase, Fin.sum_univ_three]
    grind
  · fin_cases i <;> fin_cases j <;> simp [staircase] <;> grind

/-- A label at the top and one at the bottom in one simplex. -/
theorem le_of_comparable {σ : Equiv.Perm (Fin 3)} {i j : Fin 3}
    (h : Comparable (prefixSet σ i, true) (prefixSet σ j, false)) : j ≤ i :=
  (by decide +kernel : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3),
    Comparable (prefixSet σ i, true) (prefixSet σ j, false) → j ≤ i) σ i j h

theorem comparable_prefixSet {σ : Equiv.Perm (Fin 3)} (i j : Fin 3) (a b : Bool)
    (h : a = true → b = false → j ≤ i) (h' : b = true → a = false → i ≤ j) :
    Comparable (prefixSet σ i, a) (prefixSet σ j, b) :=
  (by decide +kernel : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) (a b : Bool),
    (a = true → b = false → j ≤ i) → (b = true → a = false → i ≤ j) →
      Comparable (prefixSet σ i, a) (prefixSet σ j, b)) σ i j a b h h'

/-- The weights of a point: nonnegative, of sum one, on a chain, and inverse to the linear maps. -/
theorem weight_spec {c : Coords} (hc : c ∈ prism) :
    (∀ l, 0 ≤ weight c l) ∧ ∑ l, weight c l = 1 ∧ qOf (weight c) = c.1 ∧ sOf (weight c) = c.2 ∧
      ∀ l l', weight c l ≠ 0 → weight c l' ≠ 0 → Comparable l l' := by
  obtain ⟨σ, h1, h2⟩ := exists_sorted c.1
  have hs : c.1 (σ 0) + c.1 (σ 1) + c.1 (σ 2) = 1 := by
    rw [← hc.1.2, ← Equiv.sum_comp σ c.1, Fin.sum_univ_three]
  set L : Fin 3 → ℝ :=
    ![c.1 (σ 0) - c.1 (σ 1), 2 * (c.1 (σ 1) - c.1 (σ 2)), 3 * c.1 (σ 2)] with hLdef
  have hw := weight_eq_stair hc h1 h2 (L := L) rfl rfl rfl
  have hL : ∀ j, 0 ≤ L j := fun j => by
    have := hc.1.1 (σ 2)
    fin_cases j <;> simp [hLdef] <;> linarith
  obtain ⟨hs0, hs1⟩ := hc.2
  have hLs : L 0 + L 1 + L 2 = 1 := by simp [hLdef]; linarith
  obtain ⟨hb, hsum, hst⟩ := staircase_bounds hL (B := 1 - c.2) (by linarith) (by linarith)
  set b := staircase L (1 - c.2)
  have hnz : ∀ i, weight c i ≠ 0 → ∃ j, i.1 = prefixSet σ j := fun i h => by
    by_contra h'
    push Not at h'
    exact h (hw ▸ stair_eq_zero _ _ _ _ h')
  refine ⟨fun l => ?_, ?_, ?_, ?_, fun l l' hl hl' => ?_⟩
  · by_cases h : weight c l = 0
    · rw [h]
    obtain ⟨j, hj⟩ := hnz l h
    obtain ⟨i, top⟩ := l
    simp only at hj
    subst hj
    rw [hw, stair_prefixSet]
    obtain ⟨p, p'⟩ := hb j
    cases top <;> simp <;> linarith
  · rw [hw, sum_stair, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three] at hsum
    linarith
  · rw [hw]
    obtain ⟨q0, q1, q2⟩ := qOf_stair σ b fun j => L j - b j
    funext k
    obtain ⟨j, rfl⟩ := σ.surjective k
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, q0, q1, q2] <;>
      simp [hLdef]
  · rw [hw, sOf_stair, Finset.sum_sub_distrib, hsum, Fin.sum_univ_three]
    linarith
  · obtain ⟨i, hi⟩ := hnz l hl
    obtain ⟨j, hj⟩ := hnz l' hl'
    obtain ⟨x, a⟩ := l
    obtain ⟨y, a'⟩ := l'
    simp only at hi hj
    subst hi hj
    rw [hw, stair_prefixSet] at hl hl'
    refine comparable_prefixSet i j a a' (fun ha hb => ?_) fun hb ha => ?_
    · subst ha hb; exact hst i j hl hl'
    · subst ha hb; exact hst j i hl' hl

/-- Weights on a chain are those of their point. -/
theorem weight_eq {w : Label → ℝ} (h0 : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1)
    (hchain : ∀ l l', w l ≠ 0 → w l' ≠ 0 → Comparable l l') :
    (qOf w, sOf w) ∈ prism ∧ weight (qOf w, sOf w) = w := by
  classical
  obtain ⟨σ, hσ⟩ := exists_order (({l : Label | w l ≠ 0} : Finset Label).image Prod.fst) (by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
    exact (hchain l l' hl hl').imp And.left And.left)
  set b : Fin 3 → ℝ := fun j => w (prefixSet σ j, false) with hb
  set t : Fin 3 → ℝ := fun j => w (prefixSet σ j, true) with ht
  have hw : w = stair σ b t := by
    funext ⟨i, top⟩
    by_cases hi : ∃ j, i = prefixSet σ j
    · obtain ⟨j, rfl⟩ := hi
      cases top <;> simp [stair_prefixSet, hb, ht]
    · push Not at hi
      rw [stair_eq_zero _ _ _ _ hi]
      by_contra h
      obtain ⟨j, hj⟩ := hσ i (Finset.mem_image.2 ⟨(i, top), by simp [h], rfl⟩)
      exact hi j hj
  have hb0 : ∀ j, 0 ≤ b j := fun j => h0 _
  have ht0 : ∀ j, 0 ≤ t j := fun j => h0 _
  have hst : ∀ i j, t i ≠ 0 → b j ≠ 0 → j ≤ i := fun i j hi hj =>
    le_of_comparable (hchain _ _ hi hj)
  have hsum := hw1
  rw [hw, sum_stair, Fin.sum_univ_three] at hsum
  obtain ⟨q0, q1, q2⟩ := qOf_stair σ b t
  rw [hw]
  have hs : sOf (stair σ b t) = t 0 + t 1 + t 2 := by rw [sOf_stair, Fin.sum_univ_three]
  have hc : (qOf (stair σ b t), sOf (stair σ b t)) ∈ prism := by
    refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
    · obtain ⟨j, rfl⟩ := σ.surjective k
      have := hb0 0; have := hb0 1; have := hb0 2
      have := ht0 0; have := ht0 1; have := ht0 2
      fin_cases j <;> simp [q0, q1, q2] <;> linarith
    · show ∑ k, qOf (stair σ b t) k = 1
      rw [← Equiv.sum_comp σ, Fin.sum_univ_three, q0, q1, q2]
      linarith
    · have := hb0 0; have := hb0 1; have := hb0 2
      have := ht0 0; have := ht0 1; have := ht0 2
      simp only [hs, Set.mem_Icc]
      constructor <;> linarith
  refine ⟨hc, ?_⟩
  have := hb0 0; have := hb0 1; have := hb0 2
  have := ht0 0; have := ht0 1; have := ht0 2
  rw [weight_eq_stair hc (σ := σ) (by simp only [q0, q1]; linarith)
    (by simp only [q1, q2]; linarith) (L := fun j => b j + t j) (by simp only [q0, q1]; ring)
    (by simp only [q1, q2]; ring) (by simp only [q2]; ring)]
  have hstair : staircase (fun j => b j + t j) (1 - sOf (stair σ b t)) = b := by
    have hB : 1 - sOf (stair σ b t) = b 0 + b 1 + b 2 := by rw [hs]; linarith
    have a01 := hst 0 1
    have a02 := hst 0 2
    have a12 := hst 1 2
    have na : ¬(1 : Fin 3) ≤ 0 := by decide
    have nb : ¬(2 : Fin 3) ≤ 0 := by decide
    have nc : ¬(2 : Fin 3) ≤ 1 := by decide
    rw [hB]
    funext j
    fin_cases j <;> simp [staircase] <;> grind
  simp only [hstair, add_sub_cancel_left]

/-- Weights vanish at the labels moved by an exchange that fixes the point. -/
theorem weight_eq_zero {c : Coords} (hc : c ∈ prism) (a : Fin 4) (h : Fixes a c)
    (l : Label) (hl : ¬Avoids a l) : weight c l = 0 := by
  obtain ⟨h0, -, hq, hs, -⟩ := weight_spec hc
  revert h hl
  refine Fin.cases (fun (h : c.2 = 0) hl => ?_) (fun k (h : c.1 k = 0) hl => ?_) a
  · have hl : l.2 = true := by simpa [Avoids] using hl
    rw [h, sOf, Finset.sum_eq_zero_iff_of_nonneg fun l _ => by split_ifs <;> simp [h0]] at hs
    simpa [hl] using hs l (Finset.mem_univ l)
  · have hm : mem l.1 k = true := by simpa [Avoids] using hl
    rw [← hq, qOf, Finset.sum_eq_zero_iff_of_nonneg fun l _ => by
      split_ifs <;> simp [div_nonneg, h0]] at h
    have := h l (Finset.mem_univ l)
    have hsz : size l.1 ≠ 0 :=
      (by decide : ∀ (i : Fin 7) (k : Fin 3), mem i k = true → size i ≠ 0) l.1 k hm
    simpa [hm, hsz] using this

/-- An exchange that keeps every label carrying weight fixes the point. -/
theorem fixes_of_avoids {c : Coords} (hc : c ∈ prism) (a : Fin 4)
    (h : ∀ l, weight c l ≠ 0 → Avoids a l) : Fixes a c := by
  obtain ⟨-, -, hq, hs, -⟩ := weight_spec hc
  revert h
  refine Fin.cases (fun h => ?_) (fun k h => ?_) a
  · show c.2 = 0
    rw [← hs]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : weight c l = 0
    · simp [hl]
    · simp [show l.2 = false from h l hl]
  · show c.1 k = 0
    rw [← hq]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : weight c l = 0
    · simp [hl]
    · simp [show mem l.1 k = false from h l hl]

/-- A chain of labels carrying weight has a greatest member. -/
theorem exists_greatest {c : Coords} (hc : c ∈ prism) :
    ∃ l, weight c l ≠ 0 ∧ ∀ l', weight c l' ≠ 0 → Below l' l := by
  obtain ⟨-, h1, -, -, hch⟩ := weight_spec hc
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image ({l : Label | weight c l ≠ 0} : Finset Label) rank
    (Finset.filter_nonempty_iff.2 (by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun l hl => h l hl] at h1
      exact zero_ne_one h1))
  refine ⟨l, (Finset.mem_filter.1 hl).2, fun l' hl' => ?_⟩
  rcases hch l' l hl' (Finset.mem_filter.1 hl).2 with h | h
  · exact h
  · by_cases e : l = l'
    · exact e ▸ ⟨fun _ => id, id⟩
    · exact absurd (h.rank_lt e) (not_lt.2 (hmax l' (by simp [hl'])))

end TuraevViro.GluedTetrahedra.CuspedTriangulation
