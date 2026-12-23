import Canon.Knot.MontesinosClassification.Proofs.Isotopic
import Canon.Lemmas.Diagram.ClosedRowCycle
import Canon.Lemmas.Diagram.Montesinos.AlternatingAdequate
import Canon.Lemmas.Diagram.Montesinos.Closure
import Canon.Lemmas.Diagram.Montesinos.Prime
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry

/-!
# Reduced diagrams of Montesinos links

A Montesinos link `M(e; r₁, …, rₖ)` with `k ≥ 3` has a reduced Montesinos diagram without band: its
slopes are representatives of the `rᵢ` modulo `1` with sum `e + Σ rᵢ`, and the number of negative
ones can be read off the integer `e + Σ ⌊rᵢ⌋`.

## Main results

* `FurtherProofs.isMontesinosLink_of_invariants_eq`
* `FurtherProofs.isReducedMontesinos_montesinosOfRat`
* `FurtherProofs.exists_slopes`
-/

open scoped Manifold

namespace FurtherProofs

open Diagram FurtherTheory

/-! ### The standard diagram is reduced -/

/-- Partial quotients of a fraction above `1` are positive. -/
theorem partialQuotients_pos : ∀ (n p q : ℕ), q < p → ∀ a ∈ partialQuotients n p q, 0 < a
  | 0, _, _, _, _, h => by simp [partialQuotients] at h
  | n + 1, p, q, hpq, a, h => by
    unfold partialQuotients at h
    split_ifs at h with hq
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Nat.div_pos hpq.le (Nat.pos_of_ne_zero hq)
      · exact partialQuotients_pos n q (p % q) (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)) a h

/-- Only the first partial quotient can vanish. -/
theorem partialQuotients_tail_pos (n p q : ℕ) :
    ∀ a ∈ (partialQuotients n p q).tail, 0 < a := by
  intro a h
  cases n with
  | zero => simp [partialQuotients] at h
  | succ n =>
    unfold partialQuotients at h
    split_ifs at h with hq
    · simp at h
    · exact partialQuotients_pos n q (p % q) (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)) a h

/-- With all crossings at the right or on top the bands of a continued fraction draw its rational
tangle, whichever band comes first. -/
theorem bandTangle_map_true (b : Bool) (a : List ℤ) :
    bandTangle b (a.map fun k => (k, true)) = rationalAux b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons k a ih => cases b <;> simp [bandTangle, rationalAux, ih]

/-- The entries of the continued fraction of `x` have the sign of `x`, and only the first one can
vanish. -/
theorem isConstantSign_continuedFraction {x : ℚ} (hx : x ≠ 0) :
    IsConstantSign x ((continuedFraction x).map fun k => (k, true)) := by
  have hcf : continuedFraction x = (partialQuotients (x.den + 1) x.num.natAbs x.den).map
      fun n : ℕ => if 0 < x then (n : ℤ) else -n := by
    refine List.map_congr_left fun n _ => ?_
    by_cases h : 0 < x
    · simp [h, h.le]
    · have h' : ¬ 0 ≤ x := fun h' => h (h'.lt_of_ne' hx)
      simp [h, h']
  refine ⟨fun b hb => ?_, fun b hb hb0 => ?_, ?_⟩
  · rw [hcf, List.map_map, ← List.map_tail] at hb
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
    have := partialQuotients_tail_pos _ _ _ n hn
    simp only [Function.comp_apply]
    split <;> omega
  · rw [hcf, List.map_map] at hb
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hb
    simp only [Function.comp_apply] at hb0 ⊢
    split <;> rename_i h <;> simp only [h, if_true, if_false, iff_true, iff_false] at hb0 ⊢ <;>
      omega
  · have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hid : ((continuedFraction x).map fun k => (k, true)).map Prod.fst =
        continuedFraction x := by
      rw [List.map_map]
      exact List.map_id _
    rw [hid]
    obtain ⟨ε, -, h⟩ := fraction_continuedFraction_eq x
    rw [h]
    push_cast
    rw [mul_left_comm, x.mul_den_eq_num]

/-- The standard diagram without band is a reduced Montesinos diagram if the slopes have one sign
or are all smaller than `1`. -/
theorem isReducedMontesinos_montesinosOfRat {r : List ℚ} (hr : 3 ≤ r.length)
    (hden : ∀ x ∈ r, x.den ≠ 1)
    (hs : (∀ q ∈ r, 0 < q) ∨ (∀ q ∈ r, q < 0) ∨ ∀ q ∈ r, |q| < 1) :
    IsReducedMontesinos (montesinosOfRat 0 r) r := by
  refine ⟨hr, hden, hs, r.map fun x => (continuedFraction x).map fun k => (k, true),
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x hx =>
      isConstantSign_continuedFraction fun h => hden x hx (by rw [h]; rfl)), ?_⟩
  have hrow : (r.map fun x => (continuedFraction x).map fun k => (k, true)).map (bandTangle true) =
      (r.map continuedFraction).map rationalTangle := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => bandTangle_map_true true _
  rw [hrow, montesinosOfRat, closedRow_append_zero]
  exact PD.Iso.refl _

/-- The number of crossings of a rational tangle is the sum of the sizes of its bands. -/
theorem numCrossings_rationalAux (a : List ℤ) :
    ∀ b, (rationalAux b a).numCrossings = (a.map Int.natAbs).sum := by
  have hit : ∀ (tw : TangleB.PD 2 2 → TangleB.PD 2 2),
      (∀ T, (tw T).numCrossings = T.numCrossings + 1) → ∀ (n : ℕ) (T : TangleB.PD 2 2),
      (tw^[n] T).numCrossings = n + T.numCrossings := by
    intro tw htw n T
    induction n with
    | zero => exact (zero_add _).symm
    | succ n ih => rw [Function.iterate_succ_apply', htw, ih]; omega
  induction a with
  | nil => exact fun b => by cases b <;> rfl
  | cons k a ih =>
    intro b
    rw [List.map_cons, List.sum_cons]
    cases b
    · exact (hit _ (fun _ => rfl) _ _).trans (congrArg _ (ih true))
    · exact (hit _ (fun _ => rfl) _ _).trans (congrArg _ (ih false))

/-- The rational tangle of a number that is not an integer has a crossing. -/
theorem numCrossings_rationalTangle_pos {x : ℚ} (hx : x.den ≠ 1) :
    0 < (rationalTangle (continuedFraction x)).numCrossings := by
  have key : ∀ a : List ℤ, (a.map Int.natAbs).sum = 0 →
      (fraction a).1 = 0 ∨ (fraction a).2 = 0 := by
    intro a
    induction a with
    | nil => exact fun _ => .inr rfl
    | cons k a ih =>
      intro h
      rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at h
      rcases ih h.2 with h' | h'
      · exact .inr h'
      · exact .inl (by simp [fraction, h.1, h'])
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨h1, h2⟩ := fraction_continuedFraction_ne_zero (x := x)
    (by have := x.den_pos; omega)
  exact (key _ ((numCrossings_rationalAux _ true).symm.trans h)).elim h1 h2

/-- The standard diagram without band has at least as many crossings as tangles. -/
theorem length_le_numCrossings_montesinosOfRat {r : List ℚ} (hden : ∀ x ∈ r, x.den ≠ 1) :
    r.length ≤ (montesinosOfRat 0 r).numCrossings := by
  rw [montesinosOfRat, closedRow_append_zero]
  show _ ≤ (((r.map continuedFraction).map rationalTangle).foldr tangleSum zeroTangle).numCrossings
  induction r with
  | nil => exact Nat.zero_le _
  | cons x r ih =>
    have h1 := numCrossings_rationalTangle_pos (hden x List.mem_cons_self)
    have h2 := ih fun y hy => hden y (List.mem_cons_of_mem _ hy)
    show r.length + 1 ≤ (rationalTangle (continuedFraction x)).numCrossings +
      (((r.map continuedFraction).map rationalTangle).foldr tangleSum zeroTangle).numCrossings
    omega

/-! ### Mirror images -/

/-- Changing every crossing of a rational tangle changes the signs of the entries. -/
theorem flipTangle_rationalTangle (a : List ℤ) :
    flipTangle (rationalTangle a) = rationalTangle (a.map fun k => -k) := by
  suffices h : ∀ b, flipTangle (rationalAux b a) = rationalAux b (a.map fun k => -k) from h true
  have hit : ∀ (tw : Bool → TangleB.PD 2 2 → TangleB.PD 2 2),
      (∀ p T, flipTangle (tw p T) = tw (!p) (flipTangle T)) → ∀ (k : ℤ) (T : TangleB.PD 2 2),
      flipTangle ((tw (decide (0 < k)))^[k.natAbs] T) =
        (tw (decide (0 < -k)))^[(-k).natAbs] (flipTangle T) := by
    intro tw htw k T
    have key : ∀ (p : Bool) (n : ℕ),
        flipTangle ((tw p)^[n] T) = (tw (!p))^[n] (flipTangle T) := by
      intro p n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', htw, ih]
    rw [key, Int.natAbs_neg]
    rcases lt_trichotomy k 0 with h | rfl | h
    · rw [decide_eq_false h.le.not_gt, decide_eq_true (neg_pos.2 h), Bool.not_false]
    · rfl
    · rw [decide_eq_true h, decide_eq_false (neg_nonpos.2 h.le).not_gt, Bool.not_true]
  have h0 : flipTangle inftyTangle = inftyTangle ∧ flipTangle zeroTangle = zeroTangle := by
    constructor
    · unfold flipTangle inftyTangle
      congr 1
      exact funext fun c => c.elim0
    · unfold flipTangle zeroTangle
      congr 1
      exact funext fun c => c.elim0
  induction a with
  | nil => exact fun b => by cases b <;> [exact h0.2; exact h0.1]
  | cons k a ih =>
    intro b
    cases b
    · exact (hit vTwist flipTangle_vTwist k _).trans (congrArg _ (ih true))
    · exact (hit hTwist flipTangle_hTwist k _).trans (congrArg _ (ih false))

/-- The mirror image of a closed row has the opposite entries. -/
theorem closedRow_mirror (l : List (List ℤ)) :
    (closedRow l).mirror = closedRow (l.map fun a => a.map fun k => -k) := by
  rw [closedRow, closedRow, ← numerator_flipTangle]
  refine congrArg numerator ?_
  induction l with
  | nil =>
    show flipTangle zeroTangle = zeroTangle
    unfold flipTangle zeroTangle
    congr 1
    exact funext fun c => c.elim0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons] at ih ⊢
    rw [flipTangle_tangleSum, flipTangle_rationalTangle, ih]

/-- The mirror image of the standard diagram is that of the opposite numbers. -/
theorem montesinosOfRat_mirror (e : ℤ) (r : List ℚ) :
    (montesinosOfRat e r).mirror = montesinosOfRat (-e) (r.map fun x => -x) := by
  rw [montesinosOfRat, montesinosOfRat, closedRow_mirror, List.map_append, List.map_map,
    List.map_map]
  refine congrArg (fun l => closedRow (l ++ [[-e]])) (List.map_congr_left fun x _ => ?_)
  exact (Canon.RowBracket.continuedFraction_neg x).symm

/-! ### Adequacy -/

/-- The standard diagram without band is `A`-adequate if all slopes have one sign, and if they are
smaller than `1` and two of them are positive. -/
theorem isAAdequate_montesinosOfRat {r : List ℚ} (hr : 3 ≤ r.length)
    (hden : ∀ x ∈ r, x.den ≠ 1)
    (hs : (∀ q ∈ r, 0 < q) ∨ (∀ q ∈ r, q < 0) ∨
      (∀ q ∈ r, |q| < 1) ∧ 2 ≤ r.countP fun q => 0 < q) :
    (montesinosOfRat 0 r).IsAAdequate := by
  rcases hs with h | h | h
  · refine (isReducedMontesinos_montesinosOfRat hr hden (.inl h)).isAAdequate ?_
    rw [List.countP_eq_length.2 fun q hq => decide_eq_true (h q hq)]
    omega
  · have h' : ∀ q ∈ r.map fun x => -x, 0 < q := fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      exact neg_pos.2 (h x hx)
    have hden' : ∀ q ∈ r.map fun x => -x, q.den ≠ 1 := fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      rw [Rat.den_neg_eq_den]
      exact hden x hx
    have hr' : 3 ≤ (r.map fun x => -x).length := by rwa [List.length_map]
    have hM := isReducedMontesinos_montesinosOfRat hr' hden' (.inl h')
    have hred := (hM.isPrime h').isReduced (hM.isAlternating_iff.2 (.inl h'))
      ((by omega : 2 ≤ (r.map fun x => -x).length).trans
        (length_le_numCrossings_montesinosOfRat hden'))
    rw [← neg_zero, ← montesinosOfRat_mirror] at hred
    exact PD.IsAlternating.isAAdequate
      ((isReducedMontesinos_montesinosOfRat hr hden (.inr (.inl h))).isAlternating_iff.2 (.inr h))
      hred
  · exact (isReducedMontesinos_montesinosOfRat hr hden (.inr (.inr h.1))).isAAdequate h.2

/-! ### Change of the slopes -/

open Canon.UnorientedWord in
/-- A Montesinos link is also that of every other row with the same invariants. -/
theorem isMontesinosLink_of_invariants_eq {n : ℕ} {e e' : ℤ} {r r' : List ℚ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Knot.IsMontesinosLink e r L) (h0 : r' ≠ []) (hden' : ∀ x ∈ r', 2 ≤ x.den)
    (hsum : (e : ℚ) + r.sum = (e' : ℚ) + r'.sum)
    (hσ : (r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :
    Knot.IsMontesinosLink e' r' L := by
  obtain ⟨-, hden, o, ho⟩ := hL
  obtain ⟨L₀, h₀, hr₀⟩ := PD.isDiagramOfSphere_iff_represents.1 ho
  obtain ⟨T, A, hA, hT, hi⟩ := exists_drawsTangle_montesinosOfRat e hden
  obtain ⟨T', A', hA', hT', hi'⟩ := exists_drawsTangle_montesinosOfRat e' hden'
  obtain ⟨d, L', hd, hr', hL'⟩ :=
    ((same_closeWord_rows hA hA' hsum hσ).draws _).1 (hT.draws hi hr₀)
  obtain ⟨o', ho'⟩ := PD.exists_isDiagramOf_iff_represents.2
    ((Canon.UnorientedDiagram.Represents.of_linkDiagram hr'
      ((hT'.isIso_linkDiagram d hd).symm.trans hi')).of_isIsotopicUnoriented hL'.symm)
  exact ⟨h0, hden', o', L₀, h₀, ho'⟩

/-! ### The choice of the slopes -/

/-- The sum of the numbers of a list is that of their integral and fractional parts. -/
theorem sum_floor_add_sum_fract (r : List ℚ) :
    (((r.map Int.floor).sum : ℤ) : ℚ) + (r.map Int.fract).sum = r.sum := by
  induction r with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ← ih]
    linear_combination Int.floor_add_fract x

/-- Shifting the fractional parts by an integer. -/
theorem shift_fract (r : List ℚ) (c : ℤ) :
    (r.map fun x : ℚ => Int.fract x + (c : ℚ)).map Int.fract = r.map Int.fract ∧
      (r.map fun x : ℚ => Int.fract x + (c : ℚ)).sum = (r.map Int.fract).sum + r.length * c := by
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun x _ => by simp
  · induction r with
    | nil => simp
    | cons x r ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      ring

/-- The fractional part of a number that is not an integer lies strictly between `0` and `1`. -/
theorem fract_mem {x : ℚ} (hx : 2 ≤ x.den) : 0 < Int.fract x ∧ Int.fract x < 1 := by
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg x) fun h => ?_, Int.fract_lt_one x⟩
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.1 h.symm
  rw [← hz] at hx
  simp at hx

/-- Shifts of the fractional part keep the denominator. -/
theorem den_fract_add (x : ℚ) (c : ℤ) : (Int.fract x + (c : ℚ)).den = x.den := by
  have h : Int.fract x + (c : ℚ) = x + ((c - ⌊x⌋ : ℤ) : ℚ) := by
    rw [Int.fract]; push_cast; ring
  rw [h, Rat.add_intCast_den]

/-- Let `s` be the integral part of a row of `k ≥ 3` fractions, with the band.  There are slopes
congruent to the fractions, with the same sum, that all have one sign or are smaller than `1`.  In
the second case two of them are positive unless `s = 1 - k`. -/
theorem exists_slopes {e : ℤ} {r : List ℚ} (hr : 3 ≤ r.length) (hden : ∀ x ∈ r, 2 ≤ x.den) :
    ∃ r' : List ℚ, r'.map Int.fract = r.map Int.fract ∧ r'.sum = e + r.sum ∧
      (∀ x ∈ r', 2 ≤ x.den) ∧ ((∀ q ∈ r', 0 < q) ∨ (∀ q ∈ r', q < 0) ∨
        (∀ q ∈ r', |q| < 1) ∧
          (e + (r.map Int.floor).sum ≠ 1 - r.length → 2 ≤ r'.countP fun q => 0 < q)) := by
  set s := e + (r.map Int.floor).sum with hsdef
  have hsum : (e : ℚ) + r.sum = s + (r.map Int.fract).sum := by
    rw [← sum_floor_add_sum_fract r, hsdef]; push_cast; ring
  rw [hsum]
  -- all slopes shifted by `c`, and the first one by `d` more
  have hshift : ∀ (c d : ℤ), r.length * c + d = s → ∃ r' : List ℚ,
      r'.map Int.fract = r.map Int.fract ∧ r'.sum = s + (r.map Int.fract).sum ∧
      (∀ x ∈ r', 2 ≤ x.den) ∧
      ∀ q ∈ r', ∃ y : ℚ, (0 < y ∧ y < 1) ∧ (q = y + c ∨ q = y + c + d) := by
    intro c d hcd
    obtain ⟨x, t, rfl⟩ : ∃ x t, r = x :: t := List.exists_cons_of_length_pos (by omega)
    refine ⟨(Int.fract x + ((c + d : ℤ) : ℚ)) :: t.map fun x : ℚ => Int.fract x + (c : ℚ),
      ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, Int.fract_add_intCast, Int.fract_fract,
        (shift_fract t c).1]
    · rw [List.sum_cons, (shift_fract t c).2, ← hcd]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      ring
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [den_fract_add]; exact hden x List.mem_cons_self
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        rw [den_fract_add]; exact hden z (List.mem_cons_of_mem _ hz)
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨Int.fract x, fract_mem (hden x List.mem_cons_self), .inr (by push_cast; ring)⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
        exact ⟨Int.fract z, fract_mem (hden z (List.mem_cons_of_mem _ hz)), .inl rfl⟩
  rcases le_or_gt 0 s with h0 | h0
  · obtain ⟨r', h1, h2, h3, h4⟩ := hshift 0 s (by simp)
    refine ⟨r', h1, h2, h3, .inl fun q hq => ?_⟩
    obtain ⟨y, ⟨hy, -⟩, rfl | rfl⟩ := h4 q hq
    · simpa using hy
    · have : (0 : ℚ) ≤ s := by exact_mod_cast h0
      push_cast
      linarith
  rcases le_or_gt s (-r.length) with h1 | h1
  · obtain ⟨r', h1', h2, h3, h4⟩ := hshift (-1) (s + r.length) (by ring)
    refine ⟨r', h1', h2, h3, .inr (.inl fun q hq => ?_)⟩
    obtain ⟨y, ⟨-, hy⟩, rfl | rfl⟩ := h4 q hq
    · push_cast; linarith
    · have : ((s + r.length : ℤ) : ℚ) ≤ 0 := by exact_mod_cast (by omega : s + r.length ≤ 0)
      push_cast at this ⊢
      linarith
  -- the first `-s` slopes are negative and the others positive
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s = -m := ⟨s.natAbs, by omega⟩
  have hm2 : m < r.length := by omega
  have hlen : (r.take m).length = m := by rw [List.length_take]; omega
  refine ⟨((r.take m).map fun x : ℚ => Int.fract x + ((-1 : ℤ) : ℚ)) ++
    (r.drop m).map fun x : ℚ => Int.fract x + ((0 : ℤ) : ℚ), ?_, ?_, ?_,
      .inr (.inr ⟨?_, fun hs => ?_⟩)⟩
  · rw [List.map_append, (shift_fract _ _).1, (shift_fract _ _).1, ← List.map_append,
      List.take_append_drop]
  · rw [List.sum_append, (shift_fract _ _).2, (shift_fract _ _).2, hlen, hm]
    conv_rhs => rw [← List.take_append_drop m r, List.map_append, List.sum_append]
    push_cast
    ring
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy <;>
      rw [den_fract_add]
    · exact hden z (List.mem_of_mem_take hz)
    · exact hden z (List.mem_of_mem_drop hz)
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    · obtain ⟨h1, h2⟩ := fract_mem (hden z (List.mem_of_mem_take hz))
      rw [abs_lt]; push_cast; constructor <;> linarith
    · obtain ⟨h1, h2⟩ := fract_mem (hden z (List.mem_of_mem_drop hz))
      rw [abs_lt]; push_cast; constructor <;> linarith
  · rw [List.countP_append]
    have : ((r.drop m).map fun x : ℚ => Int.fract x + ((0 : ℤ) : ℚ)).countP (fun q => 0 < q) =
        (r.drop m).length := by
      rw [List.countP_eq_length.2, List.length_map]
      intro q hq
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
      have := (fract_mem (hden z (List.mem_of_mem_drop hz))).1
      simpa using this
    rw [this, List.length_drop]
    omega

end FurtherProofs
