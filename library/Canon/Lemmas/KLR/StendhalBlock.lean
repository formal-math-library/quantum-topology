import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.Concat

/-!
# Diagrams of a Khovanov–Lauda–Rouquier algebra on a block of black strands

Let `S` be a finite set of Stendhal triples with black strands `N` and `p` a position such that
in every triple of `S` the black strands `p, …, p + |ν| - 1` have labels of content `ν` and no
red strand stands between two of them, and such that `S` is closed under the exchange of two
neighbouring strands of this block (`KLR.StendhalAlgebra.IsBlock`). A diagram of `R(ν)` can then
be drawn on the block of each triple of `S`, the other strands being vertical: this is the
multiplicative linear map `KLR.StendhalAlgebra.blockHom : R(ν) → T̃^λ`, which sends the unit to
the sum of the idempotents of the triples in `S`. The images of two disjoint blocks commute
(`KLR.StendhalAlgebra.blockHom_commute`).

The relations are checked for the sums `dotSum`, `crossSum` of all dots on a strand and of all
crossings of two neighbouring strands, cut by the idempotents of the triples.
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {N : Multiset I}

/-! ### Sums of dots and of crossings over all triples -/

/-- The sum over all triples of the dots on the black strand `a`. -/
noncomputable def dotSum (a : Fin (Multiset.card N)) : StendhalAlgebra Q lam N :=
  ∑ s : StendhalTriple lam N, dot Q lam a s

open Classical in
/-- The sum of the crossings of the black strands `a`, `a + 1` over the triples in which these
two strands are neighbours. -/
noncomputable def crossSum (a : Fin (Multiset.card N - 1)) : StendhalAlgebra Q lam N :=
  ∑ s : StendhalTriple lam N, if h : s.Adjacent a then cross Q lam a s h else 0

variable {Q lam} in
/-- Multiplication on the right distributes over a finite sum in `T̃^λ`. -/
theorem finsetSum_mul {ι : Type*} (t : Finset ι) (f : ι → StendhalAlgebra Q lam N)
    (x : StendhalAlgebra Q lam N) : (∑ j ∈ t, f j) * x = ∑ j ∈ t, f j * x :=
  Finset.sum_mul _ _ _

variable {Q lam} in
/-- Multiplication on the left distributes over a finite sum in `T̃^λ`. -/
theorem mul_finsetSum {ι : Type*} (t : Finset ι) (f : ι → StendhalAlgebra Q lam N)
    (x : StendhalAlgebra Q lam N) : x * ∑ j ∈ t, f j = ∑ j ∈ t, x * f j :=
  Finset.mul_sum _ _ _

/-- A dot of a triple `s` times the idempotent of a different triple `t` is zero. -/
theorem dot_mul_idem_of_ne (a : Fin (Multiset.card N)) {s t : StendhalTriple lam N} (h : s ≠ t) :
    dot Q lam a s * idem Q lam t = 0 := by
  rw [← dot_mul_idem Q lam a s, mul_assoc, idem_mul_idem_of_ne Q lam h, mul_zero]

/-- The idempotent of a triple `t` times a dot of a different triple `s` is zero. -/
theorem idem_mul_dot_of_ne (a : Fin (Multiset.card N)) {s t : StendhalTriple lam N} (h : t ≠ s) :
    idem Q lam t * dot Q lam a s = 0 := by
  rw [← idem_mul_dot Q lam a s, ← mul_assoc, idem_mul_idem_of_ne Q lam h, zero_mul]

/-- A crossing of a triple `s` times the idempotent of a different triple `t` is zero. -/
theorem cross_mul_idem_of_ne {a : Fin (Multiset.card N - 1)} {s t : StendhalTriple lam N}
    (hs : s.Adjacent a) (h : s ≠ t) : cross Q lam a s hs * idem Q lam t = 0 := by
  rw [← cross_mul_idem Q lam a s hs, mul_assoc, idem_mul_idem_of_ne Q lam h, mul_zero]

/-- The idempotent of a triple `t` times a crossing of a triple `s` is zero unless `t` is `s` with
the two strands exchanged. -/
theorem idem_mul_cross_of_ne {a : Fin (Multiset.card N - 1)} {s t : StendhalTriple lam N}
    (hs : s.Adjacent a) (h : t ≠ s.swap a) : idem Q lam t * cross Q lam a s hs = 0 := by
  rw [← idem_mul_cross Q lam a s hs, ← mul_assoc, idem_mul_idem_of_ne Q lam h, zero_mul]

/-- The sum `dotSum Q lam a` times the idempotent of a triple `s` is the dot on the strand `a` of
`s`. -/
@[simp]
theorem dotSum_mul_idem (a : Fin (Multiset.card N)) (s : StendhalTriple lam N) :
    dotSum Q lam a * idem Q lam s = dot Q lam a s := by
  classical
  rw [dotSum]
  rw [finsetSum_mul]
  rw [Finset.sum_eq_single s]
  · exact dot_mul_idem Q lam a s
  · intro t _ ht; exact dot_mul_idem_of_ne Q lam a ht
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The idempotent of a triple `s` times the sum `dotSum Q lam a` is the dot on the strand `a` of
`s`. -/
@[simp]
theorem idem_mul_dotSum (a : Fin (Multiset.card N)) (s : StendhalTriple lam N) :
    idem Q lam s * dotSum Q lam a = dot Q lam a s := by
  classical
  rw [dotSum]
  rw [mul_finsetSum]
  rw [Finset.sum_eq_single s]
  · exact idem_mul_dot Q lam a s
  · intro t _ ht; exact idem_mul_dot_of_ne Q lam a ht.symm
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The sum of the dots on a strand commutes with the idempotents of the triples. -/
theorem dotSum_mul_idem_comm (a : Fin (Multiset.card N)) (s : StendhalTriple lam N) :
    dotSum Q lam a * idem Q lam s = idem Q lam s * dotSum Q lam a := by
  rw [dotSum_mul_idem, idem_mul_dotSum]

/-- The sum `crossSum Q lam a`, multiplied by the idempotent of a triple `s` whose strands `a` and
`a + 1` are neighbours, is the crossing of these two strands of `s`. -/
theorem crossSum_mul_idem {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) : crossSum Q lam a * idem Q lam s = cross Q lam a s h := by
  classical
  rw [crossSum]
  rw [finsetSum_mul]
  rw [Finset.sum_eq_single s]
  · rw [dif_pos h]; exact cross_mul_idem Q lam a s h
  · intro t _ ht
    by_cases h' : t.Adjacent a
    · rw [dif_pos h']; exact cross_mul_idem_of_ne Q lam h' ht
    · rw [dif_neg h', zero_mul]
  · intro h'; exact absurd (Finset.mem_univ s) h'

/-- The sum `crossSum Q lam a` times the idempotent of a triple in which the strands `a`, `a + 1`
are not neighbours is zero. -/
theorem crossSum_mul_idem_of_not {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : ¬ s.Adjacent a) : crossSum Q lam a * idem Q lam s = 0 := by
  classical
  rw [crossSum]
  rw [finsetSum_mul]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h' : t.Adjacent a
  · rw [dif_pos h']
    exact cross_mul_idem_of_ne Q lam h' fun e => h (e ▸ h')
  · rw [dif_neg h', zero_mul]

/-- The idempotent of `s.swap a` times the sum `crossSum Q lam a` is the crossing of the strands
`a`, `a + 1` of `s`. -/
theorem idem_swap_mul_crossSum {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) : idem Q lam (s.swap a) * crossSum Q lam a = cross Q lam a s h := by
  classical
  rw [crossSum]
  rw [mul_finsetSum]
  rw [Finset.sum_eq_single s]
  · rw [dif_pos h]; exact idem_mul_cross Q lam a s h
  · intro t _ ht
    by_cases h' : t.Adjacent a
    · rw [dif_pos h']
      refine idem_mul_cross_of_ne Q lam h' fun e => ht ?_
      rw [← StendhalTriple.swap_swap a t, ← e, StendhalTriple.swap_swap]
    · rw [dif_neg h', mul_zero]
  · intro h'; exact absurd (Finset.mem_univ s) h'

/-- The sum of the crossings of two strands moves the idempotent of a triple in which they are
neighbours to the idempotent of the triple with the two labels exchanged. -/
theorem crossSum_mul_idem_comm {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) :
    crossSum Q lam a * idem Q lam s = idem Q lam (s.swap a) * crossSum Q lam a := by
  rw [crossSum_mul_idem Q lam h, idem_swap_mul_crossSum Q lam h]

/-- Two elements of `T̃^λ` are equal if they agree after multiplication by every idempotent
`e(s)` on the right. -/
theorem eq_of_mul_idem {x y : StendhalAlgebra Q lam N}
    (h : ∀ s, x * idem Q lam s = y * idem Q lam s) : x = y := by
  rw [← mul_one x, ← mul_one y, ← sum_idem Q lam]
  rw [mul_finsetSum, mul_finsetSum]
  exact Finset.sum_congr rfl fun s _ => h s

/-- The sums of the dots on two strands commute. -/
theorem dotSum_comm (a b : Fin (Multiset.card N)) :
    dotSum Q lam a * dotSum Q lam b = dotSum Q lam b * dotSum Q lam a := by
  refine eq_of_mul_idem Q lam fun s => ?_
  rw [mul_assoc, mul_assoc, dotSum_mul_idem, dotSum_mul_idem, ← idem_mul_dot Q lam b s,
    ← idem_mul_dot Q lam a s, ← mul_assoc, ← mul_assoc, dotSum_mul_idem, dotSum_mul_idem,
    dot_mul_dot_comm]

/-- A product of two sums of crossings times the idempotent of a triple `s` is the product of the
two corresponding crossings, the second one of `s` and the first one of `s.swap b`. -/
theorem crossSum_mul_crossSum_mul_idem {a b : Fin (Multiset.card N - 1)}
    {s : StendhalTriple lam N} (ha : s.Adjacent a) (hb : s.Adjacent b) :
    crossSum Q lam a * crossSum Q lam b * idem Q lam s =
      cross Q lam a (s.swap b) ha * cross Q lam b s hb := by
  rw [mul_assoc, crossSum_mul_idem Q lam hb, ← idem_mul_cross Q lam b s hb, ← mul_assoc,
    crossSum_mul_idem Q lam (s := s.swap b) ha, idem_mul_cross]

/-- A sum of crossings times a sum of dots times the idempotent of a triple `s` is the corresponding
crossing of `s` times the corresponding dot of `s`. -/
theorem crossSum_mul_dotSum_mul_idem {a : Fin (Multiset.card N - 1)} (b : Fin (Multiset.card N))
    {s : StendhalTriple lam N} (h : s.Adjacent a) :
    crossSum Q lam a * dotSum Q lam b * idem Q lam s = cross Q lam a s h * dot Q lam b s := by
  rw [mul_assoc, dotSum_mul_idem, ← crossSum_mul_idem Q lam h, mul_assoc, idem_mul_dot]

/-- A sum of dots times a sum of crossings times the idempotent of a triple `s` is the corresponding
dot of `s.swap a` times the corresponding crossing of `s`. -/
theorem dotSum_mul_crossSum_mul_idem {a : Fin (Multiset.card N - 1)} (b : Fin (Multiset.card N))
    {s : StendhalTriple lam N} (h : s.Adjacent a) :
    dotSum Q lam b * crossSum Q lam a * idem Q lam s =
      dot Q lam b (s.swap a) * cross Q lam a s h := by
  rw [mul_assoc, crossSum_mul_idem Q lam h, ← dotSum_mul_idem Q lam b (s.swap a), mul_assoc,
    idem_mul_cross]

/-- On the idempotent of a triple whose strands `a` and `a + 1` are neighbours with equal labels,
the square of `crossSum Q lam a` vanishes. -/
theorem crossSum_sq_mul_idem_of_eq {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) (heq : s.seq (lo a) = s.seq (hi a)) :
    crossSum Q lam a * crossSum Q lam a * idem Q lam s = 0 := by
  rw [crossSum_mul_crossSum_mul_idem Q lam h h, cross_mul_cross_of_eq Q lam h heq]

/-- On the idempotent of a triple whose strands `a`, `a + 1` are neighbours with different labels,
the square of `crossSum Q lam a` is the polynomial `Q` of the two labels evaluated at the dots of
the two strands. -/
theorem crossSum_sq_mul_idem_of_ne {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    crossSum Q lam a * crossSum Q lam a * idem Q lam s =
      evalTwo (Q (s.seq (lo a)) (s.seq (hi a))) (idem Q lam s) (dotSum Q lam (lo a))
        (dotSum Q lam (hi a)) := by
  rw [crossSum_mul_crossSum_mul_idem Q lam h h, cross_mul_cross_of_ne Q lam h hne,
    ← KLRAlgebra.evalTwo_cut _ (idem_mul_idem Q lam s) (dotSum_mul_idem_comm Q lam _ s)
      (dotSum_mul_idem_comm Q lam _ s), dotSum_mul_idem, dotSum_mul_idem]

/-- The sums of the crossings of two disjoint pairs of neighbouring strands commute. -/
theorem crossSum_comm_far {a b : Fin (Multiset.card N - 1)} (h1 : a ≠ b) (h2 : hi a ≠ lo b)
    (h3 : hi b ≠ lo a) :
    crossSum Q lam a * crossSum Q lam b = crossSum Q lam b * crossSum Q lam a := by
  refine eq_of_mul_idem Q lam fun s => ?_
  by_cases ha : s.Adjacent a
  · by_cases hb : s.Adjacent b
    · rw [crossSum_mul_crossSum_mul_idem Q lam ha hb, crossSum_mul_crossSum_mul_idem Q lam hb ha,
        cross_mul_cross_far Q lam s ha hb h1 h2 h3]
    · rw [mul_assoc, crossSum_mul_idem_of_not Q lam hb, mul_zero, mul_assoc,
        crossSum_mul_idem Q lam ha, ← idem_mul_cross Q lam a s ha, ← mul_assoc,
        crossSum_mul_idem_of_not Q lam (s := s.swap a) hb, zero_mul]
  · rw [mul_assoc (crossSum Q lam b), crossSum_mul_idem_of_not Q lam ha, mul_zero]
    by_cases hb : s.Adjacent b
    · rw [mul_assoc, crossSum_mul_idem Q lam hb, ← idem_mul_cross Q lam b s hb, ← mul_assoc,
        crossSum_mul_idem_of_not Q lam (s := s.swap b) ha, zero_mul]
    · rw [mul_assoc, crossSum_mul_idem_of_not Q lam hb, mul_zero]

/-- The sum of the dots on a third strand commutes with the sum of the crossings of two
neighbouring strands. -/
theorem crossSum_mul_dotSum_far {a : Fin (Multiset.card N - 1)} {b : Fin (Multiset.card N)}
    (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    crossSum Q lam a * dotSum Q lam b = dotSum Q lam b * crossSum Q lam a := by
  refine eq_of_mul_idem Q lam fun s => ?_
  by_cases ha : s.Adjacent a
  · rw [crossSum_mul_dotSum_mul_idem Q lam b ha, dotSum_mul_crossSum_mul_idem Q lam b ha,
      cross_mul_dot_far Q lam s ha h1 h2]
  · rw [mul_assoc (dotSum Q lam b), crossSum_mul_idem_of_not Q lam ha, mul_zero, mul_assoc,
      dotSum_mul_idem, ← idem_mul_dot Q lam b s, ← mul_assoc, crossSum_mul_idem_of_not Q lam ha,
      zero_mul]

/-- On the idempotent of a triple whose strands `a`, `a + 1` are neighbours with different labels, a
dot on the strand `a` slides through the crossing to the strand `a + 1`. -/
theorem crossSum_mul_dotSum_lo_of_ne {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    crossSum Q lam a * dotSum Q lam (lo a) * idem Q lam s =
      dotSum Q lam (hi a) * crossSum Q lam a * idem Q lam s := by
  rw [crossSum_mul_dotSum_mul_idem Q lam _ h, dotSum_mul_crossSum_mul_idem Q lam _ h,
    cross_mul_dot_lo_of_ne Q lam h hne]

/-- On the idempotent of a triple whose strands `a`, `a + 1` are neighbours with different labels, a
dot on the strand `a + 1` slides through the crossing to the strand `a`. -/
theorem crossSum_mul_dotSum_hi_of_ne {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    crossSum Q lam a * dotSum Q lam (hi a) * idem Q lam s =
      dotSum Q lam (lo a) * crossSum Q lam a * idem Q lam s := by
  rw [crossSum_mul_dotSum_mul_idem Q lam _ h, dotSum_mul_crossSum_mul_idem Q lam _ h,
    cross_mul_dot_hi_of_ne Q lam h hne]

/-- On the idempotent of a triple `s` whose strands `a`, `a + 1` are neighbours with equal labels,
the crossing times the dot on the strand `a` is the dot on the strand `a + 1` times the crossing,
plus the idempotent of `s`. -/
theorem crossSum_mul_dotSum_lo_of_eq {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) (heq : s.seq (lo a) = s.seq (hi a)) :
    crossSum Q lam a * dotSum Q lam (lo a) * idem Q lam s =
      dotSum Q lam (hi a) * crossSum Q lam a * idem Q lam s + idem Q lam s := by
  rw [crossSum_mul_dotSum_mul_idem Q lam _ h, dotSum_mul_crossSum_mul_idem Q lam _ h,
    cross_mul_dot_lo_of_eq Q lam h heq, StendhalTriple.swap_eq_self heq]

/-- On the idempotent of a triple `s` whose strands `a`, `a + 1` are neighbours with equal labels,
the crossing times the dot on the strand `a + 1`, plus the idempotent of `s`, is the dot on the
strand `a` times the crossing. -/
theorem crossSum_mul_dotSum_hi_of_eq {a : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (h : s.Adjacent a) (heq : s.seq (lo a) = s.seq (hi a)) :
    crossSum Q lam a * dotSum Q lam (hi a) * idem Q lam s + idem Q lam s =
      dotSum Q lam (lo a) * crossSum Q lam a * idem Q lam s := by
  rw [crossSum_mul_dotSum_mul_idem Q lam _ h, dotSum_mul_crossSum_mul_idem Q lam _ h,
    cross_mul_dot_hi_of_eq Q lam h heq, StendhalTriple.swap_eq_self heq]

/-- A product of three sums of crossings times the idempotent of a triple `s` is the product of the
three corresponding crossings, of `(s.swap c).swap b`, of `s.swap c` and of `s`. -/
theorem crossSum_mul_crossSum_mul_crossSum_mul_idem {a b c : Fin (Multiset.card N - 1)}
    {s : StendhalTriple lam N} (ha : s.Adjacent a) (hb : s.Adjacent b) (hc : s.Adjacent c) :
    crossSum Q lam a * crossSum Q lam b * crossSum Q lam c * idem Q lam s =
      cross Q lam a ((s.swap c).swap b) ha * cross Q lam b (s.swap c) hb * cross Q lam c s hc := by
  rw [mul_assoc, crossSum_mul_idem Q lam hc, ← idem_mul_cross Q lam c s hc, ← mul_assoc,
    crossSum_mul_crossSum_mul_idem Q lam (s := s.swap c) ha hb, idem_mul_cross]

/-- The braid relation for the sums of crossings of the strands `a, a + 1` and `a + 1, a + 2` on the
idempotent of a triple in which these strands are neighbours, unless the first and the third label
are equal and differ from the second. -/
theorem crossSum_braid {a b : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (ha : s.Adjacent a) (hb : s.Adjacent b) (hab : hi a = lo b)
    (h : ¬ (s.seq (lo a) = s.seq (hi b) ∧ s.seq (lo a) ≠ s.seq (hi a))) :
    crossSum Q lam a * crossSum Q lam b * crossSum Q lam a * idem Q lam s =
      crossSum Q lam b * crossSum Q lam a * crossSum Q lam b * idem Q lam s := by
  rw [crossSum_mul_crossSum_mul_crossSum_mul_idem Q lam ha hb ha,
    crossSum_mul_crossSum_mul_crossSum_mul_idem Q lam hb ha hb, braid Q lam s ha hb hab h]

/-- The braid relation for the sums of crossings on the idempotent of a triple in which the three
strands are neighbours and the first and third labels are equal and differ from the second: the two
sides differ by the divided difference `divDiff` of the polynomial `Q` of the labels at the dots of
the three strands. -/
theorem crossSum_braid_of_eq {a b : Fin (Multiset.card N - 1)} {s : StendhalTriple lam N}
    (ha : s.Adjacent a) (hb : s.Adjacent b) (hab : hi a = lo b)
    (h1 : s.seq (lo a) = s.seq (hi b)) (h2 : s.seq (lo a) ≠ s.seq (hi a)) :
    crossSum Q lam a * crossSum Q lam b * crossSum Q lam a * idem Q lam s =
      crossSum Q lam b * crossSum Q lam a * crossSum Q lam b * idem Q lam s +
        divDiff (Q (s.seq (lo a)) (s.seq (hi a))) (idem Q lam s) (dotSum Q lam (lo a))
          (dotSum Q lam (hi a)) (dotSum Q lam (hi b)) := by
  rw [crossSum_mul_crossSum_mul_crossSum_mul_idem Q lam ha hb ha,
    crossSum_mul_crossSum_mul_crossSum_mul_idem Q lam hb ha hb, braid_of_eq Q lam ha hb hab h1 h2,
    ← KLRAlgebra.divDiff_cut _ (idem_mul_idem Q lam s) (dotSum_mul_idem_comm Q lam _ s)
      (dotSum_mul_idem_comm Q lam _ s) (dotSum_mul_idem_comm Q lam _ s),
    dotSum_mul_idem, dotSum_mul_idem, dotSum_mul_idem]

/-- The product of two sums of idempotents of triples is the sum over the common triples. -/
theorem sum_idem_mul_sum_idem [DecidableEq (StendhalTriple lam N)]
    (A B : Finset (StendhalTriple lam N)) :
    (∑ s ∈ A, idem Q lam s) * ∑ s ∈ B, idem Q lam s = ∑ s ∈ A ∩ B, idem Q lam s := by
  rw [finsetSum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not A (· ∈ B), Finset.filter_mem_eq_inter]
  have h2 : ∑ s ∈ A.filter (fun s => s ∉ B), idem Q lam s * ∑ t ∈ B, idem Q lam t = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [mul_finsetSum]
    refine Finset.sum_eq_zero fun t ht => idem_mul_idem_of_ne Q lam fun e => ?_
    exact (Finset.mem_filter.1 hs).2 (e ▸ ht)
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [mul_finsetSum]
  rw [Finset.sum_eq_single s]
  · exact idem_mul_idem Q lam s
  · intro t _ ht; exact idem_mul_idem_of_ne Q lam ht.symm
  · intro h; exact absurd (Finset.mem_inter.1 hs).2 h

/-! ### A block of black strands -/

section Block

variable {ν : Multiset I}

/-- The position among the black strands `N` of the `a`-th strand of the block of `|ν|` strands
that starts at `p`. -/
def blockPos (p : ℕ) (hp : p + Multiset.card ν ≤ Multiset.card N) (a : Fin (Multiset.card ν)) :
    Fin (Multiset.card N) :=
  ⟨p + a, by have := a.isLt; omega⟩

/-- The `a`-th pair of neighbouring strands of the block that starts at `p`, as a pair of
neighbouring black strands of `N`. -/
def blockPair (p : ℕ) (hp : p + Multiset.card ν ≤ Multiset.card N)
    (a : Fin (Multiset.card ν - 1)) : Fin (Multiset.card N - 1) :=
  ⟨p + a, by have := a.isLt; omega⟩

/-- The positions of the strands of a block are pairwise distinct. -/
theorem blockPos_injective (p : ℕ) (hp : p + Multiset.card ν ≤ Multiset.card N) :
    Function.Injective (blockPos p hp) := fun a b h =>
  Fin.ext (by simpa [blockPos] using congrArg Fin.val h)

/-- The first strand of the pair `blockPair p hp a` is the position in the block of the first strand
of the pair `a`. -/
theorem lo_blockPair (p : ℕ) (hp : p + Multiset.card ν ≤ Multiset.card N)
    (a : Fin (Multiset.card ν - 1)) : lo (blockPair p hp a) = blockPos p hp (lo a) := rfl

/-- The second strand of the pair `blockPair p hp a` is the position in the block of the second
strand of the pair `a`. -/
theorem hi_blockPair (p : ℕ) (hp : p + Multiset.card ν ≤ Multiset.card N)
    (a : Fin (Multiset.card ν - 1)) : hi (blockPair p hp a) = blockPos p hp (hi a) :=
  Fin.ext (by simp [hi, blockPos, blockPair, add_assoc])

/-- The exchange of two neighbouring strands of a block permutes the labels of the block of a
sequence: their content does not change. -/
theorem map_blockPos_swap_self (i : Seq N) (p : ℕ) (hp : p + Multiset.card ν ≤ Multiset.card N)
    (a : Fin (Multiset.card ν - 1)) :
    (univ : Finset (Fin (Multiset.card ν))).val.map
        (fun b => i.swap (blockPair p hp a) (blockPos p hp b)) =
      (univ : Finset (Fin (Multiset.card ν))).val.map (fun b => i (blockPos p hp b)) := by
  have h : (fun b => i.swap (blockPair p hp a) (blockPos p hp b)) =
      (fun b => i (blockPos p hp b)) ∘ Equiv.swap (lo a) (hi a) := by
    funext b
    rw [Seq.swap_apply, lo_blockPair, hi_blockPair, (blockPos_injective p hp).swap_apply]
    rfl
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- `IsBlock lam ν S p`: in every triple of the finite set `S` the black strands
`p, …, p + |ν| - 1` form a block with labels of content `ν`. The block lies among the black
strands, no red strand stands between two neighbouring strands of the block, the set `S` is
closed under the exchange of the labels of two neighbouring strands of the block, and the
labels of the block are those of `ν`, each as often as it occurs in `ν`. -/
def IsBlock (lam : Fin l → I → ℕ) (ν : Multiset I) (S : Finset (StendhalTriple lam N))
    (p : ℕ) : Prop :=
  ∃ hp : p + Multiset.card ν ≤ Multiset.card N,
    (∀ s ∈ S, ∀ a : Fin (Multiset.card ν - 1), s.Adjacent (blockPair p hp a)) ∧
    (∀ s ∈ S, ∀ a : Fin (Multiset.card ν - 1), s.swap (blockPair p hp a) ∈ S) ∧
    ∀ s ∈ S,
      (univ : Finset (Fin (Multiset.card ν))).val.map (fun a => s.seq (blockPos p hp a)) = ν

variable {lam}

/-- A block lies among the black strands. -/
theorem IsBlock.le {S : Finset (StendhalTriple lam N)} {p : ℕ} (h : IsBlock lam ν S p) :
    p + Multiset.card ν ≤ Multiset.card N :=
  let ⟨hp, _⟩ := h
  hp

/-- No red strand stands between two neighbouring strands of a block. -/
theorem IsBlock.adjacent {S : Finset (StendhalTriple lam N)} {p : ℕ} (h : IsBlock lam ν S p) :
    ∀ s ∈ S, ∀ a : Fin (Multiset.card ν - 1), s.Adjacent (blockPair p h.le a) :=
  let ⟨_, h1, _⟩ := h
  h1

/-- The set of triples is closed under the exchange of two neighbouring strands of a block. -/
theorem IsBlock.swap_mem {S : Finset (StendhalTriple lam N)} {p : ℕ} (h : IsBlock lam ν S p) :
    ∀ s ∈ S, ∀ a : Fin (Multiset.card ν - 1), s.swap (blockPair p h.le a) ∈ S :=
  let ⟨_, _, h2, _⟩ := h
  h2

/-- The labels of a block have content `ν`. -/
theorem IsBlock.content {S : Finset (StendhalTriple lam N)} {p : ℕ} (h : IsBlock lam ν S p) :
    ∀ s ∈ S,
      (univ : Finset (Fin (Multiset.card ν))).val.map (fun a => s.seq (blockPos p h.le a)) = ν :=
  let ⟨_, _, _, h3⟩ := h
  h3

open Classical in
/-- The triples of `S` in which the strands of the block that starts at `p` have the labels
`i`. -/
noncomputable def blockTriples (S : Finset (StendhalTriple lam N)) (p : ℕ)
    (hp : p + Multiset.card ν ≤ Multiset.card N) (i : Seq ν) : Finset (StendhalTriple lam N) :=
  S.filter fun s => ∀ a, s.seq (blockPos p hp a) = i a

variable {S : Finset (StendhalTriple lam N)} {p : ℕ}

/-- A triple lies in `blockTriples S p hp i` exactly when it lies in `S` and its strands in the
block carry the labels `i`. -/
theorem mem_blockTriples {hp : p + Multiset.card ν ≤ Multiset.card N} {i : Seq ν}
    {s : StendhalTriple lam N} :
    s ∈ blockTriples S p hp i ↔ s ∈ S ∧ ∀ a, s.seq (blockPos p hp a) = i a := by
  classical
  exact Finset.mem_filter

/-- A triple of `blockTriples S p hp i` lies in `S`. -/
theorem mem_of_mem_blockTriples {hp : p + Multiset.card ν ≤ Multiset.card N} {i : Seq ν}
    {s : StendhalTriple lam N} (hs : s ∈ blockTriples S p hp i) : s ∈ S :=
  (mem_blockTriples.1 hs).1

/-- The labels of the block of a triple of `S`, as a sequence of content `ν`. -/
def IsBlock.seq (h : IsBlock lam ν S p) {s : StendhalTriple lam N} (hs : s ∈ S) : Seq ν :=
  ⟨fun a => s.seq (blockPos p h.le a), h.content s hs⟩

/-- For a block, every triple of `S` lies in the set `blockTriples` of the label sequence of its own
block. -/
theorem IsBlock.mem_blockTriples_seq (h : IsBlock lam ν S p) {s : StendhalTriple lam N}
    (hs : s ∈ S) : s ∈ blockTriples S p h.le (h.seq hs) :=
  mem_blockTriples.2 ⟨hs, fun _ => rfl⟩

/-- The strands of the block of a triple of `S` carry labels of `ν`. -/
theorem IsBlock.seq_blockPos_mem (h : IsBlock lam ν S p) {s : StendhalTriple lam N} (hs : s ∈ S)
    (a : Fin (Multiset.card ν)) : s.seq (blockPos p h.le a) ∈ ν :=
  (h.seq hs).mem a

/-- For a block, exchanging two neighbouring strands of the block in a triple with block labels `i`
gives a triple with block labels `i.swap a`. -/
theorem IsBlock.swap_mem_blockTriples (h : IsBlock lam ν S p) {i : Seq ν}
    {s : StendhalTriple lam N} (hs : s ∈ blockTriples S p h.le i)
    (a : Fin (Multiset.card ν - 1)) :
    s.swap (blockPair p h.le a) ∈ blockTriples S p h.le (i.swap a) := by
  rw [mem_blockTriples] at hs ⊢
  refine ⟨h.swap_mem s hs.1 a, fun b => ?_⟩
  rw [StendhalTriple.swap_seq, Seq.swap_apply, lo_blockPair, hi_blockPair,
    (blockPos_injective p h.le).swap_apply, hs.2, Seq.swap_apply]

/-- The images in `T̃^λ` of the generators of `R(ν)` drawn on the block that starts at `p`:
the idempotent of a sequence `i` goes to the sum of the idempotents of the triples of `S`
whose block has the labels `i`, and a dot or a crossing on `1_i` goes to the sum over these
triples of the dot on the same strand of the block, or of the crossing of the same two
strands of the block. -/
noncomputable def blockGen (h : IsBlock lam ν S p) : KLRAlgebra.Gen ν → StendhalAlgebra Q lam N
  | Sum3.in₀ i => ∑ s ∈ blockTriples S p h.le i, idem Q lam s
  | Sum3.in₁ (a, i) => ∑ s ∈ blockTriples S p h.le i, dot Q lam (blockPos p h.le a) s
  | Sum3.in₂ (a, i) => ∑ s ∈ (blockTriples S p h.le i).attach,
      cross Q lam (blockPair p h.le a) s.1 (h.adjacent s.1 (mem_of_mem_blockTriples s.2) a)

/-- The map `blockGen` is `KLRAlgebra.genMap` for the sums of idempotents over `blockTriples`, the
sums of dots on the strands of the block and the sums of crossings of its neighbouring strands. -/
theorem blockGen_eq (h : IsBlock lam ν S p) : blockGen Q h =
    KLRAlgebra.genMap (fun i => ∑ s ∈ blockTriples S p h.le i, idem Q lam s)
      (fun a => dotSum Q lam (blockPos p h.le a))
      (fun a => crossSum Q lam (blockPair p h.le a)) := by
  funext y
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · rfl
  · simp only [blockGen, KLRAlgebra.genMap, mul_finsetSum, dotSum_mul_idem]
  · simp only [blockGen, KLRAlgebra.genMap, mul_finsetSum]
    rw [← Finset.sum_attach (blockTriples S p h.le i)
      (fun s => crossSum Q lam (blockPair p h.le a) * idem Q lam s)]
    exact Finset.sum_congr rfl fun s _ => (crossSum_mul_idem Q lam _).symm

/-- The sum of the idempotents of the triples in a finite set is an idempotent. -/
theorem sum_idem_mul_self (S : Finset (StendhalTriple lam N)) :
    (∑ s ∈ S, idem Q lam s) * ∑ s ∈ S, idem Q lam s = ∑ s ∈ S, idem Q lam s := by
  classical
  rw [sum_idem_mul_sum_idem, Finset.inter_self]

/-- The sum of the idempotents of the triples with block labels `i` is an idempotent. -/
theorem blockIdem_mul_self (hp : p + Multiset.card ν ≤ Multiset.card N) (i : Seq ν) :
    (∑ s ∈ blockTriples S p hp i, idem Q lam s) * ∑ s ∈ blockTriples S p hp i, idem Q lam s =
      ∑ s ∈ blockTriples S p hp i, idem Q lam s :=
  sum_idem_mul_self Q _

/-- The sums of the idempotents of the triples with block labels `i` and with block labels `j` are
orthogonal for `i ≠ j`. -/
theorem blockIdem_mul_of_ne (hp : p + Multiset.card ν ≤ Multiset.card N) (i j : Seq ν)
    (hij : i ≠ j) :
    (∑ s ∈ blockTriples S p hp i, idem Q lam s) * ∑ s ∈ blockTriples S p hp j, idem Q lam s =
      0 := by
  classical
  rw [sum_idem_mul_sum_idem]
  refine Finset.sum_eq_zero fun s hs => absurd (Seq.ext fun a => ?_) hij
  rw [Finset.mem_inter, mem_blockTriples, mem_blockTriples] at hs
  rw [← hs.1.2 a, ← hs.2.2 a]

/-- For a block, the sums of the idempotents of the triples with block labels `i`, added over all
label sequences `i`, give the sum of the idempotents of the triples in `S`. -/
theorem sum_blockIdem (h : IsBlock lam ν S p) :
    ∑ i : Seq ν, ∑ s ∈ blockTriples S p h.le i, idem Q lam s = ∑ s ∈ S, idem Q lam s := by
  classical
  have key : ∀ i : Seq ν, ∑ s ∈ blockTriples S p h.le i, idem Q lam s =
      ∑ s ∈ S, if (∀ a, s.seq (blockPos p h.le a) = i a) then idem Q lam s else 0 := fun i => by
    rw [blockTriples, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_eq_single (h.seq hs)]
  · exact if_pos fun _ => rfl
  · intro i _ hi
    rw [if_neg]
    intro e
    exact hi (Seq.ext fun a => (e a).symm)
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The sum `dotSum Q lam a` commutes with the sum of the idempotents of the triples in any finite
set. -/
theorem dotSum_mul_sum_idem_comm (a : Fin (Multiset.card N)) (A : Finset (StendhalTriple lam N)) :
    dotSum Q lam a * ∑ s ∈ A, idem Q lam s = (∑ s ∈ A, idem Q lam s) * dotSum Q lam a := by
  rw [mul_finsetSum, finsetSum_mul]
  exact Finset.sum_congr rfl fun s _ => dotSum_mul_idem_comm Q lam _ s

/-- For a block, a sum of crossings of two neighbouring strands of the block moves past the block
idempotent of the labels `i`, which becomes that of the labels `i.swap a`. -/
theorem crossSum_mul_blockIdem_comm (h : IsBlock lam ν S p) (a : Fin (Multiset.card ν - 1))
    (i : Seq ν) :
    crossSum Q lam (blockPair p h.le a) * ∑ s ∈ blockTriples S p h.le i, idem Q lam s =
      (∑ s ∈ blockTriples S p h.le (i.swap a), idem Q lam s) *
        crossSum Q lam (blockPair p h.le a) := by
  rw [mul_finsetSum, finsetSum_mul]
  refine Finset.sum_nbij' (fun s => s.swap (blockPair p h.le a))
    (fun s => s.swap (blockPair p h.le a)) (fun s hs => h.swap_mem_blockTriples hs a)
    (fun s hs => ?_) (fun s _ => StendhalTriple.swap_swap _ s)
    (fun s _ => StendhalTriple.swap_swap _ s)
    (fun s hs => crossSum_mul_idem_comm Q lam (h.adjacent s (mem_of_mem_blockTriples hs) a))
  have := h.swap_mem_blockTriples hs a
  rwa [Seq.swap_swap] at this

/-- The images of the generators of `R(ν)` on a block satisfy the defining relations of `R(ν)`,
after multiplication by the sum of the idempotents of the triples in `S`. -/
theorem blockGen_rel (h : IsBlock lam ν S p) ⦃x y : FreeAlgebra k (KLRAlgebra.Gen ν)⦄
    (hxy : KLRAlgebra.Rel Q ν x y) :
    FreeAlgebra.lift k (blockGen Q h) x * ∑ s ∈ S, idem Q lam s =
      FreeAlgebra.lift k (blockGen Q h) y * ∑ s ∈ S, idem Q lam s := by
  have adj : ∀ {i : Seq ν} {s : StendhalTriple lam N}, s ∈ blockTriples S p h.le i →
      ∀ a, s.Adjacent (blockPair p h.le a) :=
    fun hs a => h.adjacent _ (mem_of_mem_blockTriples hs) a
  have clo : ∀ {i : Seq ν} {s : StendhalTriple lam N}, s ∈ blockTriples S p h.le i →
      ∀ a, s.seq (lo (blockPair p h.le a)) = i (lo a) :=
    fun hs a => (mem_blockTriples.1 hs).2 (lo a)
  have chi : ∀ {i : Seq ν} {s : StendhalTriple lam N}, s ∈ blockTriples S p h.le i →
      ∀ a, s.seq (hi (blockPair p h.le a)) = i (hi a) := fun hs a => by
    rw [hi_blockPair]; exact (mem_blockTriples.1 hs).2 (hi a)
  have succ : ∀ a b : Fin (Multiset.card ν - 1), b.1 = a.1 + 1 →
      hi (blockPair p h.le a) = lo (blockPair p h.le b) := fun a b hab =>
    Fin.ext (by simp only [hi, lo, blockPair]; omega)
  rw [blockGen_eq]
  refine KLRAlgebra.genMap_rel Q _ _ _ _ (blockIdem_mul_self Q h.le) (blockIdem_mul_of_ne Q h.le)
    (sum_blockIdem Q h) (fun a i => dotSum_mul_sum_idem_comm Q _ _)
    (crossSum_mul_blockIdem_comm Q h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hxy
  · intro a b i
    rw [dotSum_comm]
  · intro a i hi
    rw [mul_finsetSum]
    exact Finset.sum_eq_zero fun s hs =>
      crossSum_sq_mul_idem_of_eq Q lam (adj hs a) (by rw [clo hs, chi hs]; exact hi)
  · intro a i hi
    rw [mul_finsetSum, KLRAlgebra.evalTwo_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := crossSum_sq_mul_idem_of_ne Q lam (adj hs a) (by rw [clo hs, chi hs]; exact hi)
    rw [clo hs, chi hs, lo_blockPair, hi_blockPair] at this
    exact this
  · intro a b i hab
    rw [crossSum_comm_far Q lam
      (fun e => by have := congrArg Fin.val e; simp only [blockPair] at this; omega)
      (fun e => by have := congrArg Fin.val e; simp only [blockPair, lo, hi] at this; omega)
      (fun e => by have := congrArg Fin.val e; simp only [blockPair, lo, hi] at this; omega)]
  · intro a b i h1 h2
    rw [crossSum_mul_dotSum_far Q lam
      (by rw [lo_blockPair]; exact fun e => h1 (blockPos_injective _ _ e))
      (by rw [hi_blockPair]; exact fun e => h2 (blockPos_injective _ _ e))]
  · intro a i hi
    simp only [mul_finsetSum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := crossSum_mul_dotSum_lo_of_ne Q lam (adj hs a) (by rw [clo hs, chi hs]; exact hi)
    rw [lo_blockPair, hi_blockPair] at this
    exact this
  · intro a i hi
    simp only [mul_finsetSum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := crossSum_mul_dotSum_hi_of_ne Q lam (adj hs a) (by rw [clo hs, chi hs]; exact hi)
    rw [lo_blockPair, hi_blockPair] at this
    exact this
  · intro a i hi
    simp only [mul_finsetSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := crossSum_mul_dotSum_lo_of_eq Q lam (adj hs a) (by rw [clo hs, chi hs]; exact hi)
    rw [lo_blockPair, hi_blockPair] at this
    exact this
  · intro a i hi
    simp only [mul_finsetSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := crossSum_mul_dotSum_hi_of_eq Q lam (adj hs a) (by rw [clo hs, chi hs]; exact hi)
    rw [lo_blockPair, hi_blockPair] at this
    exact this
  · intro a b i hab hn
    simp only [mul_finsetSum]
    refine Finset.sum_congr rfl fun s hs =>
      crossSum_braid Q lam (adj hs a) (adj hs b) (succ a b hab) ?_
    rw [clo hs, chi hs, chi hs]; exact hn
  · intro a b i hab h1 h2
    rw [mul_finsetSum, mul_finsetSum, KLRAlgebra.divDiff_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := crossSum_braid_of_eq Q lam (adj hs a) (adj hs b) (succ a b hab)
      (by rw [clo hs, chi hs]; exact h1) (by rw [clo hs, chi hs]; exact h2)
    rw [clo hs, chi hs, lo_blockPair, hi_blockPair, hi_blockPair] at this
    exact this

/-- For a block, the image `blockGen Q h y` of a generator commutes with the sum of the idempotents
of the triples in `S`. -/
theorem blockGen_comm (h : IsBlock lam ν S p) (y : KLRAlgebra.Gen ν) :
    blockGen Q h y * ∑ s ∈ S, idem Q lam s = (∑ s ∈ S, idem Q lam s) * blockGen Q h y := by
  rw [blockGen_eq]
  exact KLRAlgebra.genMap_comm _ _ _ _ (blockIdem_mul_self Q h.le) (blockIdem_mul_of_ne Q h.le)
    (sum_blockIdem Q h) (fun a i => dotSum_mul_sum_idem_comm Q _ _)
    (crossSum_mul_blockIdem_comm Q h) y

/-- For a block, the image `blockGen Q h y` of a generator is fixed by multiplication on the right
with the sum of the idempotents of the triples in `S`. -/
theorem blockGen_mul_sum (h : IsBlock lam ν S p) (y : KLRAlgebra.Gen ν) :
    blockGen Q h y * ∑ s ∈ S, idem Q lam s = blockGen Q h y := by
  rw [blockGen_eq, ← sum_blockIdem Q h]
  exact KLRAlgebra.genMap_mul_sum _ _ _ (blockIdem_mul_self Q h.le) (blockIdem_mul_of_ne Q h.le) y

/-- The multiplicative linear map `R(ν) → T̃^λ` that draws a diagram of `R(ν)` on the block of
black strands that starts at `p` in each triple of `S`, all other strands being vertical. It
sends the unit to the sum of the idempotents of the triples in `S`. -/
noncomputable def blockHom (h : IsBlock lam ν S p) :
    KLRAlgebra Q ν →ₙₐ[k] StendhalAlgebra Q lam N :=
  KLRAlgebra.liftCut Q (blockGen Q h) (∑ s ∈ S, idem Q lam s) (sum_idem_mul_self Q S)
    (blockGen_comm Q h) (blockGen_rel Q h)

/-- The map `blockHom Q h` sends the unit to the sum of the idempotents of the triples in `S`. -/
theorem blockHom_one (h : IsBlock lam ν S p) : blockHom Q h 1 = ∑ s ∈ S, idem Q lam s :=
  KLRAlgebra.liftCut_one Q _ _ _ _ _

/-- The map `blockHom Q h` sends the idempotent of a label sequence `i` to the sum of the
idempotents of the triples of `S` with block labels `i`. -/
theorem blockHom_idem (h : IsBlock lam ν S p) (i : Seq ν) :
    blockHom Q h (KLRAlgebra.idem Q i) = ∑ s ∈ blockTriples S p h.le i, idem Q lam s :=
  (KLRAlgebra.liftCut_idem Q _ _ _ _ _ i).trans (blockGen_mul_sum Q h _)

/-- The map `blockHom Q h` sends a dot on the strand `a` of `1_i` to the sum, over the triples of
`S` with block labels `i`, of the dots on the `a`-th strand of the block. -/
theorem blockHom_dot (h : IsBlock lam ν S p) (a : Fin (Multiset.card ν)) (i : Seq ν) :
    blockHom Q h (KLRAlgebra.dot Q a i) =
      ∑ s ∈ blockTriples S p h.le i, dot Q lam (blockPos p h.le a) s :=
  (KLRAlgebra.liftCut_dot Q _ _ _ _ _ a i).trans (blockGen_mul_sum Q h _)

/-- The map `blockHom Q h` sends a crossing of `1_i` to the sum, over the triples of `S` with block
labels `i`, of the crossings of the same two strands of the block. -/
theorem blockHom_cross (h : IsBlock lam ν S p) (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    blockHom Q h (KLRAlgebra.cross Q a i) = ∑ s ∈ (blockTriples S p h.le i).attach,
      cross Q lam (blockPair p h.le a) s.1 (h.adjacent s.1 (mem_of_mem_blockTriples s.2) a) :=
  (KLRAlgebra.liftCut_cross Q _ _ _ _ _ a i).trans (blockGen_mul_sum Q h _)

/-! ### Two disjoint blocks -/

section Disjoint

variable {ν' : Multiset I} {p' : ℕ}

/-- For two disjoint blocks, a strand of the first block is not the first strand of a pair of
neighbouring strands of the second block. -/
theorem blockPos_ne_lo_blockPair (hp : p + Multiset.card ν ≤ Multiset.card N)
    (hp' : p' + Multiset.card ν' ≤ Multiset.card N)
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν' - 1)) : blockPos p hp a ≠ lo (blockPair p' hp' b) := fun e => by
  have e' := congrArg Fin.val e
  have ha := a.isLt
  have hb := b.isLt
  simp only [blockPos, blockPair, lo] at e'
  omega

/-- For two disjoint blocks, a strand of the first block is not the second strand of a pair of
neighbouring strands of the second block. -/
theorem blockPos_ne_hi_blockPair (hp : p + Multiset.card ν ≤ Multiset.card N)
    (hp' : p' + Multiset.card ν' ≤ Multiset.card N)
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν' - 1)) : blockPos p hp a ≠ hi (blockPair p' hp' b) := fun e => by
  have e' := congrArg Fin.val e
  have ha := a.isLt
  have hb := b.isLt
  simp only [blockPos, blockPair, hi] at e'
  omega

/-- For two disjoint blocks, a pair of neighbouring strands of the first block and one of the second
block are different and share no strand. -/
theorem blockPair_far (hp : p + Multiset.card ν ≤ Multiset.card N)
    (hp' : p' + Multiset.card ν' ≤ Multiset.card N)
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (a : Fin (Multiset.card ν - 1))
    (b : Fin (Multiset.card ν' - 1)) :
    blockPair p hp a ≠ blockPair p' hp' b ∧ hi (blockPair p hp a) ≠ lo (blockPair p' hp' b) ∧
      hi (blockPair p' hp' b) ≠ lo (blockPair p hp a) := by
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · have e' := congrArg Fin.val e
    simp only [blockPair, lo, hi] at e'
    omega

/-- The exchange of two neighbouring strands of one block does not change the labels on a
disjoint block of a sequence. -/
theorem swap_blockPair_apply_blockPos (i : Seq N) (hp : p + Multiset.card ν ≤ Multiset.card N)
    (hp' : p' + Multiset.card ν' ≤ Multiset.card N)
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν' - 1)) :
    i.swap (blockPair p' hp' b) (blockPos p hp a) = i (blockPos p hp a) :=
  Seq.swap_apply_of_ne _ (blockPos_ne_lo_blockPair hp hp' hd a b)
    (blockPos_ne_hi_blockPair hp hp' hd a b)

/-- The exchange of two neighbouring strands of one block does not change the labels of a
disjoint block. -/
theorem IsBlock.swap_mem_blockTriples_of_disjoint (h : IsBlock lam ν S p)
    (h' : IsBlock lam ν' S p') (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p)
    {i : Seq ν} {s : StendhalTriple lam N} (hs : s ∈ blockTriples S p h.le i)
    (b : Fin (Multiset.card ν' - 1)) :
    s.swap (blockPair p' h'.le b) ∈ blockTriples S p h.le i := by
  rw [mem_blockTriples] at hs ⊢
  refine ⟨h'.swap_mem s hs.1 b, fun a => ?_⟩
  rw [StendhalTriple.swap_seq, Seq.swap_apply_of_ne _ (blockPos_ne_lo_blockPair h.le h'.le hd a b)
    (blockPos_ne_hi_blockPair h.le h'.le hd a b), hs.2]

/-- For two disjoint blocks of the same set `S`, a sum of crossings of two neighbouring strands of
one block commutes with every block idempotent of the other block. -/
theorem commute_crossSum_blockIdem (h : IsBlock lam ν S p) (h' : IsBlock lam ν' S p')
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (b : Fin (Multiset.card ν' - 1))
    (i : Seq ν) :
    Commute (crossSum Q lam (blockPair p' h'.le b))
      (∑ s ∈ blockTriples S p h.le i, idem Q lam s) := by
  change crossSum Q lam _ * _ = _ * crossSum Q lam _
  rw [mul_finsetSum, finsetSum_mul]
  exact Finset.sum_nbij' (fun s => s.swap (blockPair p' h'.le b))
    (fun s => s.swap (blockPair p' h'.le b))
    (fun s hs => h.swap_mem_blockTriples_of_disjoint h' hd hs b)
    (fun s hs => h.swap_mem_blockTriples_of_disjoint h' hd hs b)
    (fun s _ => StendhalTriple.swap_swap _ s) (fun s _ => StendhalTriple.swap_swap _ s)
    (fun s hs => crossSum_mul_idem_comm Q lam (h'.adjacent s (mem_of_mem_blockTriples hs) b))

/-- The images of the generators on two disjoint blocks commute. -/
theorem blockGen_commute (h : IsBlock lam ν S p) (h' : IsBlock lam ν' S p')
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (y : KLRAlgebra.Gen ν)
    (z : KLRAlgebra.Gen ν') : Commute (blockGen Q h y) (blockGen Q h' z) := by
  classical
  have hd' : p' + Multiset.card ν' ≤ p ∨ p + Multiset.card ν ≤ p' := hd.symm
  have hEE : ∀ (i : Seq ν) (j : Seq ν'),
      Commute (∑ s ∈ blockTriples S p h.le i, idem Q lam s)
        (∑ s ∈ blockTriples S p' h'.le j, idem Q lam s) := fun i j => by
    change _ * _ = _ * _
    rw [sum_idem_mul_sum_idem, sum_idem_mul_sum_idem, Finset.inter_comm]
  have hXE : ∀ (a : Fin (Multiset.card ν)) (j : Seq ν'),
      Commute (dotSum Q lam (blockPos p h.le a))
        (∑ s ∈ blockTriples S p' h'.le j, idem Q lam s) :=
    fun a j => dotSum_mul_sum_idem_comm Q _ _
  have hEX : ∀ (i : Seq ν) (b : Fin (Multiset.card ν')),
      Commute (∑ s ∈ blockTriples S p h.le i, idem Q lam s)
        (dotSum Q lam (blockPos p' h'.le b)) :=
    fun i b => (dotSum_mul_sum_idem_comm Q _ _).symm
  have hXX : ∀ (a : Fin (Multiset.card ν)) (b : Fin (Multiset.card ν')),
      Commute (dotSum Q lam (blockPos p h.le a)) (dotSum Q lam (blockPos p' h'.le b)) :=
    fun a b => dotSum_comm Q lam _ _
  have hET : ∀ (i : Seq ν) (b : Fin (Multiset.card ν' - 1)),
      Commute (∑ s ∈ blockTriples S p h.le i, idem Q lam s)
        (crossSum Q lam (blockPair p' h'.le b)) :=
    fun i b => (commute_crossSum_blockIdem Q h h' hd b i).symm
  have hTE : ∀ (a : Fin (Multiset.card ν - 1)) (j : Seq ν'),
      Commute (crossSum Q lam (blockPair p h.le a))
        (∑ s ∈ blockTriples S p' h'.le j, idem Q lam s) :=
    fun a j => commute_crossSum_blockIdem Q h' h hd' a j
  have hXT : ∀ (a : Fin (Multiset.card ν)) (b : Fin (Multiset.card ν' - 1)),
      Commute (dotSum Q lam (blockPos p h.le a)) (crossSum Q lam (blockPair p' h'.le b)) :=
    fun a b => (crossSum_mul_dotSum_far Q lam (blockPos_ne_lo_blockPair h.le h'.le hd a b)
      (blockPos_ne_hi_blockPair h.le h'.le hd a b)).symm
  have hTX : ∀ (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν')),
      Commute (crossSum Q lam (blockPair p h.le a)) (dotSum Q lam (blockPos p' h'.le b)) :=
    fun a b => crossSum_mul_dotSum_far Q lam (blockPos_ne_lo_blockPair h'.le h.le hd' b a)
      (blockPos_ne_hi_blockPair h'.le h.le hd' b a)
  have hTT : ∀ (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν' - 1)),
      Commute (crossSum Q lam (blockPair p h.le a)) (crossSum Q lam (blockPair p' h'.le b)) :=
    fun a b => crossSum_comm_far Q lam (blockPair_far h.le h'.le hd a b).1
      (blockPair_far h.le h'.le hd a b).2.1 (blockPair_far h.le h'.le hd a b).2.2
  rw [blockGen_eq, blockGen_eq]
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩ <;> rcases z with j | ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [KLRAlgebra.genMap]
  · exact hEE i j
  · exact (hEX i b).mul_right (hEE i j)
  · exact (hET i b).mul_right (hEE i j)
  · exact (hXE a j).mul_left (hEE i j)
  · exact ((hXX a b).mul_right (hXE a j)).mul_left ((hEX i b).mul_right (hEE i j))
  · exact ((hXT a b).mul_right (hXE a j)).mul_left ((hET i b).mul_right (hEE i j))
  · exact (hTE a j).mul_left (hEE i j)
  · exact ((hTX a b).mul_right (hTE a j)).mul_left ((hEX i b).mul_right (hEE i j))
  · exact ((hTT a b).mul_right (hTE a j)).mul_left ((hET i b).mul_right (hEE i j))

/-- Diagrams drawn on two disjoint blocks of black strands commute. -/
theorem blockHom_commute (h : IsBlock lam ν S p) (h' : IsBlock lam ν' S p')
    (hd : p + Multiset.card ν ≤ p' ∨ p' + Multiset.card ν' ≤ p) (x : KLRAlgebra Q ν)
    (y : KLRAlgebra Q ν') : Commute (blockHom Q h x) (blockHom Q h' y) := by
  obtain ⟨u, rfl⟩ := KLRAlgebra.mk_surjective Q x
  obtain ⟨w, rfl⟩ := KLRAlgebra.mk_surjective Q y
  have e1 : blockHom Q h (KLRAlgebra.mk Q u) =
      FreeAlgebra.lift k (blockGen Q h) u * ∑ s ∈ S, idem Q lam s :=
    KLRAlgebra.liftCut_mk Q _ _ _ _ _ u
  have e2 : blockHom Q h' (KLRAlgebra.mk Q w) =
      FreeAlgebra.lift k (blockGen Q h') w * ∑ s ∈ S, idem Q lam s :=
    KLRAlgebra.liftCut_mk Q _ _ _ _ _ w
  rw [e1, e2]
  have h1 := KLRAlgebra.freeLift_commute (blockGen Q h) (blockGen Q h')
    (blockGen_commute Q h h' hd) u w
  have h2 : Commute (FreeAlgebra.lift k (blockGen Q h) u) (∑ s ∈ S, idem Q lam s) :=
    KLRAlgebra.freeLift_comm _ _ (blockGen_comm Q h) u
  have h3 : Commute (∑ s ∈ S, idem Q lam s) (FreeAlgebra.lift k (blockGen Q h') w) :=
    (KLRAlgebra.freeLift_comm _ _ (blockGen_comm Q h') w).symm
  exact (h1.mul_right h2).mul_left (h3.mul_right (Commute.refl _))

end Disjoint

end Block

end StendhalAlgebra

end KLR
