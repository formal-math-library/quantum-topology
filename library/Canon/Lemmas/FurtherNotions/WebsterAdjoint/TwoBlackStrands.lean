import Canon.Lemmas.FurtherNotions.WebsterAdjoint.DiagramsExact
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Two red strands of weight two and two black strands

In Webster's algebra for `𝔰𝔩₂`, two red strands of weight `2` and two black strands, the
arrangements with a black strand on the left of both red ones are zero. The diagrams of the other
three arrangements generate the algebra and have the relations of
`FurtherNotions.WebsterTwoTwo.Diagrams`.

## Main definitions

* `FurtherNotions.WebsterTwoTwo.place`: the three arrangements.
* `FurtherNotions.WebsterTwoTwo.blockDiagrams`: the generating diagrams of the algebra.
-/

universe v

namespace FurtherNotions.WebsterTwoTwo

open KLR
open KLRAlgebra (lo hi)

/-- Two red strands of weight `2`. -/
abbrev ends : Fin 2 → Fin 1 → ℕ := ![fun _ => 2, fun _ => 2]

variable {ν : Multiset (Fin 1)} (hν : Multiset.card ν = 2)

/-- The arrangement with `j` black strands between the red ones and the others behind them. -/
noncomputable def place (j : Fin 3) : StendhalTriple ends ν :=
  ⟨(KLRAlgebra.Seq.nonempty ν).some, ⟨![0, ⟨j, by omega⟩], fun p q h => by
    fin_cases p <;> fin_cases q <;> simp at h ⊢⟩⟩

/-- In each of the three arrangements no black strand is on the left of the first red strand. -/
theorem place_kappa_zero (j : Fin 3) : ((place hν j).kappa 0 : ℕ) = 0 := rfl

/-- In the arrangement `j` there are `j` black strands on the left of the second red strand. -/
theorem place_kappa_one (j : Fin 3) : ((place hν j).kappa 1 : ℕ) = j := rfl

/-- An arrangement is determined by the numbers of black strands on the left of the two red ones. -/
theorem ext_kappa {s t : StendhalTriple ends ν} (h0 : (s.kappa 0 : ℕ) = t.kappa 0)
    (h1 : (s.kappa 1 : ℕ) = t.kappa 1) : s = t :=
  StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext (by fin_cases m <;> assumption)))

/-- An arrangement without a black strand on the left of both red ones is one of the three. -/
theorem isViolated_or_exists_place (s : StendhalTriple ends ν) :
    s.IsViolated ∨ ∃ j, s = place hν j := by
  by_cases h : (s.kappa 0 : ℕ) = 0
  · exact Or.inr ⟨⟨s.kappa 1, by omega⟩, ext_kappa h rfl⟩
  · refine Or.inl ⟨⟨0, by omega⟩, fun m => ?_⟩
    have := s.kappa.monotone (Fin.zero_le m)
    rw [Fin.le_def] at this
    show 0 < _
    omega

/-- The three arrangements are different. -/
theorem place_injective : Function.Injective (place (ν := ν) hν) := fun _ _ h =>
  Fin.ext (congrArg (fun s : StendhalTriple ends ν => (s.kappa 1 : ℕ)) h)

/-- From each arrangement to the next, a black strand passes to the left of the second red strand.
-/
theorem step_place {i j : Fin 3} (h : (j : ℕ) = i + 1) : (place hν i).Step 1 (place hν j) :=
  ⟨rfl, h, fun m hm => by
    obtain rfl : m = 0 := by omega
    rfl⟩

/-- In the arrangements other than the middle one, no red strand stands between the black ones. -/
theorem adjacent_place {j : Fin 3} (hj : j ≠ 1) (a : Fin (Multiset.card ν - 1)) :
    (place hν j).Adjacent a := fun m => by
  have h1 : (hi a : ℕ) = 1 := by simp [hi]; omega
  rw [h1]
  fin_cases m
  · exact Nat.zero_ne_one
  · exact fun h => hj (Fin.ext h)

/-- The first black strand can pass the first red one. -/
theorem exists_step_isViolated {j : Fin 3} (hj : j ≠ 0) :
    ∃ t : StendhalTriple ends ν, (place hν j).Step 0 t ∧ t.IsViolated := by
  obtain ⟨t, ht⟩ := (place hν j).exists_step 0 (by rw [place_kappa_zero]; omega) fun m hm => by
    obtain rfl : m = 1 := by omega
    exact Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hj (Fin.ext h))
  refine ⟨t, ht, ⟨0, by omega⟩, fun m => ?_⟩
  have := t.kappa.monotone (Fin.zero_le m)
  rw [Fin.le_def, ht.kappa_eq] at this
  show 0 < _
  omega

section Sum

variable {A : Type*} [Ring A] {a δ : Fin 3 → A} (ha : CompleteOrthogonalIdempotents a)
  (h1 : ∀ j, a j * δ j = δ j) (h2 : ∀ j, δ j * a j = δ j)

include ha h1 in
/-- For an element `p` with `p * a i = p`, the product with the sum of the `δ j` is `p * δ i`. -/
theorem mul_sum_of_mul_eq {p : A} {i : Fin 3} (hp : p * a i = p) : p * ∑ j, δ j = p * δ i := by
  rw [Finset.mul_sum,
    Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
  rw [← hp, ← h1 j, mul_assoc, ← mul_assoc (a i), ha.ortho hj.symm, zero_mul, mul_zero]

include ha h2 in
/-- For an element `p` with `a i * p = p`, the sum of the `δ j` times `p` is `δ i * p`. -/
theorem sum_mul_of_mul_eq {p : A} {i : Fin 3} (hp : a i * p = p) : (∑ j, δ j) * p = δ i * p := by
  rw [Finset.sum_mul,
    Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
  rw [← hp, ← h2 j, mul_assoc, ← mul_assoc (a j), ha.ortho hj, zero_mul, mul_zero]

include ha h1 h2 in
/-- Two sums of elements of the corners `a j * A * a j` commute if their terms commute for each `j`.
-/
theorem sum_mul_sum_comm {ε : Fin 3 → A} (h3 : ∀ j, a j * ε j = ε j) (h4 : ∀ j, ε j * a j = ε j)
    (h : ∀ j, δ j * ε j = ε j * δ j) : (∑ j, δ j) * ∑ j, ε j = (∑ j, ε j) * ∑ j, δ j := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_mul_of_mul_eq ha h2 (h3 j), sum_mul_of_mul_eq ha h4 (h1 j), h]

end Sum

section Algebra

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)

/-- The idempotents of the three arrangements are orthogonal, and their sum is one. -/
theorem completeOrthogonalIdempotents_place : CompleteOrthogonalIdempotents
    fun j => TensorProductAlgebra.idem Q ends (place hν j) where
  idem j := TensorProductAlgebra.idem_mul_idem Q ends _
  ortho i j hij :=
    TensorProductAlgebra.idem_mul_idem_of_ne Q ends fun h => hij (place_injective hν h)
  complete := by
    classical
    rw [← TensorProductAlgebra.sum_idem Q ends (ν := ν)]
    refine Finset.sum_of_injOn (place hν) (place_injective hν).injOn (fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)) (fun s _ hs => ?_) fun _ _ => rfl
    rcases isViolated_or_exists_place hν s with h | ⟨j, rfl⟩
    · exact TensorProductAlgebra.idem_eq_zero_of_isViolated Q ends h
    · exact absurd ⟨j, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩ hs

/-- A dot on one of the two black strands. -/
noncomputable def dotPlace (b : Fin (Multiset.card ν)) (j : Fin 3) :
    TensorProductAlgebra Q ends ν :=
  TensorProductAlgebra.mk Q ends (StendhalAlgebra.dot Q ends b (place hν j))

/-- A dot on a strand of the arrangement `j` is a diagram with this arrangement at its top. -/
theorem idem_mul_dotPlace (b : Fin (Multiset.card ν)) (j : Fin 3) :
    TensorProductAlgebra.idem Q ends (place hν j) * dotPlace hν Q b j = dotPlace hν Q b j := by
  rw [dotPlace, ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_dot]

/-- A dot on a strand of the arrangement `j` is a diagram with this arrangement at its bottom. -/
theorem dotPlace_mul_idem (b : Fin (Multiset.card ν)) (j : Fin 3) :
    dotPlace hν Q b j * TensorProductAlgebra.idem Q ends (place hν j) = dotPlace hν Q b j := by
  rw [dotPlace, ← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.dot_mul_idem]

/-- Equal arrangements have the same crossing. -/
theorem cross_congr {lam : Fin 2 → Fin 1 → ℕ} {s t : StendhalTriple lam ν} (e : s = t)
    {a : Fin (Multiset.card ν - 1)} (h : s.Adjacent a) (h' : t.Adjacent a) :
    StendhalAlgebra.cross Q lam a s h = StendhalAlgebra.cross Q lam a t h' := by
  subst e
  rfl

/-- Steps between equal arrangements have the same crossing of a black strand towards the left. -/
theorem up_congr {lam : Fin 2 → Fin 1 → ℕ} {m : Fin 2} {s t s' t' : StendhalTriple lam ν}
    (e : s = s') (e' : t = t') (h : s.Step m t) (h' : s'.Step m t') :
    StendhalAlgebra.up Q lam h = StendhalAlgebra.up Q lam h' := by
  subst e e'
  rfl

/-- Steps between equal arrangements have the same crossing of a black strand towards the right. -/
theorem down_congr {lam : Fin 2 → Fin 1 → ℕ} {m : Fin 2} {s t s' t' : StendhalTriple lam ν}
    (e : s = s') (e' : t = t') (h : s.Step m t) (h' : s'.Step m t') :
    StendhalAlgebra.down Q lam h = StendhalAlgebra.down Q lam h' := by
  subst e e'
  rfl

/-- The crossing of the two black strands. -/
def crossIndex : Fin (Multiset.card ν - 1) := ⟨0, by omega⟩

section Steps

variable {i j : Fin 3} {m : Fin 2} (h : (place hν i).Step m (place hν j))

/-- The crossing of a step from `i` to `j` has the arrangement `j` at its top. -/
theorem idem_mul_mk_up : TensorProductAlgebra.idem Q ends (place hν j) *
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) := by
  rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_up]

/-- The crossing of a step from `i` to `j` has the arrangement `i` at its bottom. -/
theorem mk_up_mul_idem : TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) *
    TensorProductAlgebra.idem Q ends (place hν i) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) := by
  rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.up_mul_idem]

/-- The crossing back in a step from `i` to `j` has the arrangement `i` at its top. -/
theorem idem_mul_mk_down : TensorProductAlgebra.idem Q ends (place hν i) *
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) := by
  rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.idem_mul_down]

/-- The crossing back in a step from `i` to `j` has the arrangement `j` at its bottom. -/
theorem mk_down_mul_idem : TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) *
    TensorProductAlgebra.idem Q ends (place hν j) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) := by
  rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.down_mul_idem]

/-- The sum of the dots on a black strand commutes with the crossing of a step. -/
theorem mk_up_mul_sum (b : Fin (Multiset.card ν)) :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) * ∑ j, dotPlace hν Q b j =
      (∑ j, dotPlace hν Q b j) * TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) := by
  rw [mul_sum_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (idem_mul_dotPlace hν Q b)
      (mk_up_mul_idem hν Q h),
    sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q b)
      (idem_mul_mk_up hν Q h), dotPlace, dotPlace, ← map_mul, StendhalAlgebra.up_mul_dot, map_mul]

/-- The sum of the dots on a black strand commutes with the crossing back in a step. -/
theorem mk_down_mul_sum (b : Fin (Multiset.card ν)) :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) * ∑ j, dotPlace hν Q b j =
      (∑ j, dotPlace hν Q b j) *
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) := by
  rw [mul_sum_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (idem_mul_dotPlace hν Q b)
      (mk_down_mul_idem hν Q h),
    sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q b)
      (idem_mul_mk_down hν Q h), dotPlace, dotPlace, ← map_mul, StendhalAlgebra.down_mul_dot,
    map_mul]

end Steps

section Crossing

variable {j : Fin 3} {a : Fin (Multiset.card ν - 1)} (h : (place hν j).Adjacent a)

/-- Exchanging the black strands does not change an arrangement, as all labels are equal. -/
theorem swap_place (a : Fin (Multiset.card ν - 1)) : (place hν j).swap a = place hν j :=
  StendhalTriple.swap_eq_self (Subsingleton.elim _ _)

/-- The crossing of the black strands has the same arrangement at its top as at its bottom. -/
theorem idem_mul_mk_cross : TensorProductAlgebra.idem Q ends (place hν j) *
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) := by
  have e := StendhalAlgebra.idem_mul_cross Q ends a (place hν j) h
  rw [swap_place] at e
  rw [← TensorProductAlgebra.mk_idem, ← map_mul, e]

/-- The crossing of the black strands in the arrangement `j` has this arrangement at its bottom. -/
theorem mk_cross_mul_idem :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) *
      TensorProductAlgebra.idem Q ends (place hν j) =
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) := by
  rw [← TensorProductAlgebra.mk_idem, ← map_mul, StendhalAlgebra.cross_mul_idem]

/-- A dot on the left strand below the crossing of the black strands is a dot on the right strand
above it plus the straight diagram. -/
theorem mk_cross_mul_sum_lo :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) *
      ∑ j, dotPlace hν Q (lo a) j = (∑ j, dotPlace hν Q (hi a) j) *
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) +
          TensorProductAlgebra.idem Q ends (place hν j) := by
  rw [mul_sum_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (idem_mul_dotPlace hν Q _)
      (mk_cross_mul_idem hν Q h),
    sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q _)
      (idem_mul_mk_cross hν Q h), dotPlace, dotPlace, ← map_mul,
    StendhalAlgebra.cross_mul_dot_lo_of_eq Q ends h (Subsingleton.elim _ _), map_add, map_mul,
    TensorProductAlgebra.mk_idem]

/-- A dot on the right strand below the crossing of the black strands is a dot on the left strand
above it minus the straight diagram. -/
theorem mk_cross_mul_sum_hi :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) *
      ∑ j, dotPlace hν Q (hi a) j = (∑ j, dotPlace hν Q (lo a) j) *
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) -
          TensorProductAlgebra.idem Q ends (place hν j) := by
  rw [mul_sum_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (idem_mul_dotPlace hν Q _)
      (mk_cross_mul_idem hν Q h),
    sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q _)
      (idem_mul_mk_cross hν Q h), dotPlace, dotPlace, ← map_mul, ← map_mul,
    ← StendhalAlgebra.cross_mul_dot_hi_of_eq Q ends h (Subsingleton.elim _ _), map_add,
    TensorProductAlgebra.mk_idem, add_sub_cancel_right]

/-- Two crossings of the black strands on top of each other are zero. -/
theorem mk_cross_mul_mk_cross :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) *
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends a (place hν j) h) = 0 := by
  have e := StendhalAlgebra.cross_mul_cross_of_eq Q ends h (Subsingleton.elim _ _)
  rw [cross_congr Q (swap_place hν a) h h] at e
  rw [← map_mul, e, map_zero]

end Crossing

section Dots

/-- The sum of the dots on a black strand commutes with the idempotents of the arrangements. -/
theorem idem_mul_sum (b : Fin (Multiset.card ν)) (j : Fin 3) :
    TensorProductAlgebra.idem Q ends (place hν j) * ∑ j, dotPlace hν Q b j =
      (∑ j, dotPlace hν Q b j) * TensorProductAlgebra.idem Q ends (place hν j) := by
  rw [mul_sum_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (idem_mul_dotPlace hν Q b)
      (TensorProductAlgebra.idem_mul_idem Q ends _),
    sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q b)
      (TensorProductAlgebra.idem_mul_idem Q ends _), idem_mul_dotPlace, dotPlace_mul_idem]

/-- In the product of the sum of the dots on a strand with a dot of the arrangement `j`, only the
term `j` counts. -/
theorem sum_mul_dotPlace (b c : Fin (Multiset.card ν)) (j : Fin 3) :
    (∑ j, dotPlace hν Q b j) * dotPlace hν Q c j = dotPlace hν Q b j * dotPlace hν Q c j :=
  sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q b)
    (idem_mul_dotPlace hν Q c j)

/-- The sum of the dots on a strand times the idempotent of the arrangement `j` is the dot in this
arrangement. -/
theorem sum_mul_idem (b : Fin (Multiset.card ν)) (j : Fin 3) : (∑ j, dotPlace hν Q b j) *
    TensorProductAlgebra.idem Q ends (place hν j) = dotPlace hν Q b j := by
  rw [sum_mul_of_mul_eq (completeOrthogonalIdempotents_place hν Q) (dotPlace_mul_idem hν Q b)
    (TensorProductAlgebra.idem_mul_idem Q ends _), dotPlace_mul_idem]

/-- The sums of the dots on two black strands commute. -/
theorem sum_mul_comm (b c : Fin (Multiset.card ν)) :
    (∑ j, dotPlace hν Q b j) * ∑ j, dotPlace hν Q c j =
      (∑ j, dotPlace hν Q c j) * ∑ j, dotPlace hν Q b j := by
  exact sum_mul_sum_comm (completeOrthogonalIdempotents_place hν Q) (idem_mul_dotPlace hν Q b)
    (dotPlace_mul_idem hν Q b) (idem_mul_dotPlace hν Q c) (dotPlace_mul_idem hν Q c) fun j => by
      rw [dotPlace, dotPlace, ← map_mul, StendhalAlgebra.dot_mul_dot_comm, map_mul]

/-- Two dots on a strand of the arrangement `j` are given by the square of the sum of the dots on
this strand. -/
theorem mk_dot_sq (b : Fin (Multiset.card ν)) (j : Fin 3) :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.dot Q ends b (place hν j) ^ 2 *
      StendhalAlgebra.idem Q ends (place hν j)) = (∑ j, dotPlace hν Q b j) *
        ((∑ j, dotPlace hν Q b j) * TensorProductAlgebra.idem Q ends (place hν j)) := by
  rw [sum_mul_idem, sum_mul_dotPlace, pow_two, mul_assoc, StendhalAlgebra.dot_mul_idem, map_mul,
    dotPlace]

/-- Two dots on the first black strand are zero if this strand stands between the red ones. -/
theorem sum_mul_sum_mul_idem_eq_zero {j : Fin 3} (hj : j ≠ 0) :
    (∑ j, dotPlace hν Q (lo (crossIndex hν)) j) * ((∑ j, dotPlace hν Q (lo (crossIndex hν)) j) *
      TensorProductAlgebra.idem Q ends (place hν j)) = 0 := by
  obtain ⟨t, ht, hv⟩ := exists_step_isViolated hν hj
  exact (mk_dot_sq hν Q _ j).symm.trans
    (TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q ends ht hv)

/-- A black strand that passes to the right of the second red strand and back is the straight strand
with two dots. -/
theorem mk_up_mul_mk_down {i j : Fin 3} (h : (place hν i).Step 1 (place hν j))
    {b : Fin (Multiset.card ν)} (hb : (b : ℕ) = i) :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) *
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) = (∑ j, dotPlace hν Q b j) *
        ((∑ j, dotPlace hν Q b j) * TensorProductAlgebra.idem Q ends (place hν j)) := by
  obtain rfl : h.strand = b := Fin.ext hb.symm
  rw [← map_mul, StendhalAlgebra.up_mul_down]
  exact mk_dot_sq hν Q _ j

/-- A black strand that passes to the left of the second red strand and back is the straight strand
with two dots. -/
theorem mk_down_mul_mk_up {i j : Fin 3} (h : (place hν i).Step 1 (place hν j))
    {b : Fin (Multiset.card ν)} (hb : (b : ℕ) = i) :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h) *
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h) = (∑ j, dotPlace hν Q b j) *
        ((∑ j, dotPlace hν Q b j) * TensorProductAlgebra.idem Q ends (place hν i)) := by
  obtain rfl : h.strand = b := Fin.ext hb.symm
  rw [← map_mul, StendhalAlgebra.down_mul_up]
  exact mk_dot_sq hν Q _ i

end Dots

section Pass

variable (h1 : (place hν 0).Step 1 (place hν 1)) (h2 : (place hν 1).Step 1 (place hν 2))
  (h0 : (place hν 0).Adjacent (crossIndex hν)) (h3 : (place hν 2).Adjacent (crossIndex hν))

/-- The crossing of the black strands passes through the second red strand. -/
theorem mk_up_mul_mk_up_mul_mk_cross :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h2) *
      (TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h1) *
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends _ (place hν 0) h0)) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends _ (place hν 2) h3) *
        (TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h2) *
          TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h1)) := by
  have e := StendhalAlgebra.up_mul_up_mul_cross Q ends _ h1 h2 h0 h3 (Fin.ext rfl)
  rw [up_congr Q (swap_place hν _) (swap_place hν _) _ h2,
    up_congr Q (swap_place hν _) (swap_place hν _) _ h1] at e
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, e, mul_assoc]

/-- With the second red strand between the black ones, their crossing on its right is the one on its
left plus the two diagrams with a single dot. -/
theorem mk_up_mul_mk_cross_mul_mk_down :
    TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h1) *
      (TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends _ (place hν 0) h0) *
        TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h1)) =
      TensorProductAlgebra.mk Q ends (StendhalAlgebra.down Q ends h2) *
        (TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends _ (place hν 2) h3) *
          TensorProductAlgebra.mk Q ends (StendhalAlgebra.up Q ends h2)) +
        ((∑ j, dotPlace hν Q (lo (crossIndex hν)) j) *
            TensorProductAlgebra.idem Q ends (place hν 1) +
          (∑ j, dotPlace hν Q (hi (crossIndex hν)) j) *
            TensorProductAlgebra.idem Q ends (place hν 1)) := by
  have e := StendhalAlgebra.up_mul_cross_mul_down_of_eq Q ends _ h1 h2 h0 h3 (Fin.ext rfl)
    (Subsingleton.elim _ _)
  rw [up_congr Q (swap_place hν _) (swap_place hν _) _ h1,
    down_congr Q (swap_place hν _) (swap_place hν _) _ h2,
    show ends 1 ((place hν 1).seq (lo (crossIndex hν))) = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, mul_one, pow_one, pow_zero, mul_one,
    StendhalAlgebra.idem_mul_dot, StendhalAlgebra.idem_mul_dot] at e
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, sum_mul_idem, sum_mul_idem, dotPlace, dotPlace,
    ← mul_assoc, e, map_add, map_add, mul_assoc, add_comm (TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.dot Q ends (lo (crossIndex hν)) (place hν 1)))]

end Pass

/-- A subalgebra with the generating diagrams of the three arrangements is everything. -/
theorem mem_of_places {S : Subalgebra k (TensorProductAlgebra Q ends ν)}
    (ha : ∀ j, TensorProductAlgebra.idem Q ends (place hν j) ∈ S)
    (hx : ∀ b, ∑ j, dotPlace hν Q b j ∈ S)
    (hc : ∀ j h, TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.cross Q ends (crossIndex hν) (place hν j) h) ∈ S)
    (hu : ∀ i j h, TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.up Q ends (m := 1) (s := place hν i) (t := place hν j) h) ∈ S)
    (hd : ∀ i j h, TensorProductAlgebra.mk Q ends
      (StendhalAlgebra.down Q ends (m := 1) (s := place hν i) (t := place hν j) h) ∈ S)
    (z : TensorProductAlgebra Q ends ν) : z ∈ S := by
  obtain ⟨z, rfl⟩ := TensorProductAlgebra.mk_surjective Q ends z
  have hz : ∀ {s : StendhalTriple ends ν}, s.IsViolated → ∀ z : StendhalAlgebra Q ends ν,
      z * StendhalAlgebra.idem Q ends s = z → TensorProductAlgebra.mk Q ends z ∈ S :=
    fun {s} hs z h => by
      rw [← h, map_mul, TensorProductAlgebra.mk_idem,
        TensorProductAlgebra.idem_eq_zero_of_isViolated Q ends hs, mul_zero]
      exact zero_mem S
  have hz' : ∀ {s : StendhalTriple ends ν}, s.IsViolated → ∀ z : StendhalAlgebra Q ends ν,
      StendhalAlgebra.idem Q ends s * z = z → TensorProductAlgebra.mk Q ends z ∈ S :=
    fun {s} hs z h => by
      rw [← h, map_mul, TensorProductAlgebra.mk_idem,
        TensorProductAlgebra.idem_eq_zero_of_isViolated Q ends hs, zero_mul]
      exact zero_mem S
  have hm : ∀ {m i j}, (place hν i).Step m (place hν j) → m = 1 := fun {m i j} h => by
    by_contra hm
    obtain rfl : m = 0 := by omega
    exact Nat.zero_ne_one h.kappa_eq
  refine StendhalAlgebra.mem_of_generators Q ends (S.comap (TensorProductAlgebra.mk Q ends))
    (fun s => ?_) (fun a s => ?_) (fun a s h => ?_) (fun m s t h => ?_) (fun m s t h => ?_) z
  · rcases isViolated_or_exists_place hν s with hs | ⟨j, rfl⟩
    · exact hz hs _ (StendhalAlgebra.idem_mul_idem Q ends s)
    · exact ha j
  · rcases isViolated_or_exists_place hν s with hs | ⟨j, rfl⟩
    · exact hz hs _ (StendhalAlgebra.dot_mul_idem Q ends a s)
    · exact (congrArg (· ∈ S) (sum_mul_idem hν Q a j)).mp (S.mul_mem (hx a) (ha j))
  · rcases isViolated_or_exists_place hν s with hs | ⟨j, rfl⟩
    · exact hz hs _ (StendhalAlgebra.cross_mul_idem Q ends a s h)
    · obtain rfl : a = crossIndex hν := Fin.ext (by have := a.isLt; show _ = 0; omega)
      exact hc j h
  · rcases isViolated_or_exists_place hν s with hs | ⟨i, rfl⟩
    · exact hz hs _ (StendhalAlgebra.up_mul_idem Q ends h)
    rcases isViolated_or_exists_place hν t with ht | ⟨j, rfl⟩
    · exact hz' ht _ (StendhalAlgebra.idem_mul_up Q ends h)
    obtain rfl := hm h
    exact hu i j h
  · rcases isViolated_or_exists_place hν s with hs | ⟨i, rfl⟩
    · exact hz' hs _ (StendhalAlgebra.idem_mul_down Q ends h)
    rcases isViolated_or_exists_place hν t with ht | ⟨j, rfl⟩
    · exact hz ht _ (StendhalAlgebra.down_mul_idem Q ends h)
    obtain rfl := hm h
    exact hd i j h

/-- The steps lead from the arrangement `0` to `1` and from `1` to `2`. -/
theorem eq_of_step {i j : Fin 3} (h : (place (ν := ν) hν i).Step 1 (place hν j)) :
    i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by
  have := h.kappa_eq
  rw [place_kappa_one, place_kappa_one] at this
  omega

/-- The generating diagrams in the block with two black strands. -/
noncomputable def blockDiagrams : Diagrams k (TensorProductAlgebra Q ends ν) where
  a j := TensorProductAlgebra.idem Q ends (place hν j)
  x := ∑ j, dotPlace hν Q (lo (crossIndex hν)) j
  y := ∑ j, dotPlace hν Q (hi (crossIndex hν)) j
  c₀ := TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends (crossIndex hν) (place hν 0)
    (adjacent_place hν (by decide) _))
  c₂ := TensorProductAlgebra.mk Q ends (StendhalAlgebra.cross Q ends (crossIndex hν) (place hν 2)
    (adjacent_place hν (by decide) _))
  u := TensorProductAlgebra.mk Q ends
    (StendhalAlgebra.up Q ends (step_place hν (i := 0) (j := 1) rfl))
  v := TensorProductAlgebra.mk Q ends
    (StendhalAlgebra.up Q ends (step_place hν (i := 1) (j := 2) rfl))
  d := TensorProductAlgebra.mk Q ends
    (StendhalAlgebra.down Q ends (step_place hν (i := 0) (j := 1) rfl))
  f := TensorProductAlgebra.mk Q ends
    (StendhalAlgebra.down Q ends (step_place hν (i := 1) (j := 2) rfl))
  idem := completeOrthogonalIdempotents_place hν Q
  x_a := idem_mul_sum hν Q _
  y_a := idem_mul_sum hν Q _
  y_x := sum_mul_comm hν Q _ _
  a_u := idem_mul_mk_up hν Q _
  u_a := mk_up_mul_idem hν Q _
  a_v := idem_mul_mk_up hν Q _
  v_a := mk_up_mul_idem hν Q _
  a_d := idem_mul_mk_down hν Q _
  d_a := mk_down_mul_idem hν Q _
  a_f := idem_mul_mk_down hν Q _
  f_a := mk_down_mul_idem hν Q _
  a_c₀ := idem_mul_mk_cross hν Q _
  c₀_a := mk_cross_mul_idem hν Q _
  a_c₂ := idem_mul_mk_cross hν Q _
  c₂_a := mk_cross_mul_idem hν Q _
  u_x := mk_up_mul_sum hν Q _ _
  u_y := mk_up_mul_sum hν Q _ _
  v_x := mk_up_mul_sum hν Q _ _
  v_y := mk_up_mul_sum hν Q _ _
  f_x := mk_down_mul_sum hν Q _ _
  f_y := mk_down_mul_sum hν Q _ _
  c₀_x := mk_cross_mul_sum_lo hν Q _
  c₀_y := mk_cross_mul_sum_hi hν Q _
  c₂_x := mk_cross_mul_sum_lo hν Q _
  c₂_y := mk_cross_mul_sum_hi hν Q _
  c₀_c₀ := mk_cross_mul_mk_cross hν Q _
  c₂_c₂ := mk_cross_mul_mk_cross hν Q _
  x_x_one := sum_mul_sum_mul_idem_eq_zero hν Q (by decide)
  x_x_two := sum_mul_sum_mul_idem_eq_zero hν Q (by decide)
  u_d := mk_up_mul_mk_down hν Q _ rfl
  v_f := mk_up_mul_mk_down hν Q _ rfl
  f_v := mk_down_mul_mk_up hν Q _ rfl
  v_u_c₀ := mk_up_mul_mk_up_mul_mk_cross hν Q _ _ _ _
  u_c₀_d := mk_up_mul_mk_cross_mul_mk_down hν Q _ _ _ _
  adjoin := by
    refine Algebra.eq_top_iff.2 (mem_of_places hν Q
      (fun j => Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)) (fun b => ?_) (fun j h => ?_)
      (fun i j h => ?_) fun i j h => ?_)
    · have hb : b = lo (crossIndex hν) ∨ b = hi (crossIndex hν) := by
        have := b.isLt
        rcases Nat.eq_zero_or_pos b with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by show _ = 1; omega))
      rcases hb with rfl | rfl
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
    · have hj : j = 0 ∨ j = 2 := by
        have h1 : (j : ℕ) ≠ 1 := h 1
        omega
      rcases hj with rfl | rfl
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
    · rcases eq_of_step hν h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
    · rcases eq_of_step hν h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))

end Algebra

end FurtherNotions.WebsterTwoTwo
