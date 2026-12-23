import Canon.Lemmas.KLR.NilIdempotent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Basic

/-!
# The nilHecke ring acts on the functions on the permutations

When all strands have the same colour, `KLRAlgebra Q ν` is the nilHecke ring on `n = |ν|`
strands. Over `ℚ` it acts on the functions on the permutations of `n` points: the dot of the
strand `a` multiplies a function by the coordinate `w ↦ w a`, and the crossing of the strands
`a`, `a + 1` is the divided difference `f ↦ (f - f ∘ s_a) / (x_a - x_{a+1})`. This is the
polynomial representation of the nilHecke ring restricted to the orbit of a point with `n`
different coordinates.

## Main definitions and results

* `KLRAlgebra.ptX`, `KLRAlgebra.ptT`: the coordinates and the divided differences, with the
  relations of the nilHecke ring (`ptT_sq`, `ptT_braid`, `ptT_mul_ptX_lo`, …).
* `KLRAlgebra.ptRep`: the representation of `KLRAlgebra Q ν` for strands of one colour.
* `KLRAlgebra.nilLong_ptTAt_ptMono`: the divided difference of the longest permutation takes
  the staircase monomial `x_0^{n-1} x_1^{n-2} ⋯ x_{n-2}` to the constant function `1`.
* `KLRAlgebra.longCross_ne_zero`, `KLRAlgebra.stairDots_mul_longCross_ne_zero`,
  `KLRAlgebra.nilIdem_ne_zero`: over `ℚ` the crossing `τ_{w_0}` of all strands and the
  idempotent `e_{i,m}` are not zero.
-/

universe u

open Equiv

namespace KLRAlgebra

section PointModel

variable (n : ℕ)

/-- Multiplication by the `a`-th coordinate `w ↦ w a` on the functions on the permutations of
`n` points. -/
def ptX (a : Fin n) : Module.End ℚ (Perm (Fin n) → ℚ) where
  toFun f w := ((w a).1 : ℚ) * f w
  map_add' f g := by
    funext w
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The divided difference in the coordinates `a`, `a + 1` on the functions on the permutations
of `n` points. -/
def ptT (a : Fin (n - 1)) : Module.End ℚ (Perm (Fin n) → ℚ) where
  toFun f w := (f w - f (w * swap (lo a) (hi a))) / (((w (lo a)).1 : ℚ) - ((w (hi a)).1 : ℚ))
  map_add' f g := by
    funext w
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable {n}

theorem ptX_apply (a : Fin n) (f : Perm (Fin n) → ℚ) (w : Perm (Fin n)) :
    ptX n a f w = ((w a).1 : ℚ) * f w := rfl

theorem ptT_apply (a : Fin (n - 1)) (f : Perm (Fin n) → ℚ) (w : Perm (Fin n)) :
    ptT n a f w =
      (f w - f (w * swap (lo a) (hi a))) / (((w (lo a)).1 : ℚ) - ((w (hi a)).1 : ℚ)) := rfl

theorem ptVal_sub_ne {i j : Fin n} (h : i ≠ j) (w : Perm (Fin n)) :
    ((w i).1 : ℚ) - ((w j).1 : ℚ) ≠ 0 := by
  intro h0
  have h1 : ((w i).1 : ℚ) = ((w j).1 : ℚ) := sub_eq_zero.1 h0
  exact h (w.injective (Fin.ext (Nat.cast_injective h1)))

theorem ptX_comm (a b : Fin n) : ptX n a * ptX n b = ptX n b * ptX n a := by
  refine LinearMap.ext fun f => funext fun w => ?_
  simp only [Module.End.mul_apply, ptX_apply]
  ring

theorem ptT_sq (a : Fin (n - 1)) : ptT n a * ptT n a = 0 := by
  refine LinearMap.ext fun f => funext fun w => ?_
  have h1 := ptVal_sub_ne (lo_ne_hi a) w
  have h2 := ptVal_sub_ne (lo_ne_hi a).symm w
  simp only [Module.End.mul_apply, ptT_apply, Perm.mul_apply, swap_apply_left, swap_apply_right,
    mul_assoc, swap_mul_self, mul_one, LinearMap.zero_apply, Pi.zero_apply]
  field_simp
  ring

theorem ptT_comm_far (a b : Fin (n - 1)) (hab : a.1 + 1 < b.1) :
    ptT n a * ptT n b = ptT n b * ptT n a := by
  refine LinearMap.ext fun f => funext fun w => ?_
  have h1 := ptVal_sub_ne (lo_ne_hi a) w
  have h2 := ptVal_sub_ne (lo_ne_hi b) w
  have e1 : lo b ≠ lo a := fun h => by have := congrArg Fin.val h; simp at this; omega
  have e2 : lo b ≠ hi a := fun h => by have := congrArg Fin.val h; simp at this; omega
  have e3 : hi b ≠ lo a := fun h => by have := congrArg Fin.val h; simp at this; omega
  have e4 : hi b ≠ hi a := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hc : swap (lo b) (hi b) * swap (lo a) (hi a) = swap (lo a) (hi a) * swap (lo b) (hi b) := by
    ext x
    simp only [Perm.mul_apply]
    by_cases x1 : x = lo a
    · subst x1
      rw [swap_apply_left, swap_apply_of_ne_of_ne e1.symm e3.symm, swap_apply_left,
        swap_apply_of_ne_of_ne e2.symm e4.symm]
    by_cases x2 : x = hi a
    · subst x2
      rw [swap_apply_right, swap_apply_of_ne_of_ne e2.symm e4.symm, swap_apply_right,
        swap_apply_of_ne_of_ne e1.symm e3.symm]
    rw [swap_apply_of_ne_of_ne x1 x2]
    by_cases x3 : x = lo b
    · subst x3
      rw [swap_apply_left, swap_apply_of_ne_of_ne e3 e4]
    by_cases x4 : x = hi b
    · subst x4
      rw [swap_apply_right, swap_apply_of_ne_of_ne e1 e2]
    rw [swap_apply_of_ne_of_ne x3 x4, swap_apply_of_ne_of_ne x1 x2]
  simp only [Module.End.mul_apply, ptT_apply, Perm.mul_apply, swap_apply_of_ne_of_ne e1 e2,
    swap_apply_of_ne_of_ne e3 e4, swap_apply_of_ne_of_ne e1.symm e3.symm,
    swap_apply_of_ne_of_ne e2.symm e4.symm, mul_assoc, hc]
  field_simp
  ring

theorem ptT_mul_ptX_far (a : Fin (n - 1)) (b : Fin n) (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    ptT n a * ptX n b = ptX n b * ptT n a := by
  refine LinearMap.ext fun f => funext fun w => ?_
  have h3 := ptVal_sub_ne (lo_ne_hi a) w
  simp only [Module.End.mul_apply, ptT_apply, ptX_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne h1 h2]
  field_simp

theorem ptT_mul_ptX_lo (a : Fin (n - 1)) :
    ptT n a * ptX n (lo a) = ptX n (hi a) * ptT n a + 1 := by
  refine LinearMap.ext fun f => funext fun w => ?_
  have h3 := ptVal_sub_ne (lo_ne_hi a) w
  simp only [Module.End.mul_apply, ptT_apply, ptX_apply, Perm.mul_apply, swap_apply_left,
    LinearMap.add_apply, Pi.add_apply, Module.End.one_apply]
  field_simp
  ring

theorem ptT_mul_ptX_hi (a : Fin (n - 1)) :
    ptT n a * ptX n (hi a) + 1 = ptX n (lo a) * ptT n a := by
  refine LinearMap.ext fun f => funext fun w => ?_
  have h3 := ptVal_sub_ne (lo_ne_hi a) w
  simp only [Module.End.mul_apply, ptT_apply, ptX_apply, Perm.mul_apply, swap_apply_right,
    LinearMap.add_apply, Pi.add_apply, Module.End.one_apply]
  field_simp
  ring

theorem ptT_braid (a b : Fin (n - 1)) (hab : b.1 = a.1 + 1) :
    ptT n a * ptT n b * ptT n a = ptT n b * ptT n a * ptT n b := by
  refine LinearMap.ext fun f => funext fun w => ?_
  have e0 : lo b = hi a := Fin.ext (by simp [hab])
  have e1 : lo a ≠ hi a := lo_ne_hi a
  have e2 : hi a ≠ hi b := e0 ▸ lo_ne_hi b
  have e3 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h1 := ptVal_sub_ne e1 w
  have h2 := ptVal_sub_ne e2 w
  have h3 := ptVal_sub_ne e3 w
  have h1' := ptVal_sub_ne e1.symm w
  have h2' := ptVal_sub_ne e2.symm w
  have h3' := ptVal_sub_ne e3.symm w
  have hb : swap (lo a) (hi a) * (swap (hi a) (hi b) * swap (lo a) (hi a)) =
      swap (hi a) (hi b) * (swap (lo a) (hi a) * swap (hi a) (hi b)) := by
    rw [← mul_assoc, ← mul_assoc, swap_comm (lo a) (hi a),
      swap_comm (hi a) (hi b), swap_mul_swap_mul_swap e2.symm e3.symm,
      swap_comm (hi b) (hi a), swap_comm (hi a) (lo a),
      swap_mul_swap_mul_swap e1 e3, swap_comm]
  simp only [Module.End.mul_apply, ptT_apply, Perm.mul_apply, e0, swap_apply_left,
    swap_apply_right, swap_apply_of_ne_of_ne e1 e3, swap_apply_of_ne_of_ne e3.symm e2.symm,
    mul_assoc, swap_mul_self, mul_one, hb]
  field_simp
  ring

/-- The function `w ↦ ∏ (w a) ^ e a` on the permutations of `n` points. -/
def ptMono (n : ℕ) (e : ℕ → ℕ) : Perm (Fin n) → ℚ := fun w => ∏ a : Fin n, ((w a).1 : ℚ) ^ e a.1

/-- The divided difference of a monomial in which the exponent of the coordinate `a` is one more
than that of the coordinate `a + 1`: the exponent of the coordinate `a` drops by one. -/
theorem ptT_ptMono (a : Fin (n - 1)) (e e' : ℕ → ℕ)
    (he : ∀ x, e x = e' x + if x = a.1 then 1 else 0) (he' : e' a.1 = e' (a.1 + 1)) :
    ptT n a (ptMono n e) = ptMono n e' := by
  funext w
  have h0 := ptVal_sub_ne (lo_ne_hi a) w
  have h1 : ∀ v : Perm (Fin n), ptMono n e v = ((v (lo a)).1 : ℚ) * ptMono n e' v := by
    intro v
    have h2 : (∏ x : Fin n, ((v x).1 : ℚ) ^ (if x.1 = a.1 then 1 else 0)) = ((v (lo a)).1 : ℚ) := by
      rw [Fintype.prod_eq_single (lo a) fun x hx => by
        rw [if_neg (fun h : x.1 = a.1 => hx (Fin.ext h)), pow_zero]]
      rw [if_pos (show (lo a).1 = a.1 from rfl), pow_one]
    rw [ptMono, ptMono, ← h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [he, pow_add, mul_comm]
  have h4 : ptMono n e' w = ∏ x : Fin n, ((w x).1 : ℚ) ^ e' (swap (lo a) (hi a) x).1 := by
    rw [ptMono]
    refine Finset.prod_congr rfl fun x _ => ?_
    congr 1
    by_cases x1 : x = lo a
    · rw [x1, swap_apply_left]; exact he'
    by_cases x2 : x = hi a
    · rw [x2, swap_apply_right]; exact he'.symm
    rw [swap_apply_of_ne_of_ne x1 x2]
  have h3 : ptMono n e' (w * swap (lo a) (hi a)) = ptMono n e' w := by
    rw [h4, ← Equiv.prod_comp (swap (lo a) (hi a))
      (fun x => ((w x).1 : ℚ) ^ e' (swap (lo a) (hi a) x).1), ptMono]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Perm.mul_apply, swap_apply_self]
  rw [ptT_apply, h1 w, h1 (w * swap (lo a) (hi a)), Perm.mul_apply, swap_apply_left, h3]
  field_simp

variable (n) in
/-- The divided difference in the coordinates `a`, `a + 1` for a natural number `a` (zero if
there is no coordinate `a + 1`). -/
def ptTAt (a : ℕ) : Module.End ℚ (Perm (Fin n) → ℚ) :=
  if h : a < n - 1 then ptT n ⟨a, h⟩ else 0

/-- The exponents met when the crossings `T 0`, …, `T (j - 1)` have been applied to the
staircase monomial of `m + 1` coordinates. -/
def ptExp (m j a : ℕ) : ℕ := if a < j then m - 1 - a else m - a

theorem nilCyc_ptTAt_ptMono (m j : ℕ) (hj : j ≤ m) (hm : m + 1 ≤ n) :
    nilCyc (ptTAt n) j (ptMono n (ptExp m 0)) = ptMono n (ptExp m j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nilCyc_succ, Module.End.mul_apply, ih (by omega), ptTAt, dif_pos (by omega : j < n - 1)]
    refine ptT_ptMono _ _ _ (fun x => ?_) ?_
    · show ptExp m j x = ptExp m (j + 1) x + if x = j then 1 else 0
      unfold ptExp
      split_ifs <;> omega
    · show ptExp m (j + 1) j = ptExp m (j + 1) (j + 1)
      unfold ptExp
      split_ifs <;> omega

/-- The crossing of all strands takes the staircase monomial to the constant function `1`. -/
theorem nilLong_ptTAt_ptMono (m : ℕ) (hm : m ≤ n) :
    nilLong (ptTAt n) m (ptMono n fun a => m - 1 - a) = ptMono n fun _ => 0 := by
  induction m with
  | zero =>
    have h0 : (fun a : ℕ => 0 - 1 - a) = fun _ => 0 := by
      funext a
      omega
    rw [h0, nilLong_zero, Module.End.one_apply]
  | succ m ih =>
    have h1 : (fun a => m + 1 - 1 - a) = ptExp m 0 := by
      funext a
      unfold ptExp
      split_ifs <;> omega
    have h2 : ptExp m m = fun a => m - 1 - a := by
      funext a
      unfold ptExp
      split_ifs <;> omega
    rw [nilLong_succ, Module.End.mul_apply, h1, nilCyc_ptTAt_ptMono m m le_rfl hm, h2,
      ih (by omega)]

theorem nilLong_ptTAt_ne_zero : nilLong (ptTAt n) n ≠ 0 := by
  intro h
  have h1 := congrFun (nilLong_ptTAt_ptMono n le_rfl) 1
  rw [h] at h1
  simp [ptMono] at h1

end PointModel

section PointRep

theorem map_nilCyc {A B : Type*} [Semiring A] [Semiring B] (F : A →+* B) (T : ℕ → A) (j : ℕ) :
    F (nilCyc T j) = nilCyc (fun a => F (T a)) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [nilCyc_succ, nilCyc_succ, map_mul, ih]

theorem map_nilLong {A B : Type*} [Semiring A] [Semiring B] (F : A →+* B) (T : ℕ → A) (m : ℕ) :
    F (nilLong T m) = nilLong (fun a => F (T a)) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [nilLong_succ, nilLong_succ, map_mul, ih, map_nilCyc]

variable {I : Type u} (Q : I → I → MvPolynomial (Fin 2) ℚ) {ν : Multiset I}

/-- When all strands have the same colour, `R(ν)` with rational coefficients acts on the
functions on the permutations of the strands: the dot of the strand `a` multiplies by the
coordinate `w ↦ w a`, and a crossing is a divided difference. -/
noncomputable def ptRep (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) :
    KLRAlgebra Q ν →ₐ[ℚ] Module.End ℚ (Perm (Fin (Multiset.card ν)) → ℚ) :=
  liftNil Q h (ptX _) (ptT _) ptX_comm ptT_sq ptT_comm_far ptT_mul_ptX_far ptT_mul_ptX_lo
    ptT_mul_ptX_hi ptT_braid

theorem ptRep_crossAt (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (a : ℕ) :
    ptRep Q h (crossAt Q ν a) = ptTAt (Multiset.card ν) a := by
  have := Seq.subsingleton_of_forall_eq h
  obtain ⟨s⟩ := Seq.nonempty ν
  unfold crossAt ptTAt
  split_ifs with ha
  · rw [crossSum, Fintype.sum_subsingleton _ s, ptRep, liftNil_cross]
  · rw [map_zero]

/-- When all strands have the same colour, the crossing `τ_{w_0}` of all strands is not zero in
`R(ν)` with rational coefficients. -/
theorem longCross_ne_zero (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) : longCross Q ν ≠ 0 := by
  intro h0
  have h1 := map_nilLong (ptRep Q h).toRingHom (crossAt Q ν) (Multiset.card ν)
  have h2 : (fun a => (ptRep Q h).toRingHom (crossAt Q ν a)) = ptTAt (Multiset.card ν) :=
    funext fun a => ptRep_crossAt Q h a
  rw [h2, ← longCross_eq, h0, map_zero] at h1
  exact nilLong_ptTAt_ne_zero h1.symm

/-- When all strands have the same colour, `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` is not zero in `R(ν)`
with rational coefficients. -/
theorem stairDots_mul_longCross_ne_zero (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) :
    stairDots Q ν * longCross Q ν ≠ 0 := by
  intro h0
  have h1 := (isNilHecke Q h).mul_nilStair_mul_nilLong le_rfl (nilLong (crossAt Q ν)
    (Multiset.card ν)) fun a ha => (isNilHecke Q h).nilLong_mul_cross ha le_rfl
  rw [mul_assoc, ← stairDots_eq, ← longCross_eq, h0, mul_zero] at h1
  exact longCross_ne_zero Q h h1.symm

/-- The idempotent `e_{i,m}` is not zero in `R(m i)` with rational coefficients. -/
theorem nilIdem_ne_zero (i : I) (m : ℕ) : nilIdem Q i m ≠ 0 :=
  stairDots_mul_longCross_ne_zero Q (forall_eq_nsmul_singleton i m)

end PointRep

end KLRAlgebra
