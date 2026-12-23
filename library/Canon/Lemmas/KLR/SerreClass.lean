import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KTheory.IdemSingle

/-!
# The decomposition of `P_{…iji…}`

Let `s` be a sequence whose neighbouring strands `a`, `a + 1`, `a + 2` have the colours
`i`, `j`, `i` with `Q_{ij} = Q_{ji} = u + v`, as for two vertices of a graph joined by an edge.
By the braid relation with its correction term, `1_s` is the sum of the orthogonal idempotents
`τ_a τ_{a+1} τ_a 1_s` and `-τ_{a+1} τ_a τ_{a+1} 1_s`. The first one is equivalent to the
idempotent `τ_{a+1} x_{a+1} 1_{…jii…}`, and the second one to `τ_a x_a 1_{…iij…}`, the
equivalences being given by crossings of degree `-(i · j)`. Hence, in `K₀(R(ν))`,
`[P_{…iji…}] = [P_{…i^(2)j…}] + [P_{…ji^(2)…}]`
(`KLRAlgebra.K0.ofMatrix_idem_eq_add_of_braid`): this is Proposition 2.13 of Khovanov and
Lauda, which gives the quantum Serre relation in the Grothendieck ring.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- If `g` is idempotent and `v * (w * g) = g`, then `w * g * v` is idempotent. -/
theorem mul_mul_mul_self_of_mul_eq {M : Type*} [Semigroup M] {w g v : M} (hg : g * g = g)
    (h : v * (w * g) = g) : w * g * v * (w * g * v) = w * g * v := by
  calc w * g * v * (w * g * v) = w * (g * (v * (w * g))) * v := by simp only [mul_assoc]
    _ = w * g * v := by rw [h, hg]

section Pair

variable {a : Fin (Multiset.card ν - 1)} {t : Seq ν} (h : t (lo a) = t (hi a))

include h

/-- For strands `a`, `a + 1` of the same colour, `τ_a x_a τ_a 1_t = τ_a 1_t`. -/
theorem cross_mul_dot_lo_mul_cross_of_eq :
    cross Q a t * dot Q (lo a) t * cross Q a t = cross Q a t := by
  have h1 := cross_mul_cross_of_eq Q h
  have h2 := idem_mul_cross Q a t
  rw [Seq.swap_eq_self h] at h1 h2
  rw [cross_mul_dot_lo_of_eq Q h, add_mul, mul_assoc, h1, mul_zero, zero_add, h2]

/-- For strands `a`, `a + 1` of the same colour, `τ_a x_{a+1} τ_a 1_t = -τ_a 1_t`. -/
theorem cross_mul_dot_hi_mul_cross_of_eq :
    cross Q a t * dot Q (hi a) t * cross Q a t = -cross Q a t := by
  have h1 := cross_mul_cross_of_eq Q h
  have h2 := idem_mul_cross Q a t
  rw [Seq.swap_eq_self h] at h1 h2
  have h3 : cross Q a t * dot Q (hi a) t = dot Q (lo a) t * cross Q a t - idem Q t :=
    eq_sub_of_add_eq (cross_mul_dot_hi_of_eq Q h)
  rw [h3, sub_mul, mul_assoc, h1, mul_zero, zero_sub, h2]

/-- For strands `a`, `a + 1` of the same colour, `τ_a x_a 1_t` is an idempotent. -/
theorem cross_mul_dot_lo_mul_self_of_eq :
    cross Q a t * dot Q (lo a) t * (cross Q a t * dot Q (lo a) t) =
      cross Q a t * dot Q (lo a) t := by
  rw [← mul_assoc, cross_mul_dot_lo_mul_cross_of_eq Q h]

omit h in
/-- `τ_a x_a 1_t` has degree `0`. -/
theorem cross_mul_dot_lo_mem_grading (c : I → I → ℤ) (a : Fin (Multiset.card ν - 1))
    (t : Seq ν) (h : t (lo a) = t (hi a)) :
    cross Q a t * dot Q (lo a) t ∈ grading c Q ν 0 := by
  have h1 := mul_mem_grading c Q ν (cross_mem_grading c Q ν a t) (dot_mem_grading c Q ν (lo a) t)
  rwa [← h, neg_add_cancel] at h1

end Pair

/-- A double crossing of strands of different colours with `Q = u + v` is the sum of the dots
on the two strands. -/
theorem cross_mul_cross_swap_of_linear {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) ≠ s (hi a))
    (hQ : Q (s (hi a)) (s (lo a)) = MvPolynomial.X 0 + MvPolynomial.X 1) :
    cross Q a s * cross Q a (s.swap a) =
      dot Q (lo a) (s.swap a) + dot Q (hi a) (s.swap a) := by
  have h' : (s.swap a) (lo a) ≠ (s.swap a) (hi a) := by
    rw [Seq.swap_apply_lo, Seq.swap_apply_hi]
    exact h.symm
  have h1 := cross_mul_cross_of_ne Q h'
  rw [Seq.swap_swap, Seq.swap_apply_lo, Seq.swap_apply_hi, hQ, evalTwo_add, evalTwo_X_zero,
    evalTwo_X_one, idem_mul_dot, idem_mul_dot] at h1
  exact h1

section Braid

variable {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1) (s : Seq ν)
  (h1 : s (lo a) = s (hi b))

include hab in
omit [CommRing k] in
theorem lo_eq_hi_of_succ : lo b = hi a :=
  Fin.ext (by rw [lo_val, hi_val, hab])

include hab h1 in
omit [CommRing k] in
/-- In the sequence `…iij…` obtained from `…iji…`, the strands `a`, `a + 1` have the same
colour. -/
theorem Seq.swap_succ_apply_lo_eq : (s.swap b) (lo a) = (s.swap b) (hi a) := by
  have e1 : (s.swap b) (lo a) = s (lo a) :=
    Seq.swap_apply_of_ne s (fun h => by have := congrArg Fin.val h; simp at this; omega)
      (fun h => by have := congrArg Fin.val h; simp at this; omega)
  rw [e1, ← lo_eq_hi_of_succ hab, Seq.swap_apply_lo, h1]

include hab h1 in
omit [CommRing k] in
/-- In the sequence `…jii…` obtained from `…iji…`, the strands `a + 1`, `a + 2` have the same
colour. -/
theorem Seq.swap_pred_apply_lo_eq : (s.swap a) (lo b) = (s.swap a) (hi b) := by
  have e1 : (s.swap a) (hi b) = s (hi b) :=
    Seq.swap_apply_of_ne s (fun h => by have := congrArg Fin.val h; simp at this; omega)
      (fun h => by have := congrArg Fin.val h; simp at this; omega)
  rw [e1, lo_eq_hi_of_succ hab, Seq.swap_apply_hi, h1]

variable (h2 : s (lo a) ≠ s (hi a))
  (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1)

include hab h1 h2 hQ in
/-- The braid relation for strands coloured `i`, `j`, `i` with `Q_{ij} = u + v`:
`τ_a τ_{a+1} τ_a 1_s = τ_{a+1} τ_a τ_{a+1} 1_s + 1_s`. -/
theorem braid_of_linear :
    cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s =
      cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s + idem Q s := by
  have h3 := braid_of_eq Q hab h1 h2
  rw [Seq.swap_eq_self (Seq.swap_pred_apply_lo_eq hab s h1),
    Seq.swap_eq_self (Seq.swap_succ_apply_lo_eq hab s h1), hQ, divDiff_add, divDiff_X_zero,
    divDiff_X_one, add_zero] at h3
  exact h3

variable (hQ' : Q (s (hi a)) (s (lo a)) = MvPolynomial.X 0 + MvPolynomial.X 1)

include hab h1 in
/-- For strands coloured `i`, `j`, `i`: the crossings `τ_a τ_{a+1} x_{a+1} 1_{…jii…}` and
`τ_{a+1} τ_a 1_s` compose to `τ_a τ_{a+1} τ_a 1_s`. -/
theorem braid_left_factor :
    cross Q a (s.swap a) * (cross Q b (s.swap a) * dot Q (lo b) (s.swap a)) *
        (cross Q b (s.swap a) * cross Q a s) =
      cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s := by
  have e := cross_mul_dot_lo_mul_cross_of_eq Q (Seq.swap_pred_apply_lo_eq hab s h1)
  calc cross Q a (s.swap a) * (cross Q b (s.swap a) * dot Q (lo b) (s.swap a)) *
        (cross Q b (s.swap a) * cross Q a s)
      = cross Q a (s.swap a) *
        (cross Q b (s.swap a) * dot Q (lo b) (s.swap a) * cross Q b (s.swap a)) *
          cross Q a s := by simp only [mul_assoc]
    _ = cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s := by rw [e]

include hab h1 h2 hQ' in
/-- For strands coloured `i`, `j`, `i` with `Q_{ji} = u + v`: the crossings `τ_{a+1} τ_a 1_s`
and `τ_a τ_{a+1} x_{a+1} 1_{…jii…}` compose to the idempotent `τ_{a+1} x_{a+1} 1_{…jii…}`. -/
theorem braid_left_factor_swap :
    cross Q b (s.swap a) * cross Q a s *
        (cross Q a (s.swap a) * (cross Q b (s.swap a) * dot Q (lo b) (s.swap a))) =
      cross Q b (s.swap a) * dot Q (lo b) (s.swap a) := by
  have hs := Seq.swap_pred_apply_lo_eq hab s h1
  have e := cross_mul_dot_lo_mul_cross_of_eq Q hs
  have e2 := cross_mul_cross_of_eq Q hs
  rw [Seq.swap_eq_self hs] at e2
  have e3 := cross_mul_cross_swap_of_linear Q h2 hQ'
  have e4 := cross_mul_dot_far Q (s.swap a) (a := b) (b := lo a)
    (fun h => by have := congrArg Fin.val h; simp at this; omega)
    (fun h => by have := congrArg Fin.val h; simp at this; omega)
  rw [Seq.swap_eq_self hs] at e4
  rw [← lo_eq_hi_of_succ hab] at e3
  calc cross Q b (s.swap a) * cross Q a s *
        (cross Q a (s.swap a) * (cross Q b (s.swap a) * dot Q (lo b) (s.swap a)))
      = cross Q b (s.swap a) * (cross Q a s * cross Q a (s.swap a)) *
          cross Q b (s.swap a) * dot Q (lo b) (s.swap a) := by simp only [mul_assoc]
    _ = cross Q b (s.swap a) * dot Q (lo a) (s.swap a) * cross Q b (s.swap a) *
          dot Q (lo b) (s.swap a) +
        cross Q b (s.swap a) * dot Q (lo b) (s.swap a) * cross Q b (s.swap a) *
          dot Q (lo b) (s.swap a) := by
        rw [e3]
        simp only [mul_add, add_mul, mul_assoc]
    _ = dot Q (lo a) (s.swap a) * (cross Q b (s.swap a) * cross Q b (s.swap a)) *
          dot Q (lo b) (s.swap a) + cross Q b (s.swap a) * dot Q (lo b) (s.swap a) := by
        rw [e4, e]
        simp only [mul_assoc]
    _ = cross Q b (s.swap a) * dot Q (lo b) (s.swap a) := by
        rw [e2, mul_zero, zero_mul, zero_add]

include hab h1 in
/-- For strands coloured `i`, `j`, `i`: the crossings `-τ_{a+1} τ_a x_a 1_{…iij…}` and
`τ_a τ_{a+1} 1_s` compose to `-τ_{a+1} τ_a τ_{a+1} 1_s`. -/
theorem braid_right_factor :
    -cross Q b (s.swap b) * (cross Q a (s.swap b) * dot Q (lo a) (s.swap b)) *
        (cross Q a (s.swap b) * cross Q b s) =
      -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) := by
  have e := cross_mul_dot_lo_mul_cross_of_eq Q (Seq.swap_succ_apply_lo_eq hab s h1)
  rw [neg_mul, neg_mul, neg_inj]
  calc cross Q b (s.swap b) * (cross Q a (s.swap b) * dot Q (lo a) (s.swap b)) *
        (cross Q a (s.swap b) * cross Q b s)
      = cross Q b (s.swap b) *
        (cross Q a (s.swap b) * dot Q (lo a) (s.swap b) * cross Q a (s.swap b)) *
          cross Q b s := by simp only [mul_assoc]
    _ = cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s := by rw [e]

include hab h1 h2 hQ in
/-- For strands coloured `i`, `j`, `i` with `Q_{ij} = u + v`: the crossings `τ_a τ_{a+1} 1_s`
and `-τ_{a+1} τ_a x_a 1_{…iij…}` compose to the idempotent `τ_a x_a 1_{…iij…}`. -/
theorem braid_right_factor_swap :
    cross Q a (s.swap b) * cross Q b s *
        (-cross Q b (s.swap b) * (cross Q a (s.swap b) * dot Q (lo a) (s.swap b))) =
      cross Q a (s.swap b) * dot Q (lo a) (s.swap b) := by
  have hs := Seq.swap_succ_apply_lo_eq hab s h1
  have hlo := lo_eq_hi_of_succ hab
  have e := cross_mul_dot_hi_mul_cross_of_eq Q hs
  have e2 := cross_mul_cross_of_eq Q hs
  rw [Seq.swap_eq_self hs] at e2
  have e3 := cross_mul_cross_swap_of_linear Q (a := b) (s := s)
    (by rw [hlo, ← h1]; exact h2.symm) (by rw [hlo, ← h1]; exact hQ)
  rw [hlo] at e3
  have e4 := cross_mul_dot_far Q (s.swap b) (a := a) (b := hi b)
    (fun h => by have := congrArg Fin.val h; simp at this; omega)
    (fun h => by have := congrArg Fin.val h; simp at this; omega)
  rw [Seq.swap_eq_self hs] at e4
  rw [neg_mul, mul_neg]
  calc -(cross Q a (s.swap b) * cross Q b s *
        (cross Q b (s.swap b) * (cross Q a (s.swap b) * dot Q (lo a) (s.swap b))))
      = -(cross Q a (s.swap b) * (cross Q b s * cross Q b (s.swap b)) *
          cross Q a (s.swap b) * dot Q (lo a) (s.swap b)) := by simp only [mul_assoc]
    _ = -(cross Q a (s.swap b) * dot Q (hi a) (s.swap b) * cross Q a (s.swap b) *
          dot Q (lo a) (s.swap b) +
        cross Q a (s.swap b) * dot Q (hi b) (s.swap b) * cross Q a (s.swap b) *
          dot Q (lo a) (s.swap b)) := by
        rw [e3]
        simp only [mul_add, add_mul, mul_assoc]
    _ = -(-cross Q a (s.swap b) * dot Q (lo a) (s.swap b) +
        dot Q (hi b) (s.swap b) * (cross Q a (s.swap b) * cross Q a (s.swap b)) *
          dot Q (lo a) (s.swap b)) := by
        rw [e4, e]
        simp only [mul_assoc]
    _ = cross Q a (s.swap b) * dot Q (lo a) (s.swap b) := by
        rw [e2, mul_zero, zero_mul, add_zero, neg_mul, neg_neg]

include hab h1 h2 hQ' in
/-- For strands coloured `i`, `j`, `i` with `Q_{ji} = u + v`, the element `τ_a τ_{a+1} τ_a 1_s`
is an idempotent. -/
theorem braid_left_mul_self :
    cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s *
        (cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s) =
      cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s := by
  rw [← braid_left_factor Q hab s h1]
  exact mul_mul_mul_self_of_mul_eq
    (cross_mul_dot_lo_mul_self_of_eq Q (Seq.swap_pred_apply_lo_eq hab s h1))
    (braid_left_factor_swap Q hab s h1 h2 hQ')

include hab h1 h2 hQ in
/-- For strands coloured `i`, `j`, `i` with `Q_{ij} = u + v`, the element
`-τ_{a+1} τ_a τ_{a+1} 1_s` is an idempotent. -/
theorem braid_right_mul_self :
    -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) *
        -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) =
      -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) := by
  rw [← braid_right_factor Q hab s h1]
  exact mul_mul_mul_self_of_mul_eq
    (cross_mul_dot_lo_mul_self_of_eq Q (Seq.swap_succ_apply_lo_eq hab s h1))
    (braid_right_factor_swap Q hab s h1 h2 hQ)

include hab h1 h2 hQ in
/-- For strands coloured `i`, `j`, `i` with `Q_{ij} = u + v`, the elements `τ_a τ_{a+1} τ_a 1_s`
and `-τ_{a+1} τ_a τ_{a+1} 1_s` add up to `1_s`. -/
theorem braid_left_add_right :
    cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s +
        -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) = idem Q s := by
  rw [braid_of_linear Q hab s h1 h2 hQ, add_neg_cancel_comm]

include hab h1 h2 hQ hQ' in
/-- For strands coloured `i`, `j`, `i` with `Q_{ij} = Q_{ji} = u + v`, the idempotents
`τ_a τ_{a+1} τ_a 1_s` and `-τ_{a+1} τ_a τ_{a+1} 1_s` are orthogonal. -/
theorem braid_left_mul_right :
    cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s *
        -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) = 0 := by
  have e : -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) =
      idem Q s - cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s :=
    eq_sub_of_add_eq' (braid_left_add_right Q hab s h1 h2 hQ)
  rw [e, mul_sub, braid_left_mul_self Q hab s h1 h2 hQ', mul_assoc, cross_mul_idem, sub_self]

include hab h1 h2 hQ hQ' in
/-- For strands coloured `i`, `j`, `i` with `Q_{ij} = Q_{ji} = u + v`, the idempotents
`-τ_{a+1} τ_a τ_{a+1} 1_s` and `τ_a τ_{a+1} τ_a 1_s` are orthogonal. -/
theorem braid_right_mul_left :
    -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) *
        (cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s) = 0 := by
  have e : -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) =
      idem Q s - cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s :=
    eq_sub_of_add_eq' (braid_left_add_right Q hab s h1 h2 hQ)
  have e2 := idem_mul_cross Q a (s.swap a)
  rw [Seq.swap_swap] at e2
  rw [e, sub_mul, braid_left_mul_self Q hab s h1 h2 hQ', ← mul_assoc, ← mul_assoc, e2, sub_self]

section Degree

variable (c : I → I → ℤ)

include hab h1 in
/-- The crossing `τ_a τ_{a+1} x_{a+1} 1_{…jii…}` has degree `-(j · i)`. -/
theorem braid_left_factor_mem_grading :
    cross Q a (s.swap a) * (cross Q b (s.swap a) * dot Q (lo b) (s.swap a)) ∈
      grading c Q ν (-c (s (hi a)) (s (lo a))) := by
  have h3 := mul_mem_grading c Q ν (cross_mem_grading c Q ν a (s.swap a))
    (cross_mul_dot_lo_mem_grading Q c b (s.swap a) (Seq.swap_pred_apply_lo_eq hab s h1))
  rwa [Seq.swap_apply_lo, Seq.swap_apply_hi, add_zero] at h3

include hab h1 in
/-- If `i · i = -(i · j + j · i)`, the crossing `τ_{a+1} τ_a 1_s` has degree `j · i`. -/
theorem braid_left_factor_swap_mem_grading
    (hc : c (s (lo a)) (s (lo a)) = -(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a)))) :
    cross Q b (s.swap a) * cross Q a s ∈ grading c Q ν (c (s (hi a)) (s (lo a))) := by
  have h3 := mul_mem_grading c Q ν (cross_mem_grading c Q ν b (s.swap a))
    (cross_mem_grading c Q ν a s)
  have e1 : (s.swap a) (lo b) = s (lo a) := by rw [lo_eq_hi_of_succ hab, Seq.swap_apply_hi]
  have e2 : (s.swap a) (hi b) = s (lo a) := by
    rw [← Seq.swap_pred_apply_lo_eq hab s h1, e1]
  rw [e1, e2, hc] at h3
  have e3 : -(-(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a)))) +
      -c (s (lo a)) (s (hi a)) = c (s (hi a)) (s (lo a)) := by ring
  rwa [e3] at h3

include hab h1 in
/-- The crossing `-τ_{a+1} τ_a x_a 1_{…iij…}` has degree `-(i · j)`. -/
theorem braid_right_factor_mem_grading :
    -cross Q b (s.swap b) * (cross Q a (s.swap b) * dot Q (lo a) (s.swap b)) ∈
      grading c Q ν (-c (s (lo a)) (s (hi a))) := by
  have h3 := mul_mem_grading c Q ν
    (Submodule.neg_mem _ (cross_mem_grading c Q ν b (s.swap b)))
    (cross_mul_dot_lo_mem_grading Q c a (s.swap b) (Seq.swap_succ_apply_lo_eq hab s h1))
  rwa [Seq.swap_apply_lo, Seq.swap_apply_hi, add_zero, ← h1, lo_eq_hi_of_succ hab] at h3

include hab h1 in
/-- If `i · i = -(i · j + j · i)`, the crossing `τ_a τ_{a+1} 1_s` has degree `i · j`. -/
theorem braid_right_factor_swap_mem_grading
    (hc : c (s (lo a)) (s (lo a)) = -(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a)))) :
    cross Q a (s.swap b) * cross Q b s ∈ grading c Q ν (c (s (lo a)) (s (hi a))) := by
  have h3 := mul_mem_grading c Q ν (cross_mem_grading c Q ν a (s.swap b))
    (cross_mem_grading c Q ν b s)
  have e1 : (s.swap b) (lo a) = s (lo a) :=
    Seq.swap_apply_of_ne s (fun h => by have := congrArg Fin.val h; simp at this; omega)
      (fun h => by have := congrArg Fin.val h; simp at this; omega)
  have e2 : (s.swap b) (hi a) = s (lo a) := by
    rw [← Seq.swap_succ_apply_lo_eq hab s h1, e1]
  rw [e1, e2, hc, ← h1, lo_eq_hi_of_succ hab] at h3
  have e3 : -(-(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a)))) +
      -c (s (hi a)) (s (lo a)) = c (s (lo a)) (s (hi a)) := by ring
  rwa [e3] at h3

include hab h1 in
/-- If `i · i = -(i · j + j · i)`, the idempotent `τ_a τ_{a+1} τ_a 1_s` has degree `0`. -/
theorem braid_left_mem_grading
    (hc : c (s (lo a)) (s (lo a)) = -(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a)))) :
    cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s ∈ grading c Q ν 0 := by
  have h3 := mul_mem_grading c Q ν (braid_left_factor_mem_grading Q hab s h1 c)
    (braid_left_factor_swap_mem_grading Q hab s h1 c hc)
  rwa [braid_left_factor Q hab s h1, neg_add_cancel] at h3

include hab h1 in
/-- If `i · i = -(i · j + j · i)`, the idempotent `-τ_{a+1} τ_a τ_{a+1} 1_s` has degree `0`. -/
theorem braid_right_mem_grading
    (hc : c (s (lo a)) (s (lo a)) = -(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a)))) :
    -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) ∈ grading c Q ν 0 := by
  have h3 := mul_mem_grading c Q ν (braid_right_factor_mem_grading Q hab s h1 c)
    (braid_right_factor_swap_mem_grading Q hab s h1 c hc)
  rwa [braid_right_factor Q hab s h1, neg_add_cancel] at h3

end Degree

end Braid

end KLRAlgebra

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

namespace K0

open KTheory.GradedK0 IdemModule

/-- Khovanov–Lauda, Proposition 2.13: for a sequence `s` whose strands `a`, `a + 1`, `a + 2` are
coloured `i`, `j`, `i` with `Q_{ij} = Q_{ji} = u + v` and `i · i = -(i · j + j · i)`, the module
`R(ν) 1_s {m}` is the direct sum of `R(ν) τ_a x_a 1_{…iij…} {m + i · j}` and
`R(ν) τ_{a+1} x_{a+1} 1_{…jii…} {m + j · i}`. -/
theorem ofMatrix_idem_eq_add_of_braid {ν : Multiset I} {a b : Fin (Multiset.card ν - 1)}
    (hab : b.1 = a.1 + 1) (s : Seq ν) (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q (s (hi a)) (s (lo a)) = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hc : c (s (lo a)) (s (lo a)) = -(c (s (lo a)) (s (hi a)) + c (s (hi a)) (s (lo a))))
    (m : ℤ) :
    (ofMatrix (fun _ : Unit => m) (Matrix.of fun _ _ : Unit => idem Q s)
        (single_mul_single (idem_mul_idem Q s))
        (IsHomog.single (idem_mem_grading c Q ν s) m) : K₀ c Q ν) =
      ofMatrix (fun _ : Unit => m + c (s (lo a)) (s (hi a)))
          (Matrix.of fun _ _ : Unit => cross Q a (s.swap b) * dot Q (lo a) (s.swap b))
          (single_mul_single (cross_mul_dot_lo_mul_self_of_eq Q
            (Seq.swap_succ_apply_lo_eq hab s h1)))
          (IsHomog.single (cross_mul_dot_lo_mem_grading Q c a (s.swap b)
            (Seq.swap_succ_apply_lo_eq hab s h1)) (m + c (s (lo a)) (s (hi a)))) +
        ofMatrix (fun _ : Unit => m + c (s (hi a)) (s (lo a)))
          (Matrix.of fun _ _ : Unit => cross Q b (s.swap a) * dot Q (lo b) (s.swap a))
          (single_mul_single (cross_mul_dot_lo_mul_self_of_eq Q
            (Seq.swap_pred_apply_lo_eq hab s h1)))
          (IsHomog.single (cross_mul_dot_lo_mem_grading Q c b (s.swap a)
            (Seq.swap_pred_apply_lo_eq hab s h1)) (m + c (s (hi a)) (s (lo a)))) := by
  have hE1 := braid_left_mul_self Q hab s h1 h2 hQ'
  have hE2 := braid_right_mul_self Q hab s h1 h2 hQ
  have hd1 := braid_left_mem_grading Q hab s h1 c hc
  have hd2 := braid_right_mem_grading Q hab s h1 c hc
  have hsum := braid_left_add_right Q hab s h1 h2 hQ
  have hs1 : (cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s +
      -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s)) *
      (cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s +
      -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s)) =
      cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s +
      -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) := by
    rw [hsum, idem_mul_idem]
  have hs2 : cross Q a (s.swap a) * cross Q b (s.swap a) * cross Q a s +
      -(cross Q b (s.swap b) * cross Q a (s.swap b) * cross Q b s) ∈ grading c Q ν 0 := by
    rw [hsum]
    exact idem_mem_grading c Q ν s
  have e1 := ofIdem_single_add hE1 hE2 (braid_left_mul_right Q hab s h1 h2 hQ hQ')
    (braid_right_mul_left Q hab s h1 h2 hQ hQ') hd1 hd2 hs1 hs2 m
  have e2 : ofIdem (Datum.single _ hE1 hd1 m) =
      ofIdem (Datum.single (cross Q b (s.swap a) * dot Q (lo b) (s.swap a))
        (cross_mul_dot_lo_mul_self_of_eq Q (Seq.swap_pred_apply_lo_eq hab s h1))
        (cross_mul_dot_lo_mem_grading Q c b (s.swap a) (Seq.swap_pred_apply_lo_eq hab s h1))
        (m + c (s (hi a)) (s (lo a)))) := by
    refine ofIdem_eq_of_equivalent
      ⟨Matrix.of fun _ _ =>
          cross Q a (s.swap a) * (cross Q b (s.swap a) * dot Q (lo b) (s.swap a)),
        Matrix.of fun _ _ => cross Q b (s.swap a) * cross Q a s, fun _ _ => ?_, fun _ _ => ?_,
        ?_, ?_⟩
    · have h3 := braid_left_factor_mem_grading Q hab s h1 c
      change _ ∈ grading c Q ν (m - (m + c (s (hi a)) (s (lo a))))
      rwa [sub_add_cancel_left]
    · have h3 := braid_left_factor_swap_mem_grading Q hab s h1 c hc
      change _ ∈ grading c Q ν (m + c (s (hi a)) (s (lo a)) - m)
      rwa [add_sub_cancel_left]
    · exact Matrix.ext fun _ _ => by
        simpa [Matrix.mul_apply, Datum.single] using braid_left_factor Q hab s h1
    · exact Matrix.ext fun _ _ => by
        simpa [Matrix.mul_apply, Datum.single] using braid_left_factor_swap Q hab s h1 h2 hQ'
  have e3 : ofIdem (Datum.single _ hE2 hd2 m) =
      ofIdem (Datum.single (cross Q a (s.swap b) * dot Q (lo a) (s.swap b))
        (cross_mul_dot_lo_mul_self_of_eq Q (Seq.swap_succ_apply_lo_eq hab s h1))
        (cross_mul_dot_lo_mem_grading Q c a (s.swap b) (Seq.swap_succ_apply_lo_eq hab s h1))
        (m + c (s (lo a)) (s (hi a)))) := by
    refine ofIdem_eq_of_equivalent
      ⟨Matrix.of fun _ _ =>
          -cross Q b (s.swap b) * (cross Q a (s.swap b) * dot Q (lo a) (s.swap b)),
        Matrix.of fun _ _ => cross Q a (s.swap b) * cross Q b s, fun _ _ => ?_, fun _ _ => ?_,
        ?_, ?_⟩
    · have h3 := braid_right_factor_mem_grading Q hab s h1 c
      change _ ∈ grading c Q ν (m - (m + c (s (lo a)) (s (hi a))))
      rwa [sub_add_cancel_left]
    · have h3 := braid_right_factor_swap_mem_grading Q hab s h1 c hc
      change _ ∈ grading c Q ν (m + c (s (lo a)) (s (hi a)) - m)
      rwa [add_sub_cancel_left]
    · exact Matrix.ext fun _ _ => by
        simpa [Matrix.mul_apply, Datum.single] using braid_right_factor Q hab s h1
    · exact Matrix.ext fun _ _ => by
        simpa [Matrix.mul_apply, Datum.single] using
          braid_right_factor_swap Q hab s h1 h2 hQ
  rw [e2, e3] at e1
  exact (ofIdem_single_congr hsum.symm (idem_mul_idem Q s) (idem_mem_grading c Q ν s) hs1 hs2
    m).trans (e1.trans (add_comm _ _))

end K0

end KLRAlgebra
