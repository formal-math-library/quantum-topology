import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KLR.DoubleCrossing
import Mathlib.Algebra.Ring.GeomSum

/-!
# The correction of the braid relation as a divided difference

The correction term of the braid relation of `KLRAlgebra Q ν` on strands coloured `i j i` is
`KLRAlgebra.divDiff (Q i j)` at the dots of the three strands. This file shows that it is the
divided difference of `Q i j` in its first variable: its product with `x_a - x_{a+2}` is
`Q i j (x_a, x_{a+1}) - Q i j (x_{a+2}, x_{a+1})` (`KLRAlgebra.braid_sub_mul_dot_sub`). It
records the values for `Q i j = u² + v`, `u + v²` and `u v`, which are `x_a + x_{a+2}`, `1_s`
and `x_{a+1}`; they tell the two variables of `Q i j` apart. For two colours `0`, `1` with
`Q 0 1 = u² + v` and `Q 1 0 = u + v²` over `ℤ`, a one-dimensional representation of `R(2i + j)`
(`KLRAlgebra.sqAddEdgePoint`) shows that the correction `x_a + x_{a+2}` on the sequence `0 1 0`
is not `2 x_a` (`KLRAlgebra.braid_sq_add_ne_two_smul_dot`).
-/

universe u v

open Finset

namespace KLRAlgebra

section Eval

variable {k : Type v} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- `divDiff p e x y z` is the divided difference `(p(x, y) - p(z, y)) / (x - z)`: for commuting
`x`, `y`, `z` its product with `x - z` is `p(x, y) - p(z, y)`. -/
theorem divDiff_mul_sub (p : MvPolynomial (Fin 2) k) (e : A) {x y z : A} (hxz : Commute x z)
    (hxy : Commute x y) (hzy : Commute z y) :
    divDiff p e x y z * (x - z) = evalTwo p e x y - evalTwo p e z y := by
  unfold divDiff evalTwo
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, ← smul_sub]
  congr 1
  have hy : Commute (y ^ m 1) (x - z) := (hxy.symm.pow_left _).sub_right (hzy.symm.pow_left _)
  calc (∑ j ∈ range (m 0), e * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1) * (x - z)
      = e * ((∑ j ∈ range (m 0), x ^ j * z ^ (m 0 - 1 - j)) * (x - z)) * y ^ m 1 := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc _ (y ^ m 1), hy.eq]
        simp only [mul_assoc]
    _ = e * x ^ m 0 * y ^ m 1 - e * z ^ m 0 * y ^ m 1 := by
        rw [Commute.geom_sum₂_mul hxz, mul_sub, sub_mul]

/-- The divided difference of `u²` in the first variable is `x + z`. -/
theorem divDiff_X_zero_sq (e x y z : A) :
    divDiff (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) e x y z = e * z + e * x := by
  have := divDiff_monomial (k := k) (Finsupp.single 0 2) 1 e x y z
  simpa [MvPolynomial.X_pow_eq_monomial, Finset.sum_range_succ] using this

/-- The divided difference of `v²` in the first variable vanishes. -/
theorem divDiff_X_one_sq (e x y z : A) :
    divDiff (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) k) e x y z = 0 := by
  have := divDiff_monomial (k := k) (Finsupp.single 1 2) 1 e x y z
  simpa [MvPolynomial.X_pow_eq_monomial] using this

/-- The divided difference of `u v` in the first variable is `y`. -/
theorem divDiff_X_zero_mul_X_one (e x y z : A) :
    divDiff (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) e x y z = e * y := by
  have := divDiff_monomial (k := k) (Finsupp.single 0 1 + Finsupp.single 1 1) 1 e x y z
  simpa [MvPolynomial.X, MvPolynomial.monomial_mul] using this

end Eval

section Braid

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- The braid relation for strands coloured `i j i` when `Q i j = u² + v`: the correction is
`x_a + x_{a+2}`. -/
theorem braid_of_sq_add {a b : Fin (Multiset.card ν - 1)} {s : Seq ν} (hab : b.1 = a.1 + 1)
    (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s =
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s +
        (dot Q (lo a) s + dot Q (hi b) s) := by
  rw [braid_of_eq Q hab h1 h2, hQ, divDiff_add, divDiff_X_zero_sq, divDiff_X_one, add_zero,
    idem_mul_dot, idem_mul_dot, add_comm (dot Q (hi b) s)]

/-- The braid relation for strands coloured `i j i` when `Q i j = u + v²`: the correction is
`1_s`. -/
theorem braid_of_add_sq {a b : Fin (Multiset.card ν - 1)} {s : Seq ν} (hab : b.1 = a.1 + 1)
    (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s =
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s + idem Q s := by
  rw [braid_of_eq Q hab h1 h2, hQ, divDiff_add, divDiff_X_zero, divDiff_X_one_sq, add_zero]

/-- The braid relation for strands coloured `i j i` when `Q i j = u v`: the correction is
`x_{a+1}`, the dot on the middle strand. -/
theorem braid_of_mul {a b : Fin (Multiset.card ν - 1)} {s : Seq ν} (hab : b.1 = a.1 + 1)
    (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 * MvPolynomial.X 1) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s =
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s + dot Q (hi a) s := by
  rw [braid_of_eq Q hab h1 h2, hQ, divDiff_X_zero_mul_X_one, idem_mul_dot]

/-- The correction of the braid relation for strands coloured `i j i` is the divided difference
of `Q i j` in its first variable: times `x_a - x_{a+2}`, the difference of the two sides of the
braid relation is `Q i j (x_a, x_{a+1}) - Q i j (x_{a+2}, x_{a+1})`. -/
theorem braid_sub_mul_dot_sub {a b : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (hab : b.1 = a.1 + 1) (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a)) :
    (cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s -
        cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s) *
        (dot Q (lo a) s - dot Q (hi b) s) =
      evalTwo (Q (s (lo a)) (s (hi a))) (idem Q s) (dot Q (lo a) s) (dot Q (hi a) s) -
        evalTwo (Q (s (lo a)) (s (hi a))) (idem Q s) (dot Q (hi b) s) (dot Q (hi a) s) := by
  rw [braid_of_eq Q hab h1 h2, add_sub_cancel_left]
  exact divDiff_mul_sub _ _ (dot_mul_dot_comm Q _ _ s) (dot_mul_dot_comm Q _ _ s)
    (dot_mul_dot_comm Q _ _ s)

end Braid

section Point

/-- The values of the three dots in the one-dimensional representation `sqAddEdgePoint`: `1` on
the first strand and `-1` on the other two. -/
def sqAddEdgeDot (b : Fin (Multiset.card edgeNu)) : ℤ := if b.1 = 0 then 1 else -1

/-- The images of the idempotents in the one-dimensional representation `sqAddEdgePoint`: `1`
for the sequence `0 1 0`, and `0` for the other two. -/
def sqAddEdgeIdem (s : Seq edgeNu) : ℤ := if (edgePos s).1 = 1 then 1 else 0

theorem edgeCol_one_lo_ne_hi : ∀ a : Fin (Multiset.card edgeNu - 1),
    edgeCol ⟨1, by decide⟩ (lo a) ≠ edgeCol ⟨1, by decide⟩ (hi a) := by
  decide

theorem edgeCol_one_of_val_eq_zero : ∀ a : Fin (Multiset.card edgeNu - 1), a.1 = 0 →
    edgeCol ⟨1, by decide⟩ (lo a) = 0 ∧ edgeCol ⟨1, by decide⟩ (hi a) = 1 := by
  decide

theorem edgeCol_one_of_val_ne_zero : ∀ a : Fin (Multiset.card edgeNu - 1), a.1 ≠ 0 →
    edgeCol ⟨1, by decide⟩ (lo a) = 1 ∧ edgeCol ⟨1, by decide⟩ (hi a) = 0 ∧
      sqAddEdgeDot (lo a) = -1 ∧ sqAddEdgeDot (hi a) = -1 := by
  decide

theorem sqAddEdgeDot_of_val_eq_zero : ∀ a b : Fin (Multiset.card edgeNu - 1), a.1 = 0 →
    b.1 = a.1 + 1 → sqAddEdgeDot (lo a) = 1 ∧ sqAddEdgeDot (hi a) = -1 ∧
      sqAddEdgeDot (hi b) = -1 := by
  decide

variable (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ)
  (hQ : Q 0 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
  (hQ' : Q 1 0 = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2)

include hQ hQ' in
theorem sqAddEdgePoint_rel ⦃p q : FreeAlgebra ℤ (Gen edgeNu)⦄ (h : Rel Q edgeNu p q) :
    FreeAlgebra.lift ℤ (genMap sqAddEdgeIdem sqAddEdgeDot (fun _ => 0)) p =
      FreeAlgebra.lift ℤ (genMap sqAddEdgeIdem sqAddEdgeDot (fun _ => 0)) q := by
  have hc := edgeCol_edgePos
  have hpos : ∀ s : Seq edgeNu, (edgePos s).1 = 1 → edgePos s = ⟨1, by decide⟩ :=
    fun s h1 => Fin.ext h1
  have hne : ∀ (s : Seq edgeNu) (a : Fin (Multiset.card edgeNu - 1)), (edgePos s).1 = 1 →
      s (lo a) ≠ s (hi a) := by
    intro s a h1
    rw [hc, hc, hpos s h1]
    exact edgeCol_one_lo_ne_hi a
  have hE' : ∀ s t : Seq edgeNu, s ≠ t → sqAddEdgeIdem s * sqAddEdgeIdem t = 0 := by
    intro s t hst
    unfold sqAddEdgeIdem
    split_ifs with h1 h2
    · exact absurd (edgePos_bijective.1 ((hpos s h1).trans (hpos t h2).symm)) hst
    all_goals simp
  have hε : ∑ s : Seq edgeNu, sqAddEdgeIdem s = 1 := by
    refine (Fintype.sum_eq_single (f := sqAddEdgeIdem) (edgeSeq ⟨1, by decide⟩)
      fun t ht => ?_).trans (by unfold sqAddEdgeIdem; rw [edgePos_edgeSeq]; rfl)
    unfold sqAddEdgeIdem
    rw [if_neg]
    intro h1
    exact ht (by rw [← edgeSeq_edgePos t, hpos t h1])
  have hzero : ∀ s : Seq edgeNu, ¬ (edgePos s).1 = 1 → sqAddEdgeIdem s = 0 := fun s h1 => by
    unfold sqAddEdgeIdem; rw [if_neg h1]
  have hone : ∀ s : Seq edgeNu, (edgePos s).1 = 1 → sqAddEdgeIdem s = 1 := fun s h1 => by
    unfold sqAddEdgeIdem; rw [if_pos h1]
  have := genMap_rel Q sqAddEdgeIdem sqAddEdgeDot (fun _ => (0 : ℤ)) 1
    (fun s => by unfold sqAddEdgeIdem; split_ifs <;> simp) hE' hε
    (fun _ _ => mul_comm _ _) (fun _ _ => by simp)
    (fun _ _ _ => by rw [mul_comm (sqAddEdgeDot _)]) (fun _ _ _ => by simp)
    (fun a s _ => by
      rw [zero_mul, zero_mul]
      by_cases h1 : (edgePos s).1 = 1
      · rw [hone s h1, hc s (lo a), hc s (hi a), hpos s h1]
        by_cases ha : a.1 = 0
        · obtain ⟨e0, e1⟩ := edgeCol_one_of_val_eq_zero a ha
          obtain ⟨d0, d1, -⟩ :=
            sqAddEdgeDot_of_val_eq_zero a ⟨1, by decide⟩ ha (by simp [ha])
          rw [e0, e1, hQ, evalTwo_add, evalTwo_X_zero_sq, evalTwo_X_one, d0, d1]
          norm_num
        · obtain ⟨e0, e1, d0, d1⟩ := edgeCol_one_of_val_ne_zero a ha
          rw [e0, e1, hQ', evalTwo_add, evalTwo_X_zero, evalTwo_X_one_sq, d0, d1]
          norm_num
      · rw [evalTwo_eq_mul, hzero s h1, zero_mul])
    (fun _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun a s h' => by
      have h1 : ¬ (edgePos s).1 = 1 := fun h1 => hne s a h1 h'
      simp [hzero s h1])
    (fun a s h' => by
      have h1 : ¬ (edgePos s).1 = 1 := fun h1 => hne s a h1 h'
      simp [hzero s h1])
    (fun _ _ _ _ _ => by simp)
    (fun a b s hab _ _ => by
      simp only [zero_mul, zero_add]
      by_cases h1 : (edgePos s).1 = 1
      · have ha : a.1 = 0 := by
          have hb := b.2
          have hcard : Multiset.card edgeNu = 3 := rfl
          omega
        obtain ⟨e0, e1⟩ := edgeCol_one_of_val_eq_zero a ha
        obtain ⟨d0, d1, d2⟩ := sqAddEdgeDot_of_val_eq_zero a b ha hab
        rw [hone s h1, hc s (lo a), hc s (hi a), hpos s h1, e0, e1, hQ, divDiff_add,
          divDiff_X_zero_sq, divDiff_X_one, d0, d2]
        norm_num
      · rw [divDiff_eq_mul, hzero s h1, zero_mul]) h
  simpa using this

/-- A one-dimensional representation of `R(2i + j)` over `ℤ` for a matrix with
`Q 0 1 = u² + v` and `Q 1 0 = u + v²`: the idempotent of the sequence `0 1 0` goes to `1`, its
three dots to `1`, `-1`, `-1`, and the other idempotents and the crossings to `0`. -/
noncomputable def sqAddEdgePoint : KLRAlgebra Q edgeNu →ₐ[ℤ] ℤ :=
  lift Q _ (sqAddEdgePoint_rel Q hQ hQ')

include hQ hQ' in
/-- In `R(2i + j)` over `ℤ`, for a matrix with `Q 0 1 = u² + v` and `Q 1 0 = u + v²`, the two
sides of the braid relation on the sequence `0 1 0` do not differ by `2 x_a`, the value at
`x_a` of the derivative of `u² + v` in `u`: the correction `x_a + x_{a+2}` is a divided
difference, not a derivative. -/
theorem braid_sq_add_ne_two_smul_dot (a b : Fin (Multiset.card edgeNu - 1)) (s : Seq edgeNu)
    (hab : b.1 = a.1 + 1) (h1 : s (lo a) = s (hi b)) (h2 : s (lo a) ≠ s (hi a)) :
    cross Q a ((s.swap a).swap b) * cross Q b (s.swap a) * cross Q a s ≠
      cross Q b ((s.swap b).swap a) * cross Q a (s.swap b) * cross Q b s +
        2 • dot Q (lo a) s := by
  intro h
  have ha : a.1 = 0 := by
    have hb := b.2
    have hcard : Multiset.card edgeNu = 3 := rfl
    omega
  have hp : (edgePos s).1 = 1 := by
    have key : ∀ (p : Fin (Multiset.card edgeNu)) (a b : Fin (Multiset.card edgeNu - 1)),
        a.1 = 0 → b.1 = a.1 + 1 → edgeCol p (lo a) = edgeCol p (hi b) →
        edgeCol p (lo a) ≠ edgeCol p (hi a) → p.1 = 1 := by decide
    refine key (edgePos s) a b ha hab ?_ ?_
    · rw [← edgeCol_edgePos, ← edgeCol_edgePos]; exact h1
    · rw [← edgeCol_edgePos, ← edgeCol_edgePos]; exact h2
  have h3 := congrArg (sqAddEdgePoint Q hQ hQ') h
  simp only [sqAddEdgePoint, map_add, map_mul, map_nsmul, lift_dot, lift_cross, genMap,
    zero_mul, mul_zero, zero_add] at h3
  unfold sqAddEdgeIdem sqAddEdgeDot at h3
  rw [if_pos hp, if_pos (by simp [ha])] at h3
  norm_num at h3

end Point

end KLRAlgebra
