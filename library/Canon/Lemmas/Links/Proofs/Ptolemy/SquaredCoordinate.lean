/-
The squared bracket of an edge of a decorated complex of tetrahedra is the squared Ptolemy
coordinate of the cosets of its two vectors.
-/
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.Published.Ptolemy.SquaredCoordinate
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration

/-!
# Squared brackets and squared Ptolemy coordinates

`Published.Ptolemy.sqCoordinate` is a function of cosets of the group `N` of upper unitriangular
matrices in `SL(n, ℂ)` modulo signs, while `SpineCalculus.TetComplex.Decoration.sqBracket` is given
by vectors of the plane at the ends of an edge. For `n = 2` the coset `a N` corresponds to the
vector `a e₁`, which is defined up to sign; this is a bijection between the cosets and the non-zero
vectors up to sign. Under it the two numbers are equal.

## Main definitions

* `Published.Links.SquaredCoordinate.vectorCoset`: the coset of a non-zero vector.

## Main results

* `Published.Links.SquaredCoordinate.vectorCoset_surjective`, `vectorCoset_eq_iff`: the cosets are
  the non-zero vectors up to sign.
* `Published.Links.SquaredCoordinate.sqBracket_eq_sqCoordinate`: the two numbers are equal for
  non-zero vectors.
* `Published.Links.SquaredCoordinate.sqBracket_eq_zero`: the squared bracket is `0` if one of the
  vectors is `0`.
-/

open Matrix MatrixGroups QuantumHyperbolic Published.Ptolemy

noncomputable section

namespace Published.Links.SquaredCoordinate

/-- A matrix of determinant one is upper unitriangular exactly when its first column is the first
basis vector. -/
theorem mem_unipotentSubgroup_iff_col {c : SL(2, ℂ)} :
    c ∈ Ptolemy.unipotentSubgroup 2 ↔ c.1.col 0 = Pi.single 0 1 := by
  rw [Ptolemy.mem_unipotentSubgroup_iff]
  constructor
  · intro h
    exact funext (Fin.forall_fin_two.2 ⟨h 0 two_pos 0 le_rfl, h 0 two_pos 1 zero_le_one⟩)
  · intro h
    have h0 : c.1 0 0 = 1 := congrFun h 0
    have h1 : c.1 1 0 = 0 := congrFun h 1
    have h2 := c.2
    rw [det_fin_two, h0, h1, one_mul, mul_zero, sub_zero] at h2
    intro j hj r hr
    interval_cases j <;> fin_cases r
    · exact h0
    · exact h1
    · exact absurd hr (by decide)
    · exact h2

/-- Two matrices of determinant one differ by an upper unitriangular matrix on the right exactly
when they have the same first column. -/
theorem inv_mul_mem_unipotentSubgroup_iff {a b : SL(2, ℂ)} :
    a⁻¹ * b ∈ Ptolemy.unipotentSubgroup 2 ↔ b.1.col 0 = a.1.col 0 := by
  rw [mem_unipotentSubgroup_iff_col, ← mulVec_single_one, ← mulVec_single_one,
    ← mulVec_single_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
  constructor
  · intro h
    conv_rhs => rw [← h, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, one_mulVec]

/-- Two matrices have the same coset of `N` in `PSL(2, ℂ)` exactly when their first columns agree
up to sign. -/
theorem coset_eq_iff {a b : SL(2, ℂ)} :
    coset a = coset b ↔ b.1.col 0 = a.1.col 0 ∨ b.1.col 0 = -a.1.col 0 := by
  constructor
  · intro h
    obtain ⟨c, rfl, hc, hc'⟩ := exists_mul_eq h
    have h1 : (a * c).1.col 0 = c 0 0 • a.1.col 0 := by
      ext i
      simp [SpecialLinearGroup.coe_mul, mul_apply, hc 1 0 (by decide), mul_comm]
    exact (sq_eq_one_iff.1 (hc' 0)).imp (fun h => by rw [h1, h, one_smul])
      fun h => by rw [h1, h, neg_one_smul]
  · have hmk : ∀ b : SL(2, ℂ), b.1.col 0 = a.1.col 0 → coset a = coset b := fun b h =>
      QuotientGroup.eq.2 ⟨a⁻¹ * b, inv_mul_mem_unipotentSubgroup_iff.2 h, rfl⟩
    rintro (h | h)
    · exact hmk b h
    · have hneg : (QuotientGroup.mk (-b) : SL(2, ℂ) ⧸ signs 2) = QuotientGroup.mk b :=
        QuotientGroup.eq.2 (.inr (by rw [inv_neg, neg_mul, inv_mul_cancel]; rfl))
      exact (hmk (-b) ((congrArg Neg.neg h).trans (neg_neg _))).trans
        (congrArg QuotientGroup.mk hneg)

/-- A non-zero vector of the plane is the first column of a matrix of determinant one. -/
theorem exists_col_eq {p : Fin 2 → ℂ} (hp : p ≠ 0) : ∃ a : SL(2, ℂ), a.1.col 0 = p := by
  by_cases h : p 0 = 0
  · have h' : p 1 ≠ 0 := fun h' => hp (funext (Fin.forall_fin_two.2 ⟨h, h'⟩))
    exact ⟨⟨!![p 0, -(p 1)⁻¹; p 1, 0], by simp [det_fin_two_of, h']⟩,
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
  · exact ⟨⟨!![p 0, 0; p 1, (p 0)⁻¹], by simp [det_fin_two_of, h]⟩,
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩

/-- The coset of `N` in `PSL(2, ℂ)` of a non-zero vector `p`: that of the matrices of determinant
one with first column `p`. -/
def vectorCoset (p : {p : Fin 2 → ℂ // p ≠ 0}) : (SL(2, ℂ) ⧸ signs 2) ⧸ unipotentModSigns 2 :=
  coset (exists_col_eq p.2).choose

/-- The coset of the first column of a matrix is the coset of the matrix. -/
theorem vectorCoset_eq {p : {p : Fin 2 → ℂ // p ≠ 0}} {a : SL(2, ℂ)} (ha : a.1.col 0 = p) :
    vectorCoset p = coset a :=
  coset_eq_iff.2 (.inl (ha.trans (exists_col_eq p.2).choose_spec.symm))

/-- Two non-zero vectors have the same coset exactly when they agree up to sign. -/
theorem vectorCoset_eq_iff {p q : {p : Fin 2 → ℂ // p ≠ 0}} :
    vectorCoset p = vectorCoset q ↔ q.1 = p.1 ∨ q.1 = -p.1 := by
  rw [vectorCoset, vectorCoset, coset_eq_iff, (exists_col_eq p.2).choose_spec,
    (exists_col_eq q.2).choose_spec]

/-- Every coset is that of a non-zero vector. -/
theorem vectorCoset_surjective : Function.Surjective vectorCoset := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  have ha : a.1.col 0 ≠ 0 := fun h => by
    have h0 : a.1 0 0 = 0 := congrFun h 0
    have h1 : a.1 1 0 = 0 := congrFun h 1
    have h2 := a.2
    rw [det_fin_two, h0, h1, zero_mul, mul_zero, sub_zero] at h2
    exact zero_ne_one h2
  exact ⟨⟨_, ha⟩, vectorCoset_eq rfl⟩

/-- The squared Ptolemy coordinate of the cosets of two non-zero vectors, the second one moved by
an element of `PSL(2, ℂ)`, is the squared determinant of the vectors. -/
theorem sqCoordinate_vectorCoset (g : PSL(2, ℂ)) (p q : {p : Fin 2 → ℂ // p ≠ 0}) :
    sqCoordinate ![vectorCoset p, pslEquiv g • vectorCoset q] ![1, 1] sum_edge =
      det2 p (moveVec g q) ^ 2 := by
  obtain ⟨a, ha⟩ := exists_col_eq p.2
  obtain ⟨b, hb⟩ := exists_col_eq q.2
  have hg : pslEquiv g • vectorCoset q = coset (Quotient.out g * b) := by
    rw [vectorCoset_eq hb]
    conv_lhs => rw [← QuotientGroup.out_eq' g]
    rfl
  rw [hg, vectorCoset_eq ha, sqCoordinate_edge, ← ha, ← hb, moveVec, ← mulVec_single_one b.1,
    mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mulVec_single_one, det2]
  exact congrArg (fun x => (_ - x) ^ 2) (mul_comm _ _)

variable {K : SpineCalculus.TetComplex} (D : K.Decoration) {e : K.Edge} {u v : K.Vertex}

/-- The squared bracket `SpineCalculus.TetComplex.Decoration.sqBracket` of an edge from `u` to `v`
with non-zero vectors at its ends is the squared Ptolemy coordinate
`Published.Ptolemy.sqCoordinate` of the coset at `u` and the coset at `v` transported along the
edge. -/
theorem sqBracket_eq_sqCoordinate (h : K.ends e = s(u, v)) (hu : D.point u ≠ 0)
    (hv : D.point v ≠ 0) :
    D.sqBracket e =
      sqCoordinate ![vectorCoset ⟨D.point u, hu⟩,
        pslEquiv (D.value e u) • vectorCoset ⟨D.point v, hv⟩] ![1, 1] sum_edge := by
  rw [sqCoordinate_vectorCoset, D.sqBracket_eq h]

/-- If the vector at an end of an edge is `0`, so that it has no coset, then the squared bracket of
the edge is `0`. -/
theorem sqBracket_eq_zero (hu : u ∈ K.ends e) (h : D.point u = 0) : D.sqBracket e = 0 := by
  obtain ⟨v, hv⟩ := hu
  rw [D.sqBracket_eq hv, h, det2, Pi.zero_apply, Pi.zero_apply, zero_mul, zero_mul, sub_zero,
    zero_pow two_ne_zero]

end Published.Links.SquaredCoordinate
