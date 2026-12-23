/-
Cancellation of a matching in the graded part of a differential with two degrees.
-/
import Canon.Lemmas.Homology.EquivariantEquiv
import Canon.Lemmas.Homology.HomogeneousPart
import Mathlib.Data.Matrix.Block

/-!
# Cancellation in the associated graded complex

Let `A` be a square matrix with `A * A = 0` on based generators with a degree, all of whose
entries keep the degree or change it by a fixed `a`, and let a matching of generators with unit
entries join generators of one degree.  Cancelling the matching in `A` leaves a matrix `B`.  This
file shows that the homology of the part of degree zero of `A` and that of `B` are equivalent,
compatibly with a second grading, with the parts of degree `a` of the two matrices and with
operators that are block diagonal for the matching.  For the complex of an annular diagram the
part of degree zero is the sutured annular complex, the part of degree `a` gives `v₋₂`, and the
block diagonal operators are `e` and `f`.

The identity `A * P = P * B` for the projection `P` of the cancellation says that the matrix with
blocks `A`, `P`, `0`, `-B` squares to zero; its two parts give the identities that are needed.

## Main results

* `Cancellation.projMatrix`: the matrix of the projection of the cancellation.
* `Cancellation.IsGradedMatching`: the hypotheses.
* `Cancellation.IsGradedMatching.homologyEquivOver`: the equivalence, for operators that the
  projection intertwines up to boundaries.
* `Cancellation.IsGradedMatching.proj_shift_sub_mem`,
  `Cancellation.IsGradedMatching.proj_comm_of_blockDiag`: the parts of degree `a`, and block
  diagonal operators, are such operators.
-/

open LinearMap Matrix HomogeneousPart

namespace Cancellation

variable {R : Type*} [CommRing R] {G K W Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

section Cone

variable [Fintype G] [Fintype W]

omit [Fintype G] [Fintype W] in
/-- A part of a block matrix is the block matrix of the parts. -/
theorem part_fromBlocks (dG : G → Γ) (dW : W → Γ) (t : Γ) (A : Matrix G G R) (P : Matrix G W R)
    (B : Matrix W W R) :
    part (Sum.elim dG dW) t (Matrix.fromBlocks A P 0 (-B)) =
      Matrix.fromBlocks (part dG t A)
        (Matrix.of fun g w => if dW w = dG g + t then P g w else 0) 0 (-part dW t B) := by
  ext (g | w) (g' | w')
  · rfl
  · rfl
  · show (if dG g' = dW w + t then (0 : R) else 0) = 0
    exact ite_self 0
  · show (if dW w' = dW w + t then -B w w' else 0) = -(if dW w' = dW w + t then B w w' else 0)
    split_ifs <;> simp

/-- The two identities of a square zero block matrix whose entries have the degrees `0` and
`a`. -/
theorem parts_of_comm (dG : G → Γ) (dW : W → Γ) {a : Γ} (ha : a ≠ 0) (ha2 : a + a ≠ 0)
    (A : Matrix G G R) (P : Matrix G W R) (B : Matrix W W R)
    (hA : A * A = 0) (hB : B * B = 0) (hAP : A * P = P * B)
    (hAs : ∀ x y, A x y ≠ 0 → dG y = dG x ∨ dG y = dG x + a)
    (hPs : ∀ x y, P x y ≠ 0 → dW y = dG x ∨ dW y = dG x + a)
    (hBs : ∀ x y, B x y ≠ 0 → dW y = dW x ∨ dW y = dW x + a) :
    part dG 0 A * part dG 0 A = 0 ∧ part dW 0 B * part dW 0 B = 0 ∧
      part dG 0 A * (Matrix.of fun g w => if dW w = dG g then P g w else 0) =
        (Matrix.of fun g w => if dW w = dG g then P g w else 0) * part dW 0 B ∧
      part dG 0 A * (Matrix.of fun g w => if dW w = dG g + a then P g w else 0) +
          part dG a A * (Matrix.of fun g w => if dW w = dG g then P g w else 0) =
        (Matrix.of fun g w => if dW w = dG g then P g w else 0) * part dW a B +
          (Matrix.of fun g w => if dW w = dG g + a then P g w else 0) * part dW 0 B := by
  classical
  let M := Matrix.fromBlocks A P 0 (-B)
  let d := Sum.elim dG dW
  have hM : M * M = 0 := by
    simp only [M, Matrix.fromBlocks_multiply, hA, hB, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hAP, add_neg_cancel, Matrix.fromBlocks_zero]
  have hMs : ∀ x y, M x y ≠ 0 → d y = d x ∨ d y = d x + a := by
    rintro (g | w) (g' | w') h
    · exact hAs g g' h
    · exact hPs g w' h
    · exact absurd rfl h
    · exact hBs w w' fun h' => h (by simp [M, h'])
  have hneg : part d (-a) M = 0 := part_eq_zero_of_support fun x y h e => by
    rcases hMs x y h with h' | h'
    · rw [h', left_eq_add, neg_eq_zero] at e
      exact ha e
    · rw [h', add_right_inj] at e
      exact ha2 (add_eq_zero_iff_eq_neg.2 e)
  have hsum : M = part d 0 M + part d a M := by
    have e := eq_sum_part (deg := d) {0, a} (M := M) fun x y h => by
      rcases hMs x y h with h' | h' <;> simp [h']
    rwa [Finset.sum_pair (Ne.symm ha)] at e
  have key : ∀ t, part d 0 M * part d t M + part d a M * part d (t - a) M = 0 := by
    intro t
    have e0 : part d (0 + t) (part d 0 M * M) = part d 0 M * part d t M :=
      mul_part_of_homogeneous (homogeneous_part _ _ _) t M
    have e1 : part d (a + (t - a)) (part d a M * M) = part d a M * part d (t - a) M :=
      mul_part_of_homogeneous (homogeneous_part _ _ _) (t - a) M
    rw [zero_add] at e0
    rw [add_sub_cancel] at e1
    rw [← e0, ← e1, ← part_add, ← Matrix.add_mul, ← hsum, hM, part_zero]
  have h0 := key 0
  rw [zero_sub, hneg, Matrix.mul_zero, add_zero] at h0
  have h1 := key a
  rw [sub_self] at h1
  simp only [M, d, part_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg] at h0 h1
  rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at h0 h1
  refine ⟨h0.1, h0.2.2.2, add_neg_eq_zero.1 h0.2.1, ?_⟩
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h1.2.1
  abel

end Cone

variable [DecidableEq W]

/-- The matrix of the projection of the cancellation of a matching with unit entries `ε`. -/
def projMatrix (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ) : Matrix G W R :=
  Matrix.of fun g w => Sum.elim (fun _ => 0)
    (Sum.elim (fun k => -((((ε k)⁻¹ : Rˣ) : R) * A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w)))))
      (fun w' => if w' = w then 1 else 0)) (e.symm g)

/-- The projection vanishes on the first family. -/
theorem projMatrix_inl (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ) (k : K) (w : W) :
    projMatrix A e ε (e (Sum.inl k)) w = 0 := by
  simp [projMatrix]

/-- The projection on the second family. -/
theorem projMatrix_inr_inl (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ) (k : K) (w : W) :
    projMatrix A e ε (e (Sum.inr (Sum.inl k))) w =
      -((((ε k)⁻¹ : Rˣ) : R) * A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w)))) := by
  simp [projMatrix]

/-- The projection on the third family is the identity. -/
theorem projMatrix_inr_inr (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ) (w' w : W) :
    projMatrix A e ε (e (Sum.inr (Sum.inr w'))) w = if w' = w then 1 else 0 := by
  simp [projMatrix]

variable [Fintype G] [Fintype K] [Fintype W] [DecidableEq K]

omit [DecidableEq Γ] in
/-- The projection of the cancellation is given by its matrix. -/
theorem matrixProj_eq_vecMul (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ) (x : G → R) :
    matrixProj A e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) x =
      x ᵥ* projMatrix A e ε := by
  funext w
  rw [matrixProj_apply, Matrix.vecMul, dotProduct, sum_eq_sum_add e]
  simp only [projMatrix_inl, projMatrix_inr_inl, projMatrix_inr_inr, mul_zero,
    Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_neg, Finset.sum_neg_distrib, Matrix.diagonal_apply]
  rw [sub_eq_add_neg, add_comm]
  congr 2
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- A differential `A` with entries of degree `0` and `a`, a matching with unit entries between
generators of one degree, and the matrix `B` left by cancelling it, again with entries of degree
`0` and `a`. -/
structure IsGradedMatching (A : Matrix G G R) (e : K ⊕ K ⊕ W ≃ G) (ε : K → Rˣ)
    (B : Matrix W W R) (deg : G → Γ) (degW : W → Γ) (a : Γ) : Prop where
  /-- the shift is not zero -/
  ne : a ≠ 0
  /-- twice the shift is not zero -/
  two_ne : a + a ≠ 0
  /-- the differential squares to zero -/
  sq : A * A = 0
  /-- the matched entries are units, the others of their block vanish -/
  matched : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
    if k = k' then (ε k : R) else 0
  /-- `B` is the reduced matrix -/
  reduced : ∀ w w', B w w' = A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
    ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
      A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))
  /-- the entries of `A` have degree `0` or `a` -/
  support : ∀ x y, A x y ≠ 0 → deg y = deg x ∨ deg y = deg x + a
  /-- the entries of `B` have degree `0` or `a` -/
  support_red : ∀ w w', B w w' ≠ 0 → degW w' = degW w ∨ degW w' = degW w + a
  /-- matched generators have one degree -/
  deg_pair : ∀ k, deg (e (Sum.inr (Sum.inl k))) = deg (e (Sum.inl k))
  /-- the degrees of the remaining generators -/
  deg_rest : ∀ w, deg (e (Sum.inr (Sum.inr w))) = degW w

namespace IsGradedMatching

variable {A : Matrix G G R} {e : K ⊕ K ⊕ W ≃ G} {ε : K → Rˣ} {B : Matrix W W R}
  {deg : G → Γ} {degW : W → Γ} {a : Γ}

omit [Fintype W] in
/-- The part of degree zero of the projection is the projection of the part of degree zero. -/
theorem projMatrix_part (h : IsGradedMatching A e ε B deg degW a) :
    (Matrix.of fun g w => if degW w = deg g then projMatrix A e ε g w else 0) =
      projMatrix (part deg 0 A) e ε := by
  ext g w
  obtain ⟨t, rfl⟩ := e.surjective g
  rw [Matrix.of_apply]
  rcases t with k | k | w'
  · simp [projMatrix_inl]
  · simp only [projMatrix_inr_inl, part_apply, add_zero, h.deg_pair k, h.deg_rest w]
    split_ifs <;> simp
  · simp only [projMatrix_inr_inr]
    by_cases hw : w' = w
    · subst hw
      simp [h.deg_rest]
    · simp [hw]

omit [DecidableEq Γ] in
/-- `A * P = P * B` for the projection `P`. -/
theorem mul_projMatrix (h : IsGradedMatching A e ε B deg degW a) :
    A * projMatrix A e ε = projMatrix A e ε * B := by
  refine Matrix.ext_iff_vecMul.2 fun x => ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← matrixProj_eq_vecMul,
    ← matrixProj_eq_vecMul, matrixProj_vecMul A e _ h.sq (matching_mul_diagonal A e ε h.matched)
      (matching_diagonal_mul A e ε h.matched), redMatrix_diagonal A e ε B h.reduced]

omit [DecidableEq Γ] in
/-- `B` squares to zero. -/
theorem sq_red (h : IsGradedMatching A e ε B deg degW a) : B * B = 0 := by
  classical
  have hAP := h.mul_projMatrix
  have hPBB : projMatrix A e ε * (B * B) = 0 := by
    rw [← Matrix.mul_assoc, ← hAP, Matrix.mul_assoc, ← hAP, ← Matrix.mul_assoc, h.sq,
      Matrix.zero_mul]
  ext w w'
  have e1 := congrFun (congrFun hPBB (e (Sum.inr (Sum.inr w)))) w'
  rw [Matrix.mul_apply] at e1
  simpa [projMatrix_inr_inr] using e1

/-- The identities between the parts. -/
theorem parts (h : IsGradedMatching A e ε B deg degW a) :
    part deg 0 A * part deg 0 A = 0 ∧ part degW 0 B * part degW 0 B = 0 ∧
      part deg 0 A * projMatrix (part deg 0 A) e ε =
        projMatrix (part deg 0 A) e ε * part degW 0 B ∧
      part deg 0 A * (Matrix.of fun g w => if degW w = deg g + a then projMatrix A e ε g w else 0) +
          part deg a A * projMatrix (part deg 0 A) e ε =
        projMatrix (part deg 0 A) e ε * part degW a B +
          (Matrix.of fun g w => if degW w = deg g + a then projMatrix A e ε g w else 0) *
            part degW 0 B := by
  rw [← h.projMatrix_part]
  refine parts_of_comm deg degW h.ne h.two_ne A _ B h.sq h.sq_red h.mul_projMatrix h.support
    (fun g w hne => ?_) h.support_red
  obtain ⟨t, rfl⟩ := e.surjective g
  rcases t with k | k | w'
  · exact absurd (projMatrix_inl A e ε k w) hne
  · rw [projMatrix_inr_inl, neg_ne_zero] at hne
    have := h.support _ _ (right_ne_zero_of_mul hne)
    rwa [← h.deg_pair, h.deg_rest] at this
  · rw [projMatrix_inr_inr] at hne
    by_cases hw : w' = w
    · subst hw
      exact Or.inl (h.deg_rest _).symm
    · rw [if_neg hw] at hne
      exact absurd rfl hne

omit [DecidableEq W] [Fintype W] in
/-- The part of degree zero is matched with the same units. -/
theorem matched_part (h : IsGradedMatching A e ε B deg degW a) (k k' : K) :
    part deg 0 A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : R) else 0 := by
  rw [part_apply, h.matched]
  by_cases hk : k = k'
  · subst hk
    simp [h.deg_pair]
  · simp [hk]

/-- The reduced matrix of the part of degree zero is the part of degree zero of `B`. -/
theorem redMatrix_part (h : IsGradedMatching A e ε B deg degW a) :
    redMatrix (part deg 0 A) e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)) =
      part degW 0 B := by
  refine redMatrix_diagonal _ e ε _ fun w w' => ?_
  have key := congrFun (congrFun h.parts.2.2.1 (e (Sum.inr (Sum.inr w)))) w'
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_sum_add e] at key
  simp only [projMatrix_inl, projMatrix_inr_inl, projMatrix_inr_inr, mul_zero,
    Finset.sum_const_zero, zero_add, mul_ite, mul_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_neg,
    Finset.sum_neg_distrib] at key
  rw [← key, neg_add_eq_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- **The equivalence of the graded homologies.**  Let a second grading `fine` be raised by `σ`
along the part of degree zero and along the matched pairs.  For operators that the projection
intertwines on cycles up to boundaries, the homology of the part of degree zero of `A` is that of
the part of degree zero of `B`, compatibly with `fine` and with the operators. -/
theorem homologyEquivOver {ι J : Type*} (h : IsGradedMatching A e ε B deg degW a)
    (fine : G → ι) (fineW : W → ι) (σ : ι → ι) (hσ : Function.Injective σ)
    (hfine : ∀ x y, part deg 0 A x y ≠ 0 → fine y = σ (fine x))
    (hpair : ∀ k, fine (e (Sum.inr (Sum.inl k))) = σ (fine (e (Sum.inl k))))
    (hrest : ∀ w, fine (e (Sum.inr (Sum.inr w))) = fineW w)
    (T : J → Matrix G G R) (T' : J → Matrix W W R)
    (hT : ∀ j (z : G → R), z ᵥ* part deg 0 A = 0 →
      z ᵥ* T j ᵥ* projMatrix (part deg 0 A) e ε -
          z ᵥ* projMatrix (part deg 0 A) e ε ᵥ* T' j ∈ range (part degW 0 B).vecMulLinear) :
    HomologyEquivOver (part deg 0 A).vecMulLinear fine (fun j => (T j).vecMulLinear)
      (part degW 0 B).vecMulLinear fineW (fun j => (T' j).vecMulLinear) := by
  have h1 := matching_mul_diagonal (part deg 0 A) e ε h.matched_part
  have h2 := matching_diagonal_mul (part deg 0 A) e ε h.matched_part
  have hA := h.parts.1
  have hψ : ∀ v u, Matrix.diagonal (fun k => (((ε k)⁻¹ : Rˣ) : R)) v u ≠ 0 →
      fine (e (Sum.inr (Sum.inl v))) = σ (fine (e (Sum.inl u))) := fun v u hne => by
    by_cases hvu : v = u
    · rw [hvu]
      exact hpair u
    · exact absurd (Matrix.diagonal_apply_ne _ hvu) hne
  refine ⟨matrixProj (part deg 0 A) e (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)),
    matrixIncl (part deg 0 A) e
    (Matrix.diagonal fun k => (((ε k)⁻¹ : Rˣ) : R)), fun x => ?_, fun y => ?_, fun z hz => ?_,
    fun z _ => ?_, fun γ x hx w hw => ?_, fun γ y hy g hg => ?_, fun j z hz => ?_⟩
  · rw [← h.redMatrix_part]
    exact matrixProj_vecMul _ e _ hA h1 h2 x
  · rw [← h.redMatrix_part]
    exact matrixIncl_vecMul _ e _ hA h1 h2 y
  · rw [matrixIncl_matrixProj _ e _ hA h1 h2,
      show z ᵥ* part deg 0 A = 0 from hz, map_zero, add_zero, sub_sub_cancel_left]
    exact neg_mem ⟨_, rfl⟩
  · rw [matrixProj_matrixIncl, sub_self]
    exact zero_mem _
  · rw [← hrest]
    exact deg_of_matrixProj_ne_zero _ e _ fine σ hfine hψ hx hw
  · exact deg_of_matrixIncl_ne_zero _ e _ fine σ hσ hfine hψ
      (fun w hw => (hrest w).trans (hy w hw)) hg
  · rw [matrixProj_eq_vecMul, matrixProj_eq_vecMul]
    exact hT j z hz

/-- The parts of degree `a` of `A` and of `B` are intertwined on cycles up to boundaries. -/
theorem proj_shift_sub_mem (h : IsGradedMatching A e ε B deg degW a) (z : G → R)
    (hz : z ᵥ* part deg 0 A = 0) :
    z ᵥ* part deg a A ᵥ* projMatrix (part deg 0 A) e ε -
        z ᵥ* projMatrix (part deg 0 A) e ε ᵥ* part degW a B ∈
      range (part degW 0 B).vecMulLinear := by
  have e1 := congrArg (fun M => z ᵥ* M) h.parts.2.2.2
  simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul, zero_add] at e1
  refine ⟨z ᵥ* Matrix.of fun g w => if degW w = deg g + a then projMatrix A e ε g w else 0, ?_⟩
  rw [e1, add_sub_cancel_left]
  rfl

/-- An operator that commutes with the part of degree zero and is block diagonal for the
matching, with the same block on both matched families, commutes with the projection. -/
theorem proj_comm_of_blockDiag (h : IsGradedMatching A e ε B deg degW a) (F : Matrix G G R)
    (F' : Matrix W W R) (FK : Matrix K K R)
    (hblock : F.submatrix e e = Matrix.fromBlocks FK 0 0 (Matrix.fromBlocks FK 0 0 F'))
    (hF : F * part deg 0 A = part deg 0 A * F) :
    F * projMatrix (part deg 0 A) e ε = projMatrix (part deg 0 A) e ε * F' := by
  have hb : ∀ s t, F (e s) (e t) =
      Matrix.fromBlocks FK 0 0 (Matrix.fromBlocks FK 0 0 F') s t := fun s t =>
    congrFun (congrFun hblock s) t
  have hpair : ∀ k' k, FK k' k * (ε k : R) = (ε k' : R) * FK k' k := fun k' k => by
    have e1 := congrFun (congrFun hF (e (Sum.inl k'))) (e (Sum.inr (Sum.inl k)))
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_sum_add e, sum_eq_sum_add e] at e1
    simpa [hb, h.matched_part] using e1
  ext g w
  obtain ⟨t, rfl⟩ := e.surjective g
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_sum_add e]
  rcases t with k' | k' | w'
  · simp [hb, projMatrix_inl]
  · have e1 := congrFun (congrFun hF (e (Sum.inl k'))) (e (Sum.inr (Sum.inr w)))
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_sum_add e, sum_eq_sum_add e] at e1
    simp only [hb, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero, projMatrix_inl, projMatrix_inr_inl, neg_mul, mul_neg,
      Finset.sum_neg_distrib] at e1 ⊢
    congr 1
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hpair, Units.mul_inv_cancel_right]
  · simp [hb, projMatrix_inr_inl, projMatrix_inr_inr]

end IsGradedMatching

end Cancellation
