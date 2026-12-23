/-
The form of a weighted graph, its rooted Laplacian, and the deletion and contraction of an edge.
-/
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.Combinatorics.MatrixTree

/-!
# The form of a weighted graph and one of its edges

A finite multigraph with real weights gives the quadratic form `x ↦ ∑ w e * (x (u e) - x (v e))²`,
the Goeritz form when the graph is the checkerboard graph of a diagram.  Deleting an edge `c`
changes one diagonal entry of the rooted Laplacian, contracting it removes the row and the column
of that entry.  Hence, if the contracted Laplacian has a nonzero determinant `C`, the rooted
Laplacian has determinant `σ * C`, that of the deleted graph `(σ - w c) * C`, and the two
signatures exceed that of the contracted form by the signs of `σ` and of `σ - w c`.

## Main results

* `Goeritz.det_fixed_delete`: deletion and contraction for the determinant.
* `Goeritz.exists_pivot_signature`: the signatures when the contraction is nondegenerate.
* `Goeritz.sig_edgeForm_delete_of_det_eq_zero`: the signatures when it is degenerate.
-/

open Matrix QuadraticMap Module Function

namespace Goeritz

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A square matrix with the rows and the columns of the indices in `P` overwritten by those of
the identity. -/
def fixMatrix (P : I → Prop) [DecidablePred P] (M : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if P i ∨ P j then (if i = j then 1 else 0) else M i j

section Matrix

variable (P : I → Prop) [DecidablePred P] (M : Matrix I I ℝ) {a : I}

/-- The column of `a` of `fixMatrix P M` replaced by that of the identity gives a matrix with the
determinant of the matrix in which the row of `a` is fixed as well. -/
theorem det_fixMatrix_updateCol (a : I) :
    ((fixMatrix P M).updateCol a (Pi.single a 1)).det =
      (fixMatrix (fun i => P i ∨ i = a) M).det := by
  rw [Matrix.twoBlockTriangular_det _ (fun i => i = a),
    Matrix.twoBlockTriangular_det (fixMatrix (fun i => P i ∨ i = a) M) (fun i => i = a)]
  · congr 1
    · congr 1
      ext ⟨i, hi⟩ ⟨j, hj⟩
      subst hi hj
      simp [Matrix.toSquareBlockProp, fixMatrix]
    · congr 1
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [Matrix.toSquareBlockProp, fixMatrix, hi, hj]
  · intro i hi j hj
    subst hj
    simp [fixMatrix, hi]
  · intro i hi j hj
    subst hj
    simp [fixMatrix, hi]

/-- Changing the diagonal entry at `a` changes the determinant of a fixed matrix linearly, with
the determinant in which `a` is fixed as well as coefficient. -/
theorem det_fixMatrix_add_single (ha : ¬ P a) (k : ℝ) :
    (fixMatrix P (M + Matrix.single a a k)).det =
      (fixMatrix P M).det + k * (fixMatrix (fun i => P i ∨ i = a) M).det := by
  have h : fixMatrix P (M + Matrix.single a a k) =
      (fixMatrix P M).updateCol a ((fun i => fixMatrix P M i a) + k • Pi.single a 1) := by
    ext i j
    by_cases hj : j = a
    · subst hj
      by_cases hi : i = j
      · subst hi
        simp [fixMatrix, ha]
      · by_cases hPi : P i <;> simp [fixMatrix, hi, hPi, ha, Ne.symm hi]
    · simp [fixMatrix, Matrix.updateCol_ne hj, Ne.symm hj]
  rw [h, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, det_fixMatrix_updateCol]
  congr 2
  exact Matrix.updateCol_eq_self _ _

/-- A vector that is `1` at `a`, `0` at the fixed indices and is sent by `M` to zero away from
them has as value at `a` the ratio of the two determinants. -/
theorem det_fixMatrix_eq_mul (ha : ¬ P a) {z : I → ℝ} (hza : z a = 1)
    (hzP : ∀ i, P i → z i = 0) (hz : ∀ i, i ≠ a → ¬ P i → (M *ᵥ z) i = 0) :
    (fixMatrix P M).det = (M *ᵥ z) a * (fixMatrix (fun i => P i ∨ i = a) M).det := by
  have h := Matrix.det_updateCol_sum (fixMatrix P M) a z
  have hcol : (fun k => ∑ i, z i • fixMatrix P M k i) = (M *ᵥ z) a • Pi.single a (1 : ℝ) := by
    funext k
    have hsum : ¬ P k → ∑ i, z i • fixMatrix P M k i = (M *ᵥ z) k := by
      intro hk
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : P i
      · simp [hzP i hi]
      · simp [fixMatrix, hk, hi, mul_comm]
    by_cases hk : P k
    · have hka : k ≠ a := fun e => ha (e ▸ hk)
      simp [fixMatrix, hk, hka, hzP k hk]
    · rw [hsum hk]
      by_cases hka : k = a
      · subst hka; simp
      · simp [hz k hka hk, hka]
  rw [hcol, Matrix.det_updateCol_smul, det_fixMatrix_updateCol, hza, one_smul] at h
  exact h.symm

/-- If the matrix with `a` fixed is nonsingular, a vector as in `det_fixMatrix_eq_mul` exists. -/
theorem exists_pivot_vector (ha : ¬ P a)
    (hC : (fixMatrix (fun i => P i ∨ i = a) M).det ≠ 0) :
    ∃ z : I → ℝ, z a = 1 ∧ (∀ i, P i → z i = 0) ∧ ∀ i, i ≠ a → ¬ P i → (M *ᵥ z) i = 0 := by
  let N := fixMatrix (fun i => P i ∨ i = a) M
  let b : I → ℝ := fun i => if i = a then 1 else if P i then 0 else -M i a
  let z := N⁻¹ *ᵥ b
  have hNz : N *ᵥ z = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hC),
      Matrix.one_mulVec]
  have hrow : ∀ i, P i ∨ i = a → z i = b i := by
    intro i hi
    rw [← hNz]
    simp [N, fixMatrix, Matrix.mulVec, dotProduct, hi]
  refine ⟨z, by simp [hrow a (Or.inr rfl), b], fun i hi => ?_, fun i hia hi => ?_⟩
  · have hia : i ≠ a := fun e => ha (e ▸ hi)
    simp [hrow i (Or.inl hi), b, hi, hia]
  · have hzP : ∀ j, P j → z j = 0 := fun j hj => by
      have hja : j ≠ a := fun e => ha (e ▸ hj)
      simp [hrow j (Or.inl hj), b, hj, hja]
    have hza : z a = 1 := by simp [hrow a (Or.inr rfl), b]
    have h := congrFun hNz i
    have hterm : ∀ j, M i j * z j = N i j * z j + if j = a then M i a else 0 := by
      intro j
      by_cases hj : j = a
      · subst hj
        simp [N, fixMatrix, hia, hza]
      · by_cases hPj : P j
        · simp [hzP j hPj, hj]
        · simp [N, fixMatrix, hi, hia, hPj, hj]
    show ∑ j, M i j * z j = 0
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have : ∑ j, N i j * z j = -M i a := by
      rw [show ∑ j, N i j * z j = b i from h]
      simp [b, hia, hi]
    simp [this]

end Matrix

section Graph

variable {E : Type*} [Fintype E]

/-- The form of a weighted graph: the weighted sum over the edges of the squares of the
differences of the values at their two ends. -/
noncomputable def edgeForm (u v : E → I) (w : E → ℝ) : QuadraticForm ℝ (I → ℝ) :=
  ∑ e, w e • linMulLin ((LinearMap.proj (u e) : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (v e))
    ((LinearMap.proj (u e) : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (v e))

omit [Fintype I] [DecidableEq I] in
/-- The value of the form of a weighted graph. -/
theorem edgeForm_apply (u v : E → I) (w : E → ℝ) (x : I → ℝ) :
    edgeForm u v w x = ∑ e, w e * (x (u e) - x (v e)) ^ 2 := by
  unfold edgeForm
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [pow_two]

variable (u v : E → I) (w : E → ℝ)

/-- The Laplacian applied to a vector. -/
theorem laplacian_mulVec (z : I → ℝ) (i : I) :
    (MatrixTree.laplacian u v w *ᵥ z) i =
      ∑ e, w e * (MatrixTree.inc u v i e : ℝ) * (z (u e) - z (v e)) := by
  have hinc : ∀ e, ∑ j, (MatrixTree.inc u v j e : ℝ) * z j = z (u e) - z (v e) := by
    intro e
    simp [MatrixTree.inc, sub_mul, Finset.sum_sub_distrib]
  simp only [Matrix.mulVec, dotProduct, MatrixTree.laplacian, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← hinc e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The bilinear form of a weighted graph through its Laplacian. -/
theorem sum_mul_laplacian_mulVec (x z : I → ℝ) :
    ∑ i, x i * (MatrixTree.laplacian u v w *ᵥ z) i =
      ∑ e, w e * (x (u e) - x (v e)) * (z (u e) - z (v e)) := by
  simp only [laplacian_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∑ i, x i * (MatrixTree.inc u v i e : ℝ) = x (u e) - x (v e) := by
    simp [MatrixTree.inc, mul_sub, Finset.sum_sub_distrib]
  rw [← this, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype I] [DecidableEq I] in
/-- The form at a translate by a multiple of a vector. -/
theorem edgeForm_add_smul (x z : I → ℝ) (k : ℝ) :
    edgeForm u v w (x + k • z) = edgeForm u v w x +
      2 * k * (∑ e, w e * (x (u e) - x (v e)) * (z (u e) - z (v e))) +
      k ^ 2 * edgeForm u v w z := by
  simp only [edgeForm_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The Laplacian vanishes at a vertex that is the end of no edge. -/
theorem laplacian_mulVec_eq_zero_of_isolated (z : I → ℝ) {i : I}
    (hi : ∀ e, u e ≠ i ∧ v e ≠ i) : (MatrixTree.laplacian u v w *ᵥ z) i = 0 := by
  rw [laplacian_mulVec]
  exact Finset.sum_eq_zero fun e _ => by simp [MatrixTree.inc, hi e]

/-- If the Laplacian sends `z` to zero away from `a` and the fixed indices, the bilinear form of
the graph at `x` and `z` is the difference of the values of `x` at `a` and at the root `b` times
the value at `a`. -/
theorem sum_edge_bilin_eq (P : I → Prop) {a b : I}
    (hP : ∀ i, P i → i = b ∨ ∀ e, u e ≠ i ∧ v e ≠ i) (z : I → ℝ)
    (hz : ∀ i, i ≠ a → ¬ P i → (MatrixTree.laplacian u v w *ᵥ z) i = 0) (x : I → ℝ) :
    ∑ e, w e * (x (u e) - x (v e)) * (z (u e) - z (v e)) =
      (x a - x b) * (MatrixTree.laplacian u v w *ᵥ z) a := by
  have h := sum_mul_laplacian_mulVec u v w (fun i => x i - x b) z
  simp only [sub_sub_sub_cancel_right] at h
  rw [← h]
  refine Finset.sum_eq_single a (fun i _ hia => ?_) (fun hni => absurd (Finset.mem_univ a) hni)
  by_cases hi : P i
  · rcases hP i hi with rfl | hiso
    · simp
    · simp [laplacian_mulVec_eq_zero_of_isolated u v w z hiso]
  · simp [hz i hia hi]

variable [DecidableEq E] {P : I → Prop} [DecidablePred P] {c : E}

omit [Fintype I] in
/-- Deleting an edge from a Laplacian changes only one diagonal entry away from the fixed
indices. -/
theorem fixMatrix_laplacian_update (hab : u c ≠ v c) (hb : P (v c)) (k : ℝ) :
    fixMatrix P (MatrixTree.laplacian u v (update w c k)) =
      fixMatrix P (MatrixTree.laplacian u v w + Matrix.single (u c) (u c) (k - w c)) := by
  ext i j
  by_cases h : P i ∨ P j
  · simp [fixMatrix, h]
  · have hiv : v c ≠ i := fun e => h (Or.inl (e ▸ hb))
    have hjv : v c ≠ j := fun e => h (Or.inr (e ▸ hb))
    simp only [fixMatrix, Matrix.of_apply, if_neg h, MatrixTree.laplacian, Matrix.add_apply,
      Matrix.single_apply]
    have key : ∀ e, update w c k e * ((MatrixTree.inc u v i e * MatrixTree.inc u v j e : ℤ) : ℝ) =
        w e * ((MatrixTree.inc u v i e * MatrixTree.inc u v j e : ℤ) : ℝ) +
          if e = c then (if u c = i ∧ u c = j then k - w c else 0) else 0 := by
      intro e
      by_cases he : e = c
      · subst he
        by_cases hi : u e = i <;> by_cases hj : u e = j
        · subst hi
          simp [MatrixTree.inc, ← hj, hiv]
        all_goals simp_all [MatrixTree.inc]
      · simp [he]
    rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

/-- Deletion and contraction: changing the weight of an edge changes the rooted determinant by
the change of the weight times the determinant of the contracted graph. -/
theorem det_fixed_delete (hab : u c ≠ v c) (hb : P (v c)) (ha : ¬ P (u c)) (k : ℝ) :
    (fixMatrix P (MatrixTree.laplacian u v (update w c k))).det =
      (fixMatrix P (MatrixTree.laplacian u v w)).det +
        (k - w c) * (fixMatrix (fun i => P i ∨ i = u c) (MatrixTree.laplacian u v w)).det := by
  rw [fixMatrix_laplacian_update u v w hab hb, det_fixMatrix_add_single P _ ha]

omit [Fintype I] [DecidableEq I] in
/-- The form with the weight of one edge changed. -/
theorem edgeForm_update (k : ℝ) (x : I → ℝ) :
    edgeForm u v (update w c k) x = edgeForm u v w x + (k - w c) * (x (u c) - x (v c)) ^ 2 := by
  simp only [edgeForm_apply]
  have key : ∀ e, update w c k e * (x (u e) - x (v e)) ^ 2 = w e * (x (u e) - x (v e)) ^ 2 +
      if e = c then (k - w c) * (x (u c) - x (v c)) ^ 2 else 0 := by
    intro e
    by_cases he : e = c
    · subst he; simp; ring
    · simp [he]
  rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The form of the graph with the edge `c` contracted: the source of `c` is sent to its target,
and `c` becomes a loop. -/
noncomputable def contractForm (c : E) : QuadraticForm ℝ (I → ℝ) :=
  edgeForm (fun e => if u e = u c then v c else u e) (fun e => if v e = u c then v c else v e) w

/-- The value of the sign of a real number, as the signature of a form on the line. -/
theorem sig_smul_sq (r : ℝ) :
    sig (r • (QuadraticMap.sq : QuadraticForm ℝ ℝ)) = ((SignType.sign r : SignType) : ℤ) := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h, show r • (QuadraticMap.sq : QuadraticForm ℝ ℝ) = -((-r) • (QuadraticMap.sq : QuadraticForm ℝ ℝ)) from QuadraticMap.ext fun y => by simp, sig_neg,
      sig_smul_sq_of_pos (neg_pos.2 h)]
    simp
  · simp [sig_zero]
  · rw [sign_pos h, sig_smul_sq_of_pos h]
    simp

omit [DecidableEq E] [DecidablePred P] in
/-- **Contraction splits off a line.**  Let the Laplacian of the graph send `z`, with `z (u c) = 1`
and `z = 0` at the fixed indices, to zero away from `u c` and from these.  Then the signature of
the form exceeds that of the contracted form by the sign of the value at `u c`. -/
theorem sig_edgeForm_eq_contract (hab : u c ≠ v c) (hb : P (v c))
    (hP : ∀ i, P i → i = v c ∨ ∀ e, u e ≠ i ∧ v e ≠ i) {z : I → ℝ} (hza : z (u c) = 1)
    (hzP : ∀ i, P i → z i = 0)
    (hz : ∀ i, i ≠ u c → ¬ P i → (MatrixTree.laplacian u v w *ᵥ z) i = 0) :
    sig (edgeForm u v w) = sig (contractForm u v w c) +
      ((SignType.sign ((MatrixTree.laplacian u v w *ᵥ z) (u c)) : SignType) : ℤ) := by
  let T : (I → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (u c)) - LinearMap.proj (v c)
  have hTz : T z = 1 := by simp [T, hza, hzP _ hb]
  have hTz0 : T z ≠ 0 := by rw [hTz]; exact one_ne_zero
  have hbil := sum_edge_bilin_eq u v w P hP z hz
  have hLz : edgeForm u v w z = (MatrixTree.laplacian u v w *ᵥ z) (u c) := by
    have h := hbil z
    rw [hza, hzP _ hb, sub_zero, one_mul] at h
    rw [← h, edgeForm_apply]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hsplit := sig_of_equiv_prod (splitKer T z hTz0) (edgeForm u v w)
    ((edgeForm u v w).restrict (LinearMap.ker T))
    ((MatrixTree.laplacian u v w *ᵥ z) (u c) • (QuadraticMap.sq : QuadraticForm ℝ ℝ)) (fun x => by
      conv_lhs => rw [splitKer_eq T z hTz0 x, edgeForm_add_smul, hbil, hLz]
      have hg := LinearMap.mem_ker.1 (splitKer T z hTz0 x).1.2
      simp only [T, LinearMap.sub_apply, LinearMap.proj_apply] at hg
      rw [hg]
      simp only [restrict_apply, _root_.smul_apply, sq_apply, smul_eq_mul]
      ring)
  rw [hsplit, sig_smul_sq]
  congr 1
  let q : I → I := fun i => if i = u c then v c else i
  have hq : ∀ g : I → ℝ, LinearMap.funLeft ℝ ℝ q g ∈ LinearMap.ker T := by
    intro g
    simp [T, q, LinearMap.funLeft_apply, hab.symm]
  have hcomp : contractForm u v w c = ((edgeForm u v w).restrict (LinearMap.ker T)).comp
      ((LinearMap.funLeft ℝ ℝ q).codRestrict _ hq) := by
    refine QuadraticMap.ext fun g => ?_
    simp only [contractForm, edgeForm_apply, QuadraticMap.comp_apply, restrict_apply,
      LinearMap.codRestrict_apply, LinearMap.funLeft_apply, q]
  rw [hcomp, sig_comp_of_surjective]
  rintro ⟨g, hg⟩
  refine ⟨g, Subtype.ext (funext fun i => ?_)⟩
  have hg' : g (u c) = g (v c) := by
    simpa [T, sub_eq_zero] using hg
  by_cases hi : i = u c
  · subst hi; simp [q, LinearMap.funLeft_apply, hg']
  · simp [q, LinearMap.funLeft_apply, hi]

omit [Fintype I] in
/-- The contracted form does not see the weight of the contracted edge. -/
theorem contractForm_update (hab : u c ≠ v c) (k : ℝ) :
    contractForm u v (update w c k) c = contractForm u v w c := by
  refine QuadraticMap.ext fun g => ?_
  unfold contractForm
  rw [edgeForm_update (fun e => if u e = u c then v c else u e)
    (fun e => if v e = u c then v c else v e) w k g]
  simp [hab.symm]

/-- **The signatures at an edge with nondegenerate contraction.**  If the determinant `C` of the
contracted graph is not zero, there is `σ` such that the rooted determinant is `σ * C` and the
signatures of the graph and of the graph with the edge deleted exceed that of the contracted
graph by the signs of `σ` and of `σ - w c`. -/
theorem exists_pivot_signature (hab : u c ≠ v c) (hb : P (v c)) (ha : ¬ P (u c))
    (hP : ∀ i, P i → i = v c ∨ ∀ e, u e ≠ i ∧ v e ≠ i)
    (hC : (fixMatrix (fun i => P i ∨ i = u c) (MatrixTree.laplacian u v w)).det ≠ 0) :
    ∃ σ : ℝ, (fixMatrix P (MatrixTree.laplacian u v w)).det =
        σ * (fixMatrix (fun i => P i ∨ i = u c) (MatrixTree.laplacian u v w)).det ∧
      sig (edgeForm u v w) = sig (contractForm u v w c) + ((SignType.sign σ : SignType) : ℤ) ∧
      sig (edgeForm u v (update w c 0)) =
        sig (contractForm u v w c) + ((SignType.sign (σ - w c) : SignType) : ℤ) := by
  obtain ⟨z, hza, hzP, hz⟩ := exists_pivot_vector P _ ha hC
  refine ⟨(MatrixTree.laplacian u v w *ᵥ z) (u c), det_fixMatrix_eq_mul P _ ha hza hzP hz,
    sig_edgeForm_eq_contract u v w hab hb hP hza hzP hz, ?_⟩
  have hupd : ∀ i, ¬ P i → (MatrixTree.laplacian u v (update w c 0) *ᵥ z) i =
      (MatrixTree.laplacian u v w *ᵥ z) i - if i = u c then w c else 0 := by
    intro i hi
    have hiv : v c ≠ i := fun e => hi (e ▸ hb)
    rw [laplacian_mulVec, laplacian_mulVec]
    have key : ∀ e, update w c 0 e * (MatrixTree.inc u v i e : ℝ) * (z (u e) - z (v e)) =
        w e * (MatrixTree.inc u v i e : ℝ) * (z (u e) - z (v e)) -
          if e = c then (if i = u c then w c else 0) else 0 := by
      intro e
      by_cases he : e = c
      · subst he
        by_cases hi' : i = u e
        · subst hi'; simp [MatrixTree.inc, hab.symm, hza, hzP _ hb]
        · simp [MatrixTree.inc, Ne.symm hi', hiv, hi']
      · simp [he]
    rw [Finset.sum_congr rfl fun e _ => key e, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  have h := sig_edgeForm_eq_contract u v (update w c 0) hab hb hP hza hzP (fun i hia hi => by
    rw [hupd i hi, hz i hia hi, if_neg hia, sub_zero])
  rw [contractForm_update u v w hab 0, hupd _ ha, if_pos rfl] at h
  exact h

/-- **The signatures at an edge with degenerate contraction.**  If the rooted determinant is not
zero and that of the contracted graph is, the weight of the edge does not change the
signature. -/
theorem sig_edgeForm_delete_of_det_eq_zero (hb : P (v c))
    (hP : ∀ i, P i → i = v c ∨ ∀ e, u e ≠ i ∧ v e ≠ i)
    (hC : (fixMatrix (fun i => P i ∨ i = u c) (MatrixTree.laplacian u v w)).det = 0)
    (hD : (fixMatrix P (MatrixTree.laplacian u v w)).det ≠ 0) :
    sig (edgeForm u v (update w c 0)) = sig (edgeForm u v w) := by
  obtain ⟨z, hz0, hNz⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hC
  have hfix : ∀ i, P i ∨ i = u c → z i = 0 := by
    intro i hi
    have h := congrFun hNz i
    simpa [fixMatrix, Matrix.mulVec, dotProduct, hi] using h
  have hrow : ∀ i, ¬ P i → ∑ j, fixMatrix P (MatrixTree.laplacian u v w) i j * z j =
      (MatrixTree.laplacian u v w *ᵥ z) i := by
    intro i hi
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp [hfix j (Or.inl hj)]
    · simp [fixMatrix, hi, hj]
  have hz : ∀ i, i ≠ u c → ¬ P i → (MatrixTree.laplacian u v w *ᵥ z) i = 0 := by
    intro i hia hi
    rw [← hrow i hi]
    have h := congrFun hNz i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    by_cases hj : j = u c
    · simp [hfix j (Or.inr hj)]
    · simp [fixMatrix, hia, hj]
  have hβ : (MatrixTree.laplacian u v w *ᵥ z) (u c) ≠ 0 := by
    intro h0
    apply hD
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, hz0, funext fun i => ?_⟩
    by_cases hi : P i
    · simp [fixMatrix, Matrix.mulVec, dotProduct, hi, hfix i (Or.inl hi)]
    · show ∑ j, _ * z j = 0
      rw [hrow i hi]
      by_cases hia : i = u c
      · rw [hia, h0]
      · exact hz i hia hi
  set β := (MatrixTree.laplacian u v w *ᵥ z) (u c)
  let T : (I → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (u c)) - LinearMap.proj (v c)
  have hTz : T z = 0 := by simp [T, hfix _ (Or.inr rfl), hfix _ (Or.inl hb)]
  have hbil := sum_edge_bilin_eq u v w P hP z hz
  have hLz : edgeForm u v w z = 0 := by
    have h := hbil z
    rw [hfix _ (Or.inr rfl), hfix _ (Or.inl hb), sub_zero, zero_mul] at h
    rw [← h, edgeForm_apply]
    exact Finset.sum_congr rfl fun e _ => by ring
  let φ : (I → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.id + ((-w c / (2 * β)) • T).smulRight z
  have hφ : ∀ x, φ x = x + (-w c / (2 * β) * T x) • z := fun x => by simp [φ]
  have hform : edgeForm u v (update w c 0) = (edgeForm u v w).comp φ := by
    refine QuadraticMap.ext fun x => ?_
    rw [QuadraticMap.comp_apply, hφ, edgeForm_update, edgeForm_add_smul, hbil, hLz]
    simp only [T, LinearMap.sub_apply, LinearMap.proj_apply]
    field_simp
    ring
  rw [hform, sig_comp_of_surjective]
  intro y
  refine ⟨y - (-w c / (2 * β) * T y) • z, ?_⟩
  rw [hφ, map_sub, map_smul, hTz, smul_zero, sub_zero, sub_add_cancel]

end Graph

end Goeritz
