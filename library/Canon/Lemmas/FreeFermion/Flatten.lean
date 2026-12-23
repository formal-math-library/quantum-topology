import Canon.Lemmas.FreeFermion.Symm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Flattening invertible Hermitian matrices

The sign of an invertible Hermitian matrix, formed by a real interpolation polynomial, is a
Hermitian involution which is natural for intertwiners, complex conjugation and block sums.  If
two invertible Hermitian matrices are close then the sum of their signs is invertible.

## Main results

* `FreeFermion.flat`: the sign of a Hermitian matrix.
* `FreeFermion.flat_intertwine`, `FreeFermion.equivAt_flat`: naturality.
* `FreeFermion.eventually_isUnit_flat_add_flat`: nearby matrices have nearby signs.
-/

namespace FreeFermion

open Matrix Polynomial

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section Calculus

variable {A : Matrix n n ℂ} (hA : A.IsHermitian)

include hA in
/-- A real polynomial that vanishes at the eigenvalues annihilates a Hermitian matrix. -/
theorem aeval_eq_zero_of_eigenvalues {p : ℝ[X]} (h : ∀ i, p.eval (hA.eigenvalues i) = 0) :
    aeval A p = 0 := by
  have hD : aeval (diagonal (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ)) p = 0 := by
    show aeval (diagonalAlgHom (α := ℂ) (n := n) ℝ (RCLike.ofReal ∘ hA.eigenvalues)) p = 0
    rw [aeval_algHom_apply]
    have h0 : aeval (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ) p = 0 := by
      funext i
      refine (aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : n => ℂ) i) _ p).symm.trans ?_
      show aeval ((hA.eigenvalues i : ℂ)) p = 0
      rw [show ((hA.eigenvalues i : ℂ)) = algebraMap ℝ ℂ (hA.eigenvalues i) from rfl,
        aeval_algebraMap_apply_eq_algebraMap_eval, h, map_zero]
    rw [h0, map_zero]
  let f : Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ :=
    ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary).toAlgEquiv.restrictScalars
      ℝ).toAlgHom
  have hf : f (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) = A := hA.spectral_theorem.symm
  rw [← hf, aeval_algHom_apply, hD, map_zero]

include hA in
/-- The eigenvalues lie in the real spectrum. -/
theorem aeval_eq_aeval_of_spectrum {p q : ℝ[X]} (h : ∀ x ∈ spectrum ℝ A, p.eval x = q.eval x) :
    aeval A p = aeval A q := by
  refine sub_eq_zero.1 ?_
  rw [← map_sub]
  exact aeval_eq_zero_of_eigenvalues hA fun i => by
    rw [eval_sub, h _ (hA.eigenvalues_mem_spectrum_real i), sub_self]

omit hA in
/-- A real polynomial of a Hermitian matrix is Hermitian. -/
theorem isHermitian_aeval (hA : A.IsHermitian) (p : ℝ[X]) : (aeval A p).IsHermitian := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k r =>
    rw [aeval_monomial]
    have : ((algebraMap ℝ (Matrix n n ℂ)) r).IsHermitian := by
      rw [Matrix.algebraMap_eq_diagonal]
      exact isHermitian_diagonal_iff.2 fun i => Complex.conj_ofReal r
    exact (this.commute_iff (hA.pow k)).1 (Algebra.commutes r _)

end Calculus

/-- Real polynomials respect intertwining. -/
theorem aeval_intertwine {A : Matrix n n ℂ} {B : Matrix m m ℂ} {W : Matrix n m ℂ}
    (h : W * B = A * W) (p : ℝ[X]) : W * aeval B p = aeval A p * W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, hp, hq, Matrix.add_mul]
  | monomial k r =>
    have hk : W * B ^ k = A ^ k * W := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, Matrix.mul_assoc]
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.mul_smul,
      Matrix.smul_mul, hk]

/-- Real polynomials commute with complex conjugation. -/
theorem cj_aeval (b : Bool) (A : Matrix n n ℂ) (p : ℝ[X]) :
    cj b (aeval A p) = aeval (cj b A) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, cj_add, hp, hq]
  | monomial k r =>
    have hk : cj b (A ^ k) = cj b A ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, cj_mul, ih]
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      ← algebraMap_smul ℂ r, ← algebraMap_smul ℂ r, ← hk]
    exact cj_real_smul b r _

omit [Fintype n] [DecidableEq n] in
/-- Conjugation preserves Hermitian matrices. -/
theorem isHermitian_cj (b : Bool) {A : Matrix n n ℂ} (h : A.IsHermitian) :
    (cj b A).IsHermitian := by
  rw [IsHermitian, ← cj_conjTranspose, h.eq]

/-- The interpolation polynomial of a function on the real spectrum. -/
noncomputable def specPoly (f : ℝ → ℝ) (S : Finset ℝ) : ℝ[X] :=
  Lagrange.interpolate S id f

theorem eval_specPoly (f : ℝ → ℝ) {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    (specPoly f S).eval x = f x :=
  Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hx

/-- The sign of a Hermitian matrix, by interpolation on its real spectrum. -/
noncomputable def flat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  aeval A (specPoly Real.sign A.finite_real_spectrum.toFinset)

section Flat

variable {A : Matrix n n ℂ}

/-- The sign is computed by every polynomial that is the sign on the spectrum. -/
theorem flat_eq_aeval (hA : A.IsHermitian) {p : ℝ[X]}
    (h : ∀ x ∈ spectrum ℝ A, p.eval x = Real.sign x) : flat A = aeval A p :=
  aeval_eq_aeval_of_spectrum hA fun x hx => by
    rw [h x hx, eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 hx)]

theorem isHermitian_flat (hA : A.IsHermitian) : (flat A).IsHermitian :=
  isHermitian_aeval hA _

theorem flat_commute (A : Matrix n n ℂ) : Commute (flat A) A := by
  have h := aeval_intertwine (A := A) (B := A) (W := A) rfl
    (specPoly Real.sign A.finite_real_spectrum.toFinset)
  exact h.symm

theorem ne_zero_of_mem_spectrum (hu : IsUnit A) {x : ℝ} (hx : x ∈ spectrum ℝ A) : x ≠ 0 := by
  rintro rfl
  exact spectrum.zero_notMem_iff ℝ |>.2 hu hx

/-- A polynomial without zeros on the spectrum gives an invertible matrix. -/
theorem isUnit_aeval (hA : A.IsHermitian) {q : ℝ[X]}
    (h : ∀ x ∈ spectrum ℝ A, q.eval x ≠ 0) : IsUnit (aeval A q) := by
  have h1 : aeval A (q * specPoly (fun x => (q.eval x)⁻¹) A.finite_real_spectrum.toFinset) = 1 := by
    rw [← map_one (aeval (R := ℝ) A)]
    refine aeval_eq_aeval_of_spectrum hA fun x hx => ?_
    rw [eval_mul, eval_one, eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 hx)]
    exact mul_inv_cancel₀ (h x hx)
  rw [map_mul] at h1
  exact ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, rfl⟩

/-- The sign is an involution. -/
theorem flat_mul_flat (hA : A.IsHermitian) (hu : IsUnit A) : flat A * flat A = 1 := by
  rw [flat, ← map_mul, ← map_one (aeval (R := ℝ) A)]
  refine aeval_eq_aeval_of_spectrum hA fun x hx => ?_
  rw [eval_mul, eval_one, eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 hx)]
  rcases Real.sign_apply_eq_of_ne_zero x (ne_zero_of_mem_spectrum hu hx) with h | h <;> simp [h]

theorem isUnit_flat (hA : A.IsHermitian) (hu : IsUnit A) : IsUnit (flat A) :=
  ⟨⟨flat A, flat A, flat_mul_flat hA hu, flat_mul_flat hA hu⟩, rfl⟩

/-- A Hermitian matrix is joined linearly to its sign through invertible matrices. -/
theorem isUnit_segment_flat (hA : A.IsHermitian) (hu : IsUnit A) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    IsUnit (((1 - t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • flat A) := by
  let S := A.finite_real_spectrum.toFinset
  let q : ℝ[X] := C (1 - t) * X + C t * specPoly Real.sign S
  have hq : aeval A q = ((1 - t : ℝ) : ℂ) • A + ((t : ℝ) : ℂ) • flat A := by
    simp only [q, S, map_add, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
    rw [← algebraMap_smul ℂ (1 - t), ← algebraMap_smul ℂ t]
    rfl
  have hne : ∀ x ∈ spectrum ℝ A, q.eval x ≠ 0 := fun x hx => by
    have hs : (specPoly Real.sign S).eval x = Real.sign x :=
      eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 hx)
    simp only [q, eval_add, eval_mul, eval_C, eval_X, hs]
    rcases (ne_zero_of_mem_spectrum hu hx).lt_or_gt with h | h
    · rw [Real.sign_of_neg h]
      rcases ht.1.eq_or_lt with rfl | ht0
      · linarith
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) h.le]
    · rw [Real.sign_of_pos h]
      rcases ht.1.eq_or_lt with rfl | ht0
      · linarith
      · linarith [mul_nonneg (sub_nonneg.2 ht.2) h.le]
  exact hq ▸ isUnit_aeval hA hne

/-- The sign of the opposite matrix. -/
theorem flat_neg (hA : A.IsHermitian) : flat (-A) = -flat A := by
  let p := specPoly Real.sign ((-A).finite_real_spectrum.toFinset)
  have h : aeval (-A) p = aeval A (p.comp (-X)) := by rw [aeval_comp, map_neg, aeval_X]
  show aeval (-A) p = -flat A
  rw [h, flat, ← map_neg]
  refine aeval_eq_aeval_of_spectrum hA fun x hx => ?_
  have hx' : -x ∈ spectrum ℝ (-A) := by rw [← spectrum.neg_eq]; simpa using hx
  rw [eval_comp, eval_neg, eval_X, eval_neg,
    eval_specPoly _ ((-A).finite_real_spectrum.mem_toFinset.2 hx'),
    eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 hx), Real.sign_neg]

/-- The sign is natural for intertwiners. -/
theorem flat_intertwine {B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {W : Matrix n m ℂ} (h : W * B = A * W) : W * flat B = flat A * W := by
  classical
  let p := specPoly Real.sign (A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset)
  rw [flat_eq_aeval hA (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_left _
      (A.finite_real_spectrum.mem_toFinset.2 hx)),
    flat_eq_aeval hB (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_right _
      (B.finite_real_spectrum.mem_toFinset.2 hx))]
  exact aeval_intertwine h p

/-- The sign commutes with complex conjugation. -/
theorem flat_cj (b : Bool) (hA : A.IsHermitian) : flat (cj b A) = cj b (flat A) := by
  classical
  let p := specPoly Real.sign
    (A.finite_real_spectrum.toFinset ∪ (cj b A).finite_real_spectrum.toFinset)
  rw [flat_eq_aeval hA (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_left _
      (A.finite_real_spectrum.mem_toFinset.2 hx)),
    flat_eq_aeval (isHermitian_cj b hA) (p := p) fun x hx => eval_specPoly _
      (Finset.mem_union_right _ ((cj b A).finite_real_spectrum.mem_toFinset.2 hx)), cj_aeval]

/-- The sign of a scalar multiple by a sign. -/
theorem flat_sgn_smul (s : ℤˣ) (hA : A.IsHermitian) : flat (sgn s • A) = sgn s • flat A := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [flat_neg hA]

/-- The sign of an equivariant Hamiltonian is equivariant. -/
theorem equivAt_flat {G : Symm} {R : Rep G n} {i : G.ι} {B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : EquivAt R i A B) : EquivAt R i (flat A) (flat B) := by
  have hsB : (sgn (G.c i) • B).IsHermitian := by
    rcases Int.units_eq_one_or (G.c i) with e | e <;> simp [e, hB, hB.neg]
  have := flat_intertwine (W := R.U i) hsB (isHermitian_cj (G.anti i) hA)
    (by rw [h, Matrix.smul_mul])
  rw [flat_cj _ hA, flat_sgn_smul _ hB] at this
  rw [EquivAt, this, Matrix.smul_mul]

/-- The sign of a block sum. -/
theorem flat_fromBlocks {B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    flat (fromBlocks A 0 0 B) = fromBlocks (flat A) 0 0 (flat B) := by
  classical
  have hAB : (fromBlocks A 0 0 B).IsHermitian := hA.fromBlocks (by simp) hB
  let p := specPoly Real.sign ((A.finite_real_spectrum.toFinset ∪
    B.finite_real_spectrum.toFinset) ∪ (fromBlocks A 0 0 B).finite_real_spectrum.toFinset)
  rw [flat_eq_aeval hA (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (A.finite_real_spectrum.mem_toFinset.2 hx))),
    flat_eq_aeval hB (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (B.finite_real_spectrum.mem_toFinset.2 hx))),
    flat_eq_aeval hAB (p := p) fun x hx => eval_specPoly _ (Finset.mem_union_right _
      ((fromBlocks A 0 0 B).finite_real_spectrum.mem_toFinset.2 hx))]
  generalize p = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, fromBlocks_add, add_zero]
  | monomial k r =>
    have hk : fromBlocks A 0 0 B ^ k = fromBlocks (A ^ k) 0 0 (B ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => simp [pow_succ, ih, fromBlocks_multiply]
    simp only [aeval_monomial, ← Algebra.smul_def, hk, fromBlocks_smul, smul_zero]

/-- A vector fixed by the sign pairs positively with the matrix. -/
theorem pos_of_flat_mulVec_eq (hA : A.IsHermitian) (hu : IsUnit A) {v : n → ℂ} (hv : v ≠ 0)
    (h : flat A *ᵥ v = v) : 0 < (star v ⬝ᵥ (A *ᵥ v)).re := by
  let S := A.finite_real_spectrum.toFinset
  let q := specPoly (fun x => Real.sqrt |x|) S
  let r := specPoly (fun x => (Real.sqrt |x|)⁻¹) S
  have hr : aeval A r * aeval A q = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℝ) A)]
    refine aeval_eq_aeval_of_spectrum hA fun x hx => ?_
    have hx' := A.finite_real_spectrum.mem_toFinset.2 hx
    rw [eval_mul, eval_one, eval_specPoly _ hx', eval_specPoly _ hx']
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (abs_pos.2 (ne_zero_of_mem_spectrum hu hx))).ne'
  have hq : aeval A q * aeval A q = A * flat A := by
    have : A * flat A = aeval A (X * specPoly Real.sign S) := by
      rw [map_mul, aeval_X]; rfl
    rw [this, ← map_mul]
    refine aeval_eq_aeval_of_spectrum hA fun x hx => ?_
    have hx' := A.finite_real_spectrum.mem_toFinset.2 hx
    rw [eval_mul, eval_mul, eval_X, eval_specPoly _ hx', eval_specPoly _ hx',
      Real.mul_self_sqrt (abs_nonneg x)]
    rcases (ne_zero_of_mem_spectrum hu hx).lt_or_gt with hl | hl
    · rw [Real.sign_of_neg hl, abs_of_neg hl]; ring
    · rw [Real.sign_of_pos hl, abs_of_pos hl]; ring
  have hw : star v ⬝ᵥ (A *ᵥ v) = star (aeval A q *ᵥ v) ⬝ᵥ (aeval A q *ᵥ v) := by
    rw [star_mulVec, (isHermitian_aeval hA q).eq, ← dotProduct_mulVec, mulVec_mulVec, hq,
      ← mulVec_mulVec, h]
  have hne : aeval A q *ᵥ v ≠ 0 := fun h0 => hv (by
    rw [← one_mulVec v, ← hr, ← mulVec_mulVec, h0, mulVec_zero])
  rw [hw]
  open ComplexOrder in
  exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hne)).1

/-- A vector negated by the sign pairs negatively with the matrix. -/
theorem neg_of_flat_mulVec_eq (hA : A.IsHermitian) (hu : IsUnit A) {v : n → ℂ} (hv : v ≠ 0)
    (h : flat A *ᵥ v = -v) : (star v ⬝ᵥ (A *ᵥ v)).re < 0 := by
  have := pos_of_flat_mulVec_eq hA.neg hu.neg hv
    (by rw [flat_neg hA, neg_mulVec, h, neg_neg])
  simpa [neg_mulVec, dotProduct_neg] using this

open scoped Topology in
/-- Matrices near a matrix pair positively with the vectors fixed by its sign. -/
theorem eventually_pos (hA : A.IsHermitian) (hu : IsUnit A) :
    ∀ᶠ B in 𝓝 A, ∀ v : n → ℂ, v ≠ 0 → flat A *ᵥ v = v → 0 < (star v ⬝ᵥ (B *ᵥ v)).re := by
  let S : Set (n → ℂ) := Metric.sphere 0 1 ∩ {v | flat A *ᵥ v = v}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_id)
  have ev : ∀ᶠ B in 𝓝 A, ∀ v ∈ S, 0 < (star v ⬝ᵥ (B *ᵥ v)).re := by
    refine hS.eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : Continuous fun p : Matrix n n ℂ × (n → ℂ) =>
        (star p.2 ⬝ᵥ (p.1 *ᵥ p.2)).re := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (pos_of_flat_mulVec_eq hA hu
      (ne_zero_of_mem_unit_sphere ⟨v, hv.1⟩) hv.2))
  filter_upwards [ev] with B hB v hv hfix
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
  have hw : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ S := by
    refine ⟨?_, by simp only [Set.mem_ofPred_eq, mulVec_smul, hfix]⟩
    simp [norm_smul, hn.ne']
  have := hB _ hw
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← mul_assoc] at this
  exact pos_of_mul_pos_right this (by positivity)

open scoped Topology in
/-- The signs of nearby invertible Hermitian matrices have invertible sum. -/
theorem eventually_isUnit_flat_add_flat (hA : A.IsHermitian) (hu : IsUnit A) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → IsUnit B → IsUnit (flat B + flat A) := by
  have hneg := (continuous_neg.tendsto A).eventually (eventually_pos hA.neg hu.neg)
  filter_upwards [eventually_pos hA hu, hneg] with B hB hB' hBh hBu
  refine isUnit_of_injective fun v hv => ?_
  rw [add_mulVec, add_eq_zero_iff_eq_neg] at hv
  have hsqA : ∀ u, flat A *ᵥ (flat A *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, flat_mul_flat hA hu, one_mulVec]
  have hsqB : ∀ u, flat B *ᵥ (flat B *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, flat_mul_flat hBh hBu, one_mulVec]
  have hv' : flat A *ᵥ v = -(flat B *ᵥ v) := by rw [hv, neg_neg]
  have hw : v + flat A *ᵥ v = 0 := by
    by_contra hne
    have h1 : flat A *ᵥ (v + flat A *ᵥ v) = v + flat A *ᵥ v := by
      rw [mulVec_add, hsqA, add_comm]
    have h2 : flat B *ᵥ (v + flat A *ᵥ v) = -(v + flat A *ᵥ v) := by
      rw [mulVec_add, hv', mulVec_neg, hsqB, ← hv']; rw [hv]; abel
    exact lt_asymm (hB _ hne h1) (neg_of_flat_mulVec_eq hBh hBu hne h2)
  by_contra hne
  have hA' : flat A *ᵥ v = -v := eq_neg_of_add_eq_zero_right hw
  have hB'' : flat B *ᵥ v = v := by rw [hv, hA', neg_neg]
  have := hB' v hne (by rw [flat_neg hA, neg_mulVec, hA', neg_neg])
  rw [neg_mulVec, dotProduct_neg, Complex.neg_re, neg_pos] at this
  exact lt_asymm this (pos_of_flat_mulVec_eq hBh hBu hne hB'')

end Flat

end FreeFermion
