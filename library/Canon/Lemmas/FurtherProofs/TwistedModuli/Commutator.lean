/-
Every special unitary matrix is a commutator.
-/
import Canon.Lemmas.QuantumRep.SUnCentraliser
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected

/-!
# Special unitary matrices as commutators

A unitary matrix is diagonal in an orthonormal basis.  A diagonal matrix of determinant one is the
commutator of a cyclic permutation and the diagonal matrix of the partial products of its entries.

## Main results

* `TwistedModuli.exists_eq_conj_diagonal`
* `TwistedModuli.exists_commutator_eq`
-/

open Matrix QuantumRep.SUn
open scoped commutatorElement

namespace TwistedModuli

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unitary matrices are diagonal in an orthonormal basis.** -/
theorem exists_eq_conj_diagonal {w : Matrix n n ℂ} (hw : w ∈ unitaryGroup n ℂ) :
    ∃ U ∈ unitaryGroup n ℂ, ∃ d : n → ℂ, w = U * diagonal d * star U := by
  -- a number of modulus one that is no eigenvalue
  obtain ⟨z, hz1, hz⟩ : ∃ z : ℂ, star z * z = 1 ∧ z ∉ spectrum ℂ w := by
    have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := ((Set.infinite_range_of_injective (α := Circle)
      Circle.coe_injective).sdiff (finite_spectrum w)).nonempty
    exact ⟨z, by rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp, hz⟩
  obtain ⟨M, hM⟩ : IsUnit (z • 1 - w) := by
    have h := spectrum.notMem_iff.1 hz
    rwa [Algebra.algebraMap_eq_smul_one] at h
  have hw1 : star w * w = 1 := mem_unitaryGroup_iff'.1 hw
  -- the Cayley transform
  obtain ⟨H, hH⟩ : ∃ H, H = Complex.I • ((z • 1 + w) * M⁻¹.1) := ⟨_, rfl⟩
  have hHM : H * M.1 = Complex.I • (z • 1 + w) := by
    rw [hH, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  have hH1 : H.IsHermitian := by
    have h1 : star (H * M.1) * M.1 = star M.1 * (H * M.1) := by
      rw [hHM, hM]
      simp only [star_smul, star_add, star_sub, star_one, Complex.star_def, Complex.conj_I,
        mul_sub, sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
        smul_add, smul_sub, hw1, neg_smul, neg_mul]
      rw [Complex.star_def] at hz1
      match_scalars
      · linear_combination -2 * Complex.I * hz1
      all_goals ring
    rw [StarMul.star_mul, mul_assoc] at h1
    exact M.isUnit.mul_right_cancel (M.isUnit.star.mul_left_cancel h1)
  let U : Matrix n n ℂ := hH1.eigenvectorUnitary
  have hU : star U * U = 1 := mem_unitaryGroup_iff'.1 hH1.eigenvectorUnitary.2
  have hU' : U * star U = 1 := mem_unitaryGroup_iff.1 hH1.eigenvectorUnitary.2
  have hHU : H = U * diagonal (fun i => (hH1.eigenvalues i : ℂ)) * star U := by
    conv_lhs => rw [hH1.spectral_theorem]
    rfl
  refine ⟨U, hH1.eigenvectorUnitary.2, fun i => z * (hH1.eigenvalues i - Complex.I) /
    (hH1.eigenvalues i + Complex.I), ?_⟩
  have h1 : z • (H - Complex.I • 1) = (H + Complex.I • 1) * w := by
    rw [hM] at hHM
    simp only [mul_sub, mul_smul_comm, mul_one, smul_add, smul_sub] at hHM ⊢
    rw [add_mul, smul_mul_assoc, one_mul, smul_comm z Complex.I, sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add] at hHM
    rw [hHM]
    abel
  have h2 : star U * H * U = diagonal fun i => (hH1.eigenvalues i : ℂ) := by
    conv_lhs => rw [hHU]
    rw [← mul_assoc, ← mul_assoc, hU, one_mul, mul_assoc, hU, mul_one]
  have h3 : star U * w * U = diagonal fun i => z * (hH1.eigenvalues i - Complex.I) /
      (hH1.eigenvalues i + Complex.I) := by
    have h4 : star U * (z • (H - Complex.I • 1)) * U =
        (star U * (H + Complex.I • 1) * U) * (star U * w * U) := by
      rw [h1, mul_assoc (star U * _), ← mul_assoc U, ← mul_assoc U, hU', one_mul]
      simp only [mul_assoc]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, mul_one, hU,
      h2, one_mul] at h4
    ext i j
    have h5 := congrFun (congrFun h4 i) j
    have h6 : (hH1.eigenvalues i + Complex.I : ℂ) ≠ 0 := fun h => by
      simpa using congrArg Complex.im h
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, smul_eq_mul,
      ← add_mul] at h5
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq, one_apply_eq, mul_one] at h5
      rw [diagonal_apply_eq, eq_div_iff h6, mul_comm, ← h5]
    · rw [diagonal_apply_ne _ hij, one_apply_ne hij, mul_zero, sub_zero, mul_zero] at h5
      rw [diagonal_apply_ne _ hij]
      exact (mul_eq_zero.1 h5.symm).resolve_left h6
  rw [← h3, mul_assoc, mul_assoc, hU', mul_one, ← mul_assoc, hU', one_mul]

/-- **Every special unitary matrix is a commutator.** -/
theorem exists_commutator_eq {n : ℕ} (w : specialUnitaryGroup (Fin n) ℂ) :
    ∃ a b : specialUnitaryGroup (Fin n) ℂ, ⁅a, b⁆ = w := by
  obtain _ | m := n
  · exact ⟨1, 1, Subtype.ext (Subsingleton.elim _ _)⟩
  obtain ⟨U, hU, d, hw⟩ := exists_eq_conj_diagonal w.2.1
  have hU1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hU2 : U * star U = 1 := mem_unitaryGroup_iff.1 hU
  have hd : diagonal d ∈ unitaryGroup (Fin (m + 1)) ℂ := by
    have h : diagonal d = star U * w.1 * U := by
      rw [hw, ← mul_assoc, ← mul_assoc, hU1, one_mul, mul_assoc, hU1, mul_one]
    rw [h]
    exact mul_mem (mul_mem (Unitary.star_mem hU) w.2.1) hU
  have hd1 : ∏ i, d i = 1 := by
    have h := congrArg det hw
    rw [(mem_specialUnitaryGroup_iff.1 w.2).2, det_mul, det_mul, mul_right_comm, ← det_mul, hU2,
      det_one, one_mul, det_diagonal] at h
    exact h.symm
  -- the partial products of the eigenvalues
  let d' : ℕ → ℂ := fun j => if h : j < m + 1 then d ⟨j, h⟩ else 1
  let t : Fin (m + 1) → ℂ := fun i => ∏ j ∈ Finset.range i, d' j
  have hd' (i : Fin (m + 1)) : d' i = d i := dif_pos i.2
  have ht : ∀ i, t (finRotate _ i) = d i * t i := fun i => by
    rw [mul_comm, ← hd', ← Finset.prod_range_succ]
    rcases eq_or_ne i (Fin.last m) with rfl | hi
    · rw [finRotate_last, Fin.val_last, Finset.prod_range]
      exact (Finset.prod_range_zero _).trans (hd1.symm.trans (Finset.prod_congr rfl fun i _ =>
        (hd' i).symm))
    · exact congrArg (fun k => ∏ j ∈ Finset.range k, d' j) (coe_finRotate_of_ne_last hi)
  have hT : diagonal t ∈ unitaryGroup (Fin (m + 1)) ℂ := by
    have h1 (i) : star (d i) * d i = 1 := by
      have h2 := congrFun (congrFun (mem_unitaryGroup_iff'.1 hd) i) i
      simpa [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] using h2
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj => ?_
    have h2 := h1 ⟨j, (Finset.mem_range.1 hj).trans i.2⟩
    rwa [← hd'] at h2
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (finRotate (m + 1)).permMatrix ℂ
  have hP : P ∈ unitaryGroup (Fin (m + 1)) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
    simp
  have h1 : P * diagonal t = diagonal d * diagonal t * P := by
    ext i j
    rw [diagonal_mul_diagonal, mul_diagonal, diagonal_mul, ← ht]
    by_cases h : finRotate _ i = j
    · rw [h, mul_comm]
    · have hP0 : P i j = 0 := by
        rw [finRotate_apply] at h
        simp [P, PEquiv.toMatrix_apply, h]
      rw [hP0, zero_mul, mul_zero]
  obtain ⟨c, hc, hc'⟩ := exists_smul_mem_specialUnitaryGroup m.succ_pos
    (mul_mem (mul_mem hU hP) (Unitary.star_mem hU))
  obtain ⟨k, hk, hk'⟩ := exists_smul_mem_specialUnitaryGroup m.succ_pos
    (mul_mem (mul_mem hU hT) (Unitary.star_mem hU))
  refine ⟨⟨_, hc'⟩, ⟨_, hk'⟩, ?_⟩
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Subtype.ext ?_
  change c • (U * P * star U) * k • (U * diagonal t * star U) =
    w.1 * k • (U * diagonal t * star U) * c • (U * P * star U)
  have h2 (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
      U * A * star U * (U * B * star U) = U * (A * B) * star U := by
    rw [mul_assoc (U * A), ← mul_assoc (star U), ← mul_assoc (star U), hU1, one_mul]
    simp only [mul_assoc]
  rw [hw]
  simp only [smul_mul_assoc, mul_smul_comm, h2, h1]
  rw [smul_comm]

end TwistedModuli
