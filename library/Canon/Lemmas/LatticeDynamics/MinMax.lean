/-
Comparison of eigenvalues with quadratic forms on subspaces.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bounds on the sorted eigenvalues from subspaces

The easy half of the min-max principle for a symmetric operator on a finite-dimensional inner
product space, with the eigenvalues listed in decreasing order.

* `LatticeDynamics.le_eigenvalues_of_subspace`: a lower bound from a large subspace.
* `LatticeDynamics.eigenvalues_le_of_subspace`: an upper bound from a large subspace.
* `LatticeDynamics.spectral_bands_of_relBound`: the two bands under a relatively bounded
  perturbation.
-/

open Module Finset
open scoped InnerProductSpace

namespace LatticeDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : E →ₗ[ℂ] E} {n : ℕ}

/-- The quadratic form of a symmetric operator in its eigenvector basis. -/
theorem re_inner_apply_eq_sum (hT : T.IsSymmetric) (hn : finrank ℂ E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_ℂ
      = ∑ j, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner (T x) x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT x, hT.apply_eigenvectorBasis, inner_smul_right, OrthonormalBasis.repr_apply_apply,
    mul_assoc, ← inner_conj_symm x (hT.eigenvectorBasis hn j), RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

/-- A subspace of dimension more than the number of indices in `s` contains a nonzero vector whose
coordinates in `s` vanish. -/
theorem exists_repr_eq_zero (b : OrthonormalBasis (Fin n) ℂ E) (s : Finset (Fin n))
    (U : Submodule ℂ E) (hU : s.card < finrank ℂ U) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ j ∈ s, b.repr x j = 0 := by
  let f : U →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun x j => b.repr (x : E) j
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_pi] using hU)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨x, x.2, by simpa using hx0, fun j hj => congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩⟩

/-- If the form of `T` is at least `m` on a subspace of dimension more than `i`, the `i`-th largest
eigenvalue is at least `m`. -/
theorem le_eigenvalues_of_subspace (hT : T.IsSymmetric) (hn : finrank ℂ E = n) (i : Fin n)
    (U : Submodule ℂ E) (hU : (i : ℕ) < finrank ℂ U) {m : ℝ}
    (h : ∀ x ∈ U, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_ℂ) : m ≤ hT.eigenvalues hn i := by
  obtain ⟨x, hxU, hx0, hx⟩ :=
    exists_repr_eq_zero (hT.eigenvectorBasis hn) (Finset.Iio i) U (by simpa using hU)
  have hsum : ∑ j, ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  refine le_of_mul_le_mul_right ((h x hxU).trans ?_) (by positivity : 0 < ‖x‖ ^ 2)
  rw [re_inner_apply_eq_sum hT hn, ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j < i
  · simp [hx j (Finset.mem_Iio.2 hj)]
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (not_lt.1 hj)) (sq_nonneg _)

/-- If the form of `T` is at most `M` on a subspace of dimension at least `n - i`, the `i`-th
largest eigenvalue is at most `M`. -/
theorem eigenvalues_le_of_subspace (hT : T.IsSymmetric) (hn : finrank ℂ E = n) (i : Fin n)
    (U : Submodule ℂ E) (hU : n - i ≤ finrank ℂ U) {M : ℝ}
    (h : ∀ x ∈ U, RCLike.re ⟪T x, x⟫_ℂ ≤ M * ‖x‖ ^ 2) : hT.eigenvalues hn i ≤ M := by
  have hi := i.2
  obtain ⟨x, hxU, hx0, hx⟩ := exists_repr_eq_zero (hT.eigenvectorBasis hn) (Finset.Ioi i) U
    (by rw [Fin.card_Ioi]; omega)
  have hsum : ∑ j, ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  refine le_of_mul_le_mul_right (le_trans ?_ (h x hxU)) (by positivity : 0 < ‖x‖ ^ 2)
  rw [re_inner_apply_eq_sum hT hn, ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : i < j
  · simp [hx j (Finset.mem_Ioi.2 hj)]
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn (not_lt.1 hj)) (sq_nonneg _)

/-- A relatively bounded perturbation of a nonnegative operator with gap one above a `k`-dimensional
kernel has `k` eigenvalues within `δ` of the shift `e` and the others at distance at least
`1 - b - δ` above it. -/
theorem spectral_bands_of_relBound (hT : T.IsSymmetric) (hn : finrank ℂ E = n)
    {H W : E →ₗ[ℂ] E} {e b δ : ℝ} (hb : b ≤ 1) (K : Submodule ℂ E)
    (hsplit : ∀ x, T x = H x + W x + (e : ℂ) • x) (hH : ∀ x, 0 ≤ RCLike.re ⟪H x, x⟫_ℂ)
    (hK : ∀ x ∈ K, H x = 0) (hgap : ∀ x ∈ Kᗮ, ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ)
    (hW : ∀ x, |RCLike.re ⟪W x, x⟫_ℂ| ≤ b * RCLike.re ⟪H x, x⟫_ℂ + δ * ‖x‖ ^ 2) :
    (∀ i, e - δ ≤ hT.eigenvalues hn i) ∧
      (∀ i : Fin n, n - finrank ℂ K ≤ i → hT.eigenvalues hn i ≤ e + δ) ∧
      ∀ i : Fin n, (i : ℕ) < n - finrank ℂ K → e + (1 - b) - δ ≤ hT.eigenvalues hn i := by
  have hform : ∀ x, RCLike.re ⟪T x, x⟫_ℂ
      = RCLike.re ⟪H x, x⟫_ℂ + RCLike.re ⟪W x, x⟫_ℂ + e * ‖x‖ ^ 2 := fun x => by
    rw [hsplit, inner_add_left, inner_add_left, map_add, map_add, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hlow : ∀ x, (1 - b) * RCLike.re ⟪H x, x⟫_ℂ + (e - δ) * ‖x‖ ^ 2
      ≤ RCLike.re ⟪T x, x⟫_ℂ := fun x => by
    linarith [hform x, (abs_le.1 (hW x)).1]
  refine ⟨fun i => le_eigenvalues_of_subspace hT hn i ⊤ (by simp [hn]) fun x _ => ?_,
    fun i hi => eigenvalues_le_of_subspace hT hn i K (by omega) fun x hx => ?_,
    fun i hi => le_eigenvalues_of_subspace hT hn i Kᗮ
      (by have := K.finrank_add_finrank_orthogonal; omega) fun x hx => ?_⟩
  · nlinarith [hlow x, hH x]
  · have h := hW x
    rw [hK x hx, inner_zero_left, map_zero, mul_zero, zero_add] at h
    linarith [hform x, (abs_le.1 h).2, show RCLike.re ⟪H x, x⟫_ℂ = 0 by simp [hK x hx]]
  · nlinarith [hlow x, hgap x hx]

end LatticeDynamics
