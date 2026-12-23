/-
The signature of a Seifert matrix with trivial Alexander polynomial.
-/
import Canon.Lemmas.Inertia.Isotropic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The signature of a matrix with a trivial pencil

Let `V` be a real square matrix of size `2 g` with `det (t V - Vᵀ) = t ^ g` for all `t`, as for a
Seifert matrix of a knot with trivial Alexander polynomial.  Then `J = V - Vᵀ` is invertible and
`E = J⁻¹ V` has the characteristic polynomial `X ^ g (X - 1) ^ g`.  The generalised eigenspaces
for `0` and `1` are isotropic for `J`, as `Eᵀ J = J (1 - E)`, hence for `V`, and one of them has
dimension at least `g`.  So `V + Vᵀ` has signature `0`.

## Main results

* `Matrix.signature_add_transpose_eq_zero_of_det_pencil`.
-/

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `Eᵀ J = J F` for two square matrices `E`, `F`, and `F ^ g` is injective on the kernel of
`E ^ g`, and preserves it, then this kernel is isotropic for `J`. -/
theorem dotProduct_mulVec_eq_zero_of_pow {E F J : Matrix n n ℝ} (h : Eᵀ * J = J * F)
    (hcomm : Commute E F) (g : ℕ)
    (hinj : ∀ y, (E ^ g) *ᵥ y = 0 → (F ^ g) *ᵥ y = 0 → y = 0)
    {x y : n → ℝ} (hx : (E ^ g) *ᵥ x = 0) (hy : (E ^ g) *ᵥ y = 0) : x ⬝ᵥ J *ᵥ y = 0 := by
  let K : Submodule ℝ (n → ℝ) := LinearMap.ker (mulVecLin (E ^ g))
  have hK : ∀ v ∈ K, mulVecLin (F ^ g) v ∈ K := by
    intro v hv
    simp only [K, LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, (hcomm.pow_pow g g).eq, ← mulVec_mulVec, hv, mulVec_zero]
  let f : K →ₗ[ℝ] K := (mulVecLin (F ^ g)).restrict hK
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (hinj _ v.2 (congrArg Subtype.val hv))
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hf) ⟨y, hy⟩
  have hz' : (F ^ g) *ᵥ (z : n → ℝ) = y := congrArg Subtype.val hz
  have hpow : ∀ k : ℕ, (E ^ k)ᵀ * J = J * F ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', transpose_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  rw [← hz', mulVec_mulVec, ← hpow, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm,
    ← dotProduct_mulVec, hx, dotProduct_zero]

/-- A matrix `V` of size `2 g` with `det (t V - Vᵀ) = t ^ g` for all positive `t` has
signature `0` of `V + Vᵀ`, if this has nonzero determinant. -/
theorem signature_add_transpose_eq_zero_of_det_pencil {V : Matrix n n ℝ} {g : ℕ}
    (hcard : Fintype.card n = 2 * g) (h : ∀ t : ℝ, 0 < t → (t • V - Vᵀ).det = t ^ g)
    (hdet : (V + Vᵀ).det ≠ 0) : (V + Vᵀ).signature = 0 := by
  set J : Matrix n n ℝ := V - Vᵀ with hJdef
  have hJ : J.det = 1 := by simpa [hJdef] using h 1 one_pos
  have hJu : IsUnit J.det := by rw [hJ]; exact isUnit_one
  set E : Matrix n n ℝ := J⁻¹ * V with hE
  have hJE : J * E = V := by rw [hE, ← Matrix.mul_assoc, mul_nonsing_inv _ hJu, Matrix.one_mul]
  have hpoly : E.charpoly = X ^ g * (X - 1) ^ g := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (1 : ℝ)).mono fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 < x := lt_trans one_pos hx1
    have h1 : J * (scalar n x - E) = x • (((x - 1) / x) • V - Vᵀ) := by
      rw [Matrix.mul_sub, hJE, smul_sub, smul_smul, mul_div_cancel₀ _ hx0.ne', hJdef,
        scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, smul_sub,
        sub_smul, one_smul]
      abel
    show E.charpoly.eval x = (X ^ g * (X - 1) ^ g : ℝ[X]).eval x
    rw [eval_charpoly]
    have h2 := congrArg det h1
    rw [det_mul, hJ, one_mul, det_smul, h _ (div_pos (by linarith) hx0), hcard] at h2
    rw [h2, div_pow]
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    field_simp
    ring
  have hEJ : Eᵀ * J = J * (1 - E) := by
    have hJt : Jᵀ = -J := by simp [hJdef]
    have h1 : Eᵀ * Jᵀ = Vᵀ := by rw [← transpose_mul, hJE]
    rw [hJt, Matrix.mul_neg, neg_eq_iff_eq_neg] at h1
    rw [h1, Matrix.mul_sub, Matrix.mul_one, hJE, hJdef]
    abel
  have hFJ : (1 - E)ᵀ * J = J * E := by
    rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul, hEJ, Matrix.mul_sub,
      Matrix.mul_one]
    abel
  have hcomm : Commute E (1 - E) := (Commute.one_right E).sub_right (Commute.refl E)
  -- the two kernels are disjoint and span everything
  have hcop : IsCoprime (X ^ g : ℝ[X]) ((1 - X) ^ g) := by
    refine IsCoprime.pow ⟨1, 1, ?_⟩
    ring
  let φ : Matrix n n ℝ ≃ₐ[ℝ] Module.End ℝ (n → ℝ) := Matrix.toLinAlgEquiv'
  have haev : ∀ p : ℝ[X], aeval (φ E) p = φ (aeval E p) := fun p =>
    Polynomial.aeval_algHom_apply φ E p
  have h0 : aeval (φ E) ((X : ℝ[X]) ^ g) = φ (E ^ g) := by rw [haev, map_pow, aeval_X]
  have h1 : aeval (φ E) ((1 - X : ℝ[X]) ^ g) = φ ((1 - E) ^ g) := by
    rw [haev, map_pow, map_sub, map_one, aeval_X]
  have hdisj := disjoint_ker_aeval_of_isCoprime (φ E) hcop
  have hsup := sup_ker_aeval_eq_ker_aeval_mul_of_coprime (φ E) hcop
  have hall : aeval (φ E) ((X : ℝ[X]) ^ g * (1 - X) ^ g) = 0 := by
    rw [haev]
    have : (X : ℝ[X]) ^ g * (1 - X) ^ g = (-1) ^ g * E.charpoly := by
      rw [hpoly, mul_left_comm, ← mul_pow (-1 : ℝ[X]), neg_one_mul, neg_sub]
    rw [this, map_mul, Matrix.aeval_self_charpoly, mul_zero, map_zero]
  rw [hall, LinearMap.ker_zero, h0, h1] at hsup
  rw [h0, h1] at hdisj
  set K0 := LinearMap.ker (φ (E ^ g)) with hK0
  set K1 := LinearMap.ker (φ ((1 - E) ^ g)) with hK1
  have hinj : ∀ y, (E ^ g) *ᵥ y = 0 → ((1 - E) ^ g) *ᵥ y = 0 → y = 0 := fun y a b =>
    (Submodule.disjoint_def.1 hdisj) y a b
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq K0 K1
  rw [hsup, hdisj.eq_bot, finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card,
    hcard] at hdim
  -- both kernels are isotropic
  have hq : ∀ v : n → ℝ, v ⬝ᵥ (V + Vᵀ) *ᵥ v = 2 * (v ⬝ᵥ J *ᵥ (E *ᵥ v)) := by
    intro v
    rw [mulVec_mulVec, hJE, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm v
      (v ᵥ* V), ← dotProduct_mulVec]
    ring
  have hiso0 : ∀ v ∈ K0, v ⬝ᵥ (V + Vᵀ) *ᵥ v = 0 := by
    intro v hv
    have hv' : (E ^ g) *ᵥ v = 0 := hv
    rw [hq, dotProduct_mulVec_eq_zero_of_pow hEJ hcomm g hinj hv', mul_zero]
    rw [mulVec_mulVec, (Commute.pow_self E g).eq, ← mulVec_mulVec, hv', mulVec_zero]
  have hiso1 : ∀ v ∈ K1, v ⬝ᵥ (V + Vᵀ) *ᵥ v = 0 := by
    intro v hv
    have hv' : ((1 - E) ^ g) *ᵥ v = 0 := hv
    rw [hq, dotProduct_mulVec_eq_zero_of_pow hFJ hcomm.symm g (fun y a b => hinj y b a) hv',
      mul_zero]
    rw [mulVec_mulVec, (hcomm.symm.pow_left g).eq, ← mulVec_mulVec, hv', mulVec_zero]
  have hH : (V + Vᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
      add_comm]
  rcases le_total (Module.finrank ℝ K0) (Module.finrank ℝ K1) with hle | hle
  · exact hH.signature_eq_zero_of_isotropic hdet K1 hiso1 (by omega)
  · exact hH.signature_eq_zero_of_isotropic hdet K0 hiso0 (by omega)

end Matrix
