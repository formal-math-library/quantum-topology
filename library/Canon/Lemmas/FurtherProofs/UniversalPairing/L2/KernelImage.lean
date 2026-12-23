/-
Projections onto kernels and onto images of kernels as limits of polynomials.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Projections as limits of polynomials

The distance, summed over an orthonormal basis, between the projection onto the kernel of a
symmetric operator and a polynomial in the operator is a sum over the non-zero eigenvalues.  The
projection onto the image of a kernel has a bound of the same kind.

## Main results

* `Canon.ProfiniteBoundary.sum_norm_sq_starProjection_ker_sub`: the kernel;
* `Canon.ProfiniteBoundary.sum_norm_sq_starProjection_map_sub_le`: the image of a subspace.
-/

open Finset Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A power of `1 - T / K` on an eigenvector. -/
theorem one_sub_smul_pow_apply {T : End ℝ V} {v : V} {μ : ℝ} (h : T v = μ • v) (K : ℝ) (q : ℕ) :
    ((1 - K⁻¹ • T) ^ q) v = (1 - μ / K) ^ q • v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Module.End.mul_apply]
    have : (1 - K⁻¹ • T) v = (1 - μ / K) • v := by
      simp [h, sub_smul, smul_smul, div_eq_inv_mul]
    rw [this, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- The quadratic form of an operator in a basis of eigenvectors. -/
theorem inner_apply_self_eq_sum {n : Type*} [Fintype n] {S : End ℝ V} (f : OrthonormalBasis n ℝ V)
    {μ : n → ℝ} (hf : ∀ i, S (f i) = μ i • f i) (v : V) :
    ⟪S v, v⟫ = ∑ i, ⟪v, f i⟫ ^ 2 * μ i := by
  have hS : S v = ∑ i, (⟪v, f i⟫ * μ i) • f i := by
    conv_lhs => rw [← f.sum_repr' v, map_sum]
    simp_rw [map_smul, hf, smul_smul, real_inner_comm]
  rw [hS, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, real_inner_comm]
  simp only [conj_trivial]
  ring

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]

/-- The sum of the squares of the norms of the images of an orthonormal basis is that of the
adjoint. -/
theorem sum_norm_sq_eq_adjoint {n m : Type*} [Fintype n] [Fintype m] (b : OrthonormalBasis n ℝ V)
    (u : OrthonormalBasis m ℝ U) (D : V →ₗ[ℝ] U) :
    ∑ i, ‖D (b i)‖ ^ 2 = ∑ k, ‖D.adjoint (u k)‖ ^ 2 := by
  calc ∑ i, ‖D (b i)‖ ^ 2 = ∑ i, ∑ k, ‖⟪u k, D (b i)⟫‖ ^ 2 :=
        sum_congr rfl fun i _ => (u.sum_sq_norm_inner_right _).symm
    _ = ∑ k, ∑ i, ‖⟪D.adjoint (u k), b i⟫‖ ^ 2 := by
        simp_rw [LinearMap.adjoint_inner_left]
        exact sum_comm
    _ = _ := sum_congr rfl fun k _ => b.sum_sq_norm_inner_left _

/-- The sum of the squares of the norms of the images of an orthonormal basis does not depend on
the basis. -/
theorem sum_norm_sq_eq {n m : Type*} [Fintype n] [Fintype m] (b : OrthonormalBasis n ℝ V)
    (c : OrthonormalBasis m ℝ V) (D : V →ₗ[ℝ] U) :
    ∑ i, ‖D (b i)‖ ^ 2 = ∑ j, ‖D (c j)‖ ^ 2 := by
  rw [sum_norm_sq_eq_adjoint b (stdOrthonormalBasis ℝ U),
    sum_norm_sq_eq_adjoint c (stdOrthonormalBasis ℝ U)]

/-- The distance of a power of `1 - T / K` from the projection onto the kernel. -/
theorem sum_norm_sq_starProjection_ker_sub {n : Type*} [Fintype n] {T : End ℝ V}
    (hT : T.IsSymmetric) (f : OrthonormalBasis n ℝ V) {μ : n → ℝ} (hf : ∀ i, T (f i) = μ i • f i)
    (K : ℝ) (q : ℕ) :
    ∑ i, ‖(LinearMap.ker T).starProjection (f i) - ((1 - K⁻¹ • T) ^ q) (f i)‖ ^ 2 =
      ∑ i, if μ i = 0 then 0 else (1 - μ i / K) ^ (2 * q) := by
  refine sum_congr rfl fun i _ => ?_
  rw [one_sub_smul_pow_apply (hf i)]
  split_ifs with hi
  · rw [Submodule.starProjection_eq_self_iff.2 (by simp [hf, hi])]
    simp [hi]
  · have : (LinearMap.ker T).starProjection (f i) = 0 := by
      refine (Submodule.starProjection_apply_eq_zero_iff _).2 fun v hv => ?_
      have h := hT v (f i)
      rw [LinearMap.mem_ker.1 hv, inner_zero_left, hf, inner_smul_right] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hi
    rw [this, zero_sub, norm_neg, norm_smul, f.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs,
      mul_comm, pow_mul]

/-- **The projection onto the image of a subspace.**  `S` is an operator whose kernel is the part
of the subspace `Z` that `r` kills and whose quadratic form on `Z` is that of `r`.  Then the
polynomials `1 - (1 - r Π r* / K)^q` are near the projection onto `r Z` if `S` has few small
eigenvalues. -/
theorem sum_norm_sq_starProjection_map_sub_le {n m : Type*} [Fintype n] [Fintype m]
    {S : End ℝ V} (f : OrthonormalBasis n ℝ V) {μ : n → ℝ}
    (hf : ∀ i, S (f i) = μ i • f i) {K : ℝ} (hK : 0 < K) (hμK : ∀ i, μ i ≤ K)
    (Z : Submodule ℝ V) (r : V →ₗ[ℝ] U)
    (hZ : ∀ z ∈ Z, ⟪S z, z⟫ = ‖r z‖ ^ 2) (hker : ∀ v, S v = 0 → v ∈ Z ∧ r v = 0)
    (u : OrthonormalBasis m ℝ U) (q : ℕ) :
    ∑ i, ‖(Z.map r).starProjection (u i) -
        (1 - (1 - K⁻¹ • (r ∘ₗ (Z.starProjection : V →ₗ[ℝ] V) ∘ₗ r.adjoint)) ^ q) (u i)‖ ^ 2 ≤
      ∑ i, if μ i = 0 then 0 else (1 - μ i / K) ^ (2 * q) := by
  set b : End ℝ U := r ∘ₗ (Z.starProjection : V →ₗ[ℝ] V) ∘ₗ r.adjoint with hb
  have hbi : ∀ x y, ⟪b x, y⟫ = ⟪Z.starProjection (r.adjoint x), Z.starProjection (r.adjoint y)⟫ :=
    fun x y => by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
        (Submodule.starProjection_apply_mem _ _), ← Submodule.inner_starProjection_left_eq_right,
        LinearMap.adjoint_inner_right]
      rfl
  have hbs : b.IsSymmetric := fun x y => by
    rw [hbi, real_inner_comm, ← hbi, real_inner_comm]
  let e := hbs.eigenvectorBasis rfl
  let ν := hbs.eigenvalues rfl
  have he : ∀ i, b (e i) = ν i • e i := fun i => hbs.apply_eigenvectorBasis rfl i
  let v : Fin (finrank ℝ U) → V := fun i => Z.starProjection (r.adjoint (e i))
  have hvZ : ∀ i, v i ∈ Z := fun i => Submodule.starProjection_apply_mem _ _
  have hrv : ∀ i, r (v i) = ν i • e i := he
  have hvv : ∀ i j, ⟪v i, v j⟫ = if i = j then ν i else 0 := fun i j => by
    rw [← hbi, he, inner_smul_left, e.inner_eq_ite]
    simp
  have hν : ∀ i, 0 ≤ ν i := fun i => by
    have := hvv i i
    rw [if_pos rfl] at this
    exact this ▸ real_inner_self_nonneg
  -- change to the eigenvectors
  let D : U →ₗ[ℝ] U := ((Z.map r).starProjection : U →ₗ[ℝ] U) - (1 - (1 - K⁻¹ • b) ^ q)
  have hD : ∀ x, (Z.map r).starProjection x - (1 - (1 - K⁻¹ • b) ^ q) x = D x := fun x => rfl
  simp_rw [hD]
  rw [sum_norm_sq_eq u e D]
  have hDe : ∀ i, ‖D (e i)‖ ^ 2 = if ν i = 0 then 0 else (1 - ν i / K) ^ (2 * q) := fun i => by
    rw [← hD, LinearMap.sub_apply, one_sub_smul_pow_apply (he i)]
    split_ifs with hi
    · have hv0 : v i = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by rw [hvv, if_pos rfl, hi])
      have : (Z.map r).starProjection (e i) = 0 := by
        refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [← LinearMap.adjoint_inner_right, ← Submodule.starProjection_eq_self_iff.2 hz,
          Submodule.inner_starProjection_left_eq_right]
        exact (congrArg (fun w => ⟪z, w⟫) hv0).trans (inner_zero_right _)
      rw [this]
      simp [hi]
    · have : (Z.map r).starProjection (e i) = e i := by
        refine Submodule.starProjection_eq_self_iff.2 ⟨(ν i)⁻¹ • v i, Z.smul_mem _ (hvZ i), ?_⟩
        rw [map_smul, hrv, smul_smul, inv_mul_cancel₀ hi, one_smul]
      rw [this, Module.End.one_apply, sub_sub_cancel, norm_smul, e.norm_eq_one, mul_one,
        Real.norm_eq_abs, sq_abs, mul_comm, pow_mul]
  simp_rw [hDe]
  -- the vectors `v i` for non-zero eigenvalues, made of length one
  let w : {i // ν i ≠ 0} → V := fun i => (√(ν i))⁻¹ • v i
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, hvv]
    rcases eq_or_ne i j with rfl | hij
    · have hs : √(ν i) ≠ 0 := (Real.sqrt_ne_zero (hν i)).2 i.2
      rw [if_pos rfl, if_pos rfl, conj_trivial]
      field_simp
      rw [Real.sq_sqrt (hν i)]
    · rw [if_neg (Subtype.val_injective.ne hij), if_neg hij, mul_zero, mul_zero]
  have hwS : ∀ i, ⟪S (w i), w i⟫ = ν i := fun i => by
    have hs : √(ν i) ≠ 0 := (Real.sqrt_ne_zero (hν i)).2 i.2
    rw [hZ _ (Z.smul_mem _ (hvZ i)), map_smul, hrv, smul_smul, norm_smul, e.norm_eq_one, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hν i), sq,
      inv_mul_cancel_left₀ i.2]
  have hwf : ∀ i a, μ a = 0 → ⟪w i, f a⟫ = 0 := fun i a ha => by
    obtain ⟨hfZ, hrf⟩ := hker (f a) (by rw [hf, ha, zero_smul])
    rw [inner_smul_left]
    refine mul_eq_zero_of_right _ ?_
    rw [← Submodule.starProjection_eq_self_iff.2 hfZ,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hvZ i)]
    change ⟪Z.starProjection (r.adjoint (e i)), f a⟫ = 0
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hfZ,
      LinearMap.adjoint_inner_left, hrf, inner_zero_right]
  have hsum : ∀ i, ∑ a, ⟪w i, f a⟫ ^ 2 = 1 := fun i => by
    have := f.sum_sq_norm_inner_left (w i)
    simpa [hw.1 i] using this
  have key : ∀ i : {i // ν i ≠ 0}, (1 - ν i / K) ^ (2 * q) ≤
      ∑ a, ⟪w i, f a⟫ ^ 2 * if μ a = 0 then 0 else (1 - μ a / K) ^ (2 * q) := fun i => by
    have h1 : 1 - ν i / K = ∑ a, ⟪w i, f a⟫ ^ 2 * (1 - μ a / K) := by
      rw [← hwS i, inner_apply_self_eq_sum f hf, sum_div]
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum, mul_div_assoc]
    rw [h1]
    refine (Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun a _ => sq_nonneg _) (hsum i)
      (fun a _ => sub_nonneg.2 ((div_le_one hK).2 (hμK a))) _).trans (sum_le_sum fun a _ => ?_)
    split_ifs with ha
    · rw [hwf i a ha]
      simp
    · exact le_rfl
  have hpos : ∀ a, 0 ≤ if μ a = 0 then 0 else (1 - μ a / K) ^ (2 * q) := fun a => by
    split_ifs
    exacts [le_rfl, (even_two_mul q).pow_nonneg _]
  calc ∑ i, (if ν i = 0 then 0 else (1 - ν i / K) ^ (2 * q))
      = ∑ i : {i // ν i ≠ 0}, (1 - ν i / K) ^ (2 * q) := by
        rw [← sum_subtype (univ.filter fun i => ν i ≠ 0) (by simp)
          fun i => (1 - ν i / K) ^ (2 * q), sum_filter]
        simp_rw [ite_not]
    _ ≤ ∑ i : {i // ν i ≠ 0}, ∑ a, ⟪w i, f a⟫ ^ 2 *
          if μ a = 0 then 0 else (1 - μ a / K) ^ (2 * q) :=
        sum_le_sum fun i _ => key i
    _ = ∑ a, (∑ i : {i // ν i ≠ 0}, ⟪w i, f a⟫ ^ 2) *
          if μ a = 0 then 0 else (1 - μ a / K) ^ (2 * q) := by
        rw [sum_comm]
        simp_rw [sum_mul]
    _ ≤ ∑ a, 1 * if μ a = 0 then 0 else (1 - μ a / K) ^ (2 * q) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (hpos a)
        have := hw.sum_inner_products_le (x := f a) (s := univ)
        simpa using this
    _ = _ := by simp_rw [one_mul]

end Canon.ProfiniteBoundary
