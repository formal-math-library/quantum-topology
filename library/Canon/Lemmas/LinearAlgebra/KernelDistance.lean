import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
# A linear map from a finite-dimensional space is bounded below modulo its kernel

For a linear map `L` out of a finite-dimensional normed space, the distance of a vector `x` to the
kernel of `L` is at most a constant times `‖L x‖`; the kernel element may be chosen linearly in
`x`.

## Main results

* `LinearMap.exists_forall_exists_mem_ker_norm_sub_le`: the estimate for normed spaces.
* `LinearMap.exists_forall_exists_mem_ker_sum_normSq_le`: the estimate for complex coordinate
  spaces, with sums of squares.
* `LinearMap.exists_forall_exists_mem_ker_sum_mul_normSq_le`: the estimate for a linear map out of
  a finite-dimensional complex vector space, in coordinates on the source and on the target, with
  weighted sums of squares.
-/

open scoped NNReal

/-- The square of the supremum norm of a finite family of complex numbers is at most the sum of
the squares of their absolute values. -/
theorem Complex.sq_norm_le_sum_normSq {κ : Type*} [Fintype κ] (w : κ → ℂ) :
    ‖w‖ ^ 2 ≤ ∑ j, Complex.normSq (w j) := by
  have h0 : 0 ≤ ∑ j, Complex.normSq (w j) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  rw [← Real.sq_sqrt h0]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.sq_norm]
  exact Finset.single_le_sum (f := fun j => Complex.normSq (w j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A linear map `L` out of a finite-dimensional normed space is bounded below modulo its kernel:
there is a constant `C` such that every `x` has an element `k` of the kernel with
`‖x - k‖ ≤ C * ‖L x‖`. -/
theorem exists_forall_exists_mem_ker_norm_sub_le (L : E →ₗ[𝕜] F) :
    ∃ C : ℝ≥0, ∀ x, ∃ k ∈ LinearMap.ker L, ‖x - k‖ ≤ C * ‖L x‖ := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker L)
  have hker : LinearMap.ker (L.domRestrict W) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have h1 : (w : E) ∈ LinearMap.ker L ⊓ W :=
      Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hw), w.2⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at h1
    exact Subtype.ext h1
  obtain ⟨C, -, hC⟩ := (L.domRestrict W).exists_antilipschitzWith hker
  refine ⟨C, fun x => ?_⟩
  obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1
    (hW.sup_eq_top ▸ Submodule.mem_top : x ∈ LinearMap.ker L ⊔ W)
  refine ⟨k, hk, ?_⟩
  have h2 : ‖w‖ ≤ C * ‖L w‖ := hC.le_mul_norm (map_zero _) ⟨w, hw⟩
  have h3 : L (k + w) = L w := by rw [map_add, LinearMap.mem_ker.1 hk, zero_add]
  rw [add_sub_cancel_left, h3]
  exact h2

/-- A linear map `L` of complex coordinate spaces is bounded below modulo its kernel, for the sums
of squares: there is a constant `C ≥ 0` such that every `x` has an element `k` of the kernel with
`∑ i, |x i - k i|² ≤ C * ∑ j, |(L x) j|²`. -/
theorem exists_forall_exists_mem_ker_sum_normSq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ k ∈ LinearMap.ker L,
      ∑ i, Complex.normSq (x i - k i) ≤ C * ∑ j, Complex.normSq (L x j) := by
  obtain ⟨C, hC⟩ := L.exists_forall_exists_mem_ker_norm_sub_le
  refine ⟨Fintype.card ι * (C : ℝ) ^ 2, by positivity, fun x => ?_⟩
  obtain ⟨k, hk, hxk⟩ := hC x
  refine ⟨k, hk, ?_⟩
  have h1 : ‖L x‖ ^ 2 ≤ ∑ j, Complex.normSq (L x j) := Complex.sq_norm_le_sum_normSq _
  calc ∑ i, Complex.normSq (x i - k i) ≤ ∑ _i : ι, ((C : ℝ) * ‖L x‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Complex.sq_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (x - k) i).trans hxk) 2
    _ = Fintype.card ι * (C : ℝ) ^ 2 * ‖L x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ Fintype.card ι * (C : ℝ) ^ 2 * ∑ j, Complex.normSq (L x j) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A linear map `S` out of a finite-dimensional complex vector space is bounded below modulo its
kernel, for weighted sums of squares in coordinates: given coordinates `A` on the source,
injective coordinates `B` on the target and weights `a`, `b` with `b` positive, there is a
constant `C ≥ 0` such that every `x` has an element `y` of the kernel of `S` with
`∑ i, a i * |A (x - y) i|² ≤ C * ∑ j, b j * |B (S x) j|²`. -/
theorem exists_forall_exists_mem_ker_sum_mul_normSq_le {V W ι κ : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype ι] [Fintype κ]
    (S : V →ₗ[ℂ] W) (A : V →ₗ[ℂ] (ι → ℂ)) (B : W →ₗ[ℂ] (κ → ℂ)) (hB : Function.Injective B)
    (a : ι → ℝ) (b : κ → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ y ∈ LinearMap.ker S,
      ∑ i, a i * Complex.normSq (A (x - y) i) ≤ C * ∑ j, b j * Complex.normSq (B (S x) j) := by
  -- coordinates on the source
  let φ : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  obtain ⟨C₀, hC₀, h⟩ :=
    (B ∘ₗ S ∘ₗ φ.symm.toLinearMap).exists_forall_exists_mem_ker_sum_normSq_le
  let A' : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap (A ∘ₗ φ.symm.toLinearMap)
  have ha : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb' : 0 ≤ ∑ j, (b j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.mpr (hb j)).le
  refine ⟨(∑ i, |a i|) * ‖A'‖ ^ 2 * C₀ * ∑ j, (b j)⁻¹,
    mul_nonneg (mul_nonneg (mul_nonneg ha (sq_nonneg _)) hC₀) hb', fun x => ?_⟩
  obtain ⟨k, hk, hxk⟩ := h (φ x)
  have hL : (B ∘ₗ S ∘ₗ φ.symm.toLinearMap) (φ x) = B (S x) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, φ.symm_apply_apply]
  have hA : A (x - φ.symm k) = A' (φ x - k) := by
    show A (x - φ.symm k) = A (φ.symm (φ x - k))
    rw [map_sub φ.symm, φ.symm_apply_apply]
  refine ⟨φ.symm k, LinearMap.mem_ker.mpr (hB ((LinearMap.mem_ker.mp hk).trans (map_zero B).symm)),
    ?_⟩
  rw [hL] at hxk
  have h1 : ∑ i, a i * Complex.normSq (A (x - φ.symm k) i) ≤
      (∑ i, |a i|) * ‖A' (φ x - k)‖ ^ 2 := by
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Complex.sq_norm]
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2)
      (sq_nonneg _) (abs_nonneg _)
  have h2 : ‖A' (φ x - k)‖ ^ 2 ≤ ‖A'‖ ^ 2 * ∑ m, Complex.normSq (φ x m - k m) := by
    calc ‖A' (φ x - k)‖ ^ 2 ≤ (‖A'‖ * ‖φ x - k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (A'.le_opNorm _) 2
      _ = ‖A'‖ ^ 2 * ‖φ x - k‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖A'‖ ^ 2 * ∑ m, Complex.normSq (φ x m - k m) :=
          mul_le_mul_of_nonneg_left (Complex.sq_norm_le_sum_normSq (φ x - k)) (sq_nonneg _)
  have h3 : ∑ j, Complex.normSq (B (S x) j) ≤
      (∑ j, (b j)⁻¹) * ∑ j, b j * Complex.normSq (B (S x) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 : 1 ≤ (∑ k, (b k)⁻¹) * b j := by
      have h5 : (b j)⁻¹ ≤ ∑ k, (b k)⁻¹ :=
        Finset.single_le_sum (fun k _ => (inv_pos.mpr (hb k)).le) (Finset.mem_univ j)
      calc (1 : ℝ) = (b j)⁻¹ * b j := (inv_mul_cancel₀ (hb j).ne').symm
        _ ≤ (∑ k, (b k)⁻¹) * b j := mul_le_mul_of_nonneg_right h5 (hb j).le
    calc Complex.normSq (B (S x) j) = 1 * Complex.normSq (B (S x) j) := (one_mul _).symm
      _ ≤ (∑ k, (b k)⁻¹) * b j * Complex.normSq (B (S x) j) :=
        mul_le_mul_of_nonneg_right h4 (Complex.normSq_nonneg _)
      _ = (∑ k, (b k)⁻¹) * (b j * Complex.normSq (B (S x) j)) := mul_assoc _ _ _
  calc ∑ i, a i * Complex.normSq (A (x - φ.symm k) i)
      ≤ (∑ i, |a i|) * ‖A' (φ x - k)‖ ^ 2 := h1
    _ ≤ (∑ i, |a i|) * (‖A'‖ ^ 2 * ∑ m, Complex.normSq (φ x m - k m)) :=
        mul_le_mul_of_nonneg_left h2 ha
    _ ≤ (∑ i, |a i|) * (‖A'‖ ^ 2 * (C₀ * ∑ j, Complex.normSq (B (S x) j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxk (sq_nonneg _)) ha
    _ ≤ (∑ i, |a i|) * (‖A'‖ ^ 2 * (C₀ * ((∑ j, (b j)⁻¹) *
          ∑ j, b j * Complex.normSq (B (S x) j)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₀) (sq_nonneg _)) ha
    _ = (∑ i, |a i|) * ‖A'‖ ^ 2 * C₀ * (∑ j, (b j)⁻¹) *
          ∑ j, b j * Complex.normSq (B (S x) j) := by ring

end LinearMap
