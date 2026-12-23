/-
Sylvester's law of inertia for complex hermitian matrices.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Sylvester's law of inertia for complex hermitian matrices

For a real number `ε` the number of eigenvalues `λ` of a hermitian matrix `A` with `0 < ε λ` is
the largest dimension of a subspace on which `ε vᴴ A v` is positive.  The choices `ε = 1, -1`
count the positive and the negative eigenvalues.

## Main results

* `Matrix.IsHermitian.finrank_le_card_pos`, `Matrix.IsHermitian.exists_finrank_eq_card_pos`: the
  variational characterisation.
* `Matrix.IsHermitian.eventually_card_pos_eq`: in a continuous family the counts are locally
  constant where the determinant is not zero.
-/

open Filter
open scoped Topology ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

namespace IsHermitian

/-- A hermitian form is the weighted sum of the squares of the coordinates in a unitary basis of
eigenvectors. -/
theorem re_star_dotProduct_mulVec_eigenvectorUnitary (hA : A.IsHermitian) (w : n → ℂ) :
    (star ((hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ w) ⬝ᵥ
        A *ᵥ ((hA.eigenvectorUnitary : Matrix n n ℂ) *ᵥ w)).re =
      ∑ i, hA.eigenvalues i * Complex.normSq (w i) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hd : Uᴴ * A * U = diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    conv_lhs =>
      rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← hU, star_eq_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
    rfl
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hd]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (w i) * ((hA.eigenvalues i : ℂ) * w i) =
      ((hA.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ) by
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]; ring]
  exact Complex.ofReal_re _

/-- A subspace on which `ε vᴴ A v` is positive has dimension at most the number of eigenvalues
`λ` with `0 < ε λ`. -/
theorem finrank_le_card_pos (hA : A.IsHermitian) (ε : ℝ) (W : Submodule ℂ (n → ℂ))
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < ε * (star v ⬝ᵥ A *ᵥ v).re) :
    Module.finrank ℂ W ≤ Fintype.card {i // 0 < ε * hA.eigenvalues i} := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let π : W →ₗ[ℂ] ({i // 0 < ε * hA.eigenvalues i} → ℂ) :=
    LinearMap.pi fun i => (LinearMap.proj i.1).comp (Uᴴ.mulVecLin.comp W.subtype)
  refine (LinearMap.finrank_le_finrank_of_injective (f := π) ?_).trans
    (Module.finrank_fintype_fun_eq_card ℂ).le
  refine (injective_iff_map_eq_zero π).2 fun v hv => ?_
  by_contra hne
  have hpos := hW v v.2 (by simpa using hne)
  have hv' : U *ᵥ (Uᴴ *ᵥ (v : n → ℂ)) = v := by rw [mulVec_mulVec, hUU, one_mulVec]
  rw [← hv', hA.re_star_dotProduct_mulVec_eigenvectorUnitary, Finset.mul_sum] at hpos
  refine absurd hpos (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
  rw [← mul_assoc]
  by_cases hi : 0 < ε * hA.eigenvalues i
  · have h0 : (Uᴴ *ᵥ (v : n → ℂ)) i = 0 := congrFun hv ⟨i, hi⟩
    rw [h0, map_zero, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (Complex.normSq_nonneg _)

/-- There is a subspace of dimension the number of eigenvalues `λ` with `0 < ε λ` on which
`ε vᴴ A v` is positive. -/
theorem exists_finrank_eq_card_pos (hA : A.IsHermitian) (ε : ℝ) :
    ∃ L : ({i // 0 < ε * hA.eigenvalues i} → ℂ) →ₗ[ℂ] n → ℂ, Function.Injective L ∧
      ∀ w, w ≠ 0 → 0 < ε * (star (L w) ⬝ᵥ A *ᵥ L w).re := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let e := Function.ExtendByZero.linearMap ℂ
    (Subtype.val : {i // 0 < ε * hA.eigenvalues i} → n)
  have he : ∀ w i, e w i.1 = w i := fun w i => Subtype.val_injective.extend_apply w 0 i
  have he0 : ∀ w i, ¬ 0 < ε * hA.eigenvalues i → e w i = 0 := fun w i hi =>
    Function.extend_apply' (f := (Subtype.val : {i // 0 < ε * hA.eigenvalues i} → n)) w 0 i
      fun ⟨j, hj⟩ => hi (hj ▸ j.2)
  refine ⟨U.mulVecLin.comp e, fun v w h => ?_, fun w hw => ?_⟩
  · have h' := congrArg (Uᴴ *ᵥ ·) h
    simp only [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, hUU, one_mulVec] at h'
    funext i
    rw [← he v i, h', he]
  · simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [hA.re_star_dotProduct_mulVec_eigenvectorUnitary, Finset.mul_sum]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i.1, Finset.mem_univ _, ?_⟩
    · rw [← mul_assoc]
      by_cases hj : 0 < ε * hA.eigenvalues j
      · exact mul_nonneg hj.le (Complex.normSq_nonneg _)
      · rw [he0 w j hj, map_zero, mul_zero]
    · rw [← mul_assoc, he]
      exact mul_pos i.2 (Complex.normSq_pos.2 hi)

/-- In a continuous family of hermitian matrices the number of eigenvalues `λ` with `0 < ε λ`
does not drop near a parameter. -/
theorem eventually_card_pos_le {X : Type*} [TopologicalSpace X] {F : X → Matrix n n ℂ}
    (hF : ∀ x, (F x).IsHermitian) {x₀ : X} (hc : ContinuousAt F x₀) (ε : ℝ) :
    ∀ᶠ x in 𝓝 x₀, Fintype.card {i // 0 < ε * (hF x₀).eigenvalues i} ≤
      Fintype.card {i // 0 < ε * (hF x).eigenvalues i} := by
  obtain ⟨L, hL, hpos⟩ := (hF x₀).exists_finrank_eq_card_pos ε
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  have hev : ∀ᶠ x in 𝓝 x₀,
      ∀ w ∈ Metric.sphere (0 : {i // 0 < ε * (hF x₀).eigenvalues i} → ℂ) 1,
        0 < ε * (star (L w) ⬝ᵥ F x *ᵥ L w).re := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw => ?_
    have h0 : w ≠ 0 := ne_zero_of_mem_unit_sphere ⟨w, hw⟩
    have hform : Continuous
        fun z : Matrix n n ℂ × ({i // 0 < ε * (hF x₀).eigenvalues i} → ℂ) =>
          ε * (star (L z.2) ⬝ᵥ z.1 *ᵥ L z.2).re :=
      continuous_const.mul (Complex.continuous_re.comp
        ((hcont.comp continuous_snd).star.dotProduct
          (continuous_fst.matrix_mulVec (hcont.comp continuous_snd))))
    have hq : ContinuousAt (fun z : X × ({i // 0 < ε * (hF x₀).eigenvalues i} → ℂ) =>
        ε * (star (L z.2) ⬝ᵥ F z.1 *ᵥ L z.2).re) (x₀, w) :=
      hform.continuousAt.comp (f := fun z : X × _ => (F z.1, z.2))
        ((hc.comp continuousAt_fst).prodMk continuousAt_snd)
    exact hq.eventually (lt_mem_nhds (hpos w h0))
  filter_upwards [hev] with x hx
  have hle := (hF x).finrank_le_card_pos ε (LinearMap.range L) fun v hv hne => by
    obtain ⟨w, rfl⟩ := hv
    have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h => hne (by rw [h, map_zero])
    have h1 := hx ((‖w‖⁻¹ : ℂ) • w) (by simp [norm_smul, hw.ne'])
    have hsm : L ((‖w‖⁻¹ : ℂ) • w) = (‖w‖⁻¹ : ℂ) • L w := map_smul L _ _
    rw [hsm, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul,
      smul_eq_mul, show star (‖w‖⁻¹ : ℂ) * (‖w‖⁻¹ : ℂ) = ((‖w‖⁻¹ * ‖w‖⁻¹ : ℝ) : ℂ) by simp,
      Complex.re_ofReal_mul, mul_left_comm] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  rwa [LinearMap.finrank_range_of_inj hL, Module.finrank_fintype_fun_eq_card] at hle

/-- The positive and the negative eigenvalues are no more than all of them. -/
theorem card_pos_add_card_neg_le (hA : A.IsHermitian) :
    Fintype.card {i // 0 < 1 * hA.eigenvalues i} +
      Fintype.card {i // 0 < (-1) * hA.eigenvalues i} ≤ Fintype.card n := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun i _ h1 h2 => by linarith)]
  exact Finset.card_le_univ _

/-- Without zero eigenvalue the positive and the negative eigenvalues are all of them. -/
theorem card_pos_add_card_neg (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    Fintype.card {i // 0 < 1 * hA.eigenvalues i} +
      Fintype.card {i // 0 < (-1) * hA.eigenvalues i} = Fintype.card n := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun i _ h1 h2 => by linarith)]
  refine congrArg Finset.card (Finset.eq_univ_of_forall fun i => ?_)
  have hne : hA.eigenvalues i ≠ 0 := fun h0 => hdet (by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, neg_one_mul,
    one_mul, neg_pos]
  exact hne.lt_or_gt.symm

/-- **Local constancy of the inertia.**  Near a parameter where the determinant is not zero the
numbers of positive and of negative eigenvalues of a continuous family are constant. -/
theorem eventually_card_pos_eq {X : Type*} [TopologicalSpace X] {F : X → Matrix n n ℂ}
    (hF : ∀ x, (F x).IsHermitian) {x₀ : X} (hc : ContinuousAt F x₀) (hdet : (F x₀).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀,
      Fintype.card {i // 0 < 1 * (hF x).eigenvalues i} =
          Fintype.card {i // 0 < 1 * (hF x₀).eigenvalues i} ∧
        Fintype.card {i // 0 < (-1) * (hF x).eigenvalues i} =
          Fintype.card {i // 0 < (-1) * (hF x₀).eigenvalues i} := by
  filter_upwards [eventually_card_pos_le hF hc 1, eventually_card_pos_le hF hc (-1)] with x h1 h2
  have := (hF x).card_pos_add_card_neg_le
  have := (hF x₀).card_pos_add_card_neg hdet
  omega

end IsHermitian

end Matrix
