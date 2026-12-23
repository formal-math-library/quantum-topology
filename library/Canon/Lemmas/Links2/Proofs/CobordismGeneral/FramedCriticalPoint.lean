/-
Framed critical points in every dimension, in the proofs and officially.
-/
import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.Lemmas.Links2.Morse.NormalForm
import Canon.Lemmas.Links2.Proofs.CobordismGeneral.Frames
import Canon.Published2.FramedFunction.Point

/-!
# Framed critical points in every dimension

The proofs on cobordisms of general dimension describe a framed critical point by labels, covectors
on the tangent space, where the official definition has tangent vectors, the frame. The conditions
of the proofs on the Hessian, the cubic term and the labels hold exactly if the critical point has
an official frame with which the labels agree.

## Main definitions

* `Published2.Links.CobordismGeneral.IsDataOf`: the derivatives of a function at a critical point.
* `Published2.Links.CobordismGeneral.LabelsAgree`: labels agree with a frame.
* `Published2.Links.CobordismGeneral.LabelsFrame`: labels frame a critical point by some vectors.

## Main results

* `Published2.Links.CobordismGeneral.IsDataOf.isMorse_iff`: non-degenerate critical points.
* `Published2.Links.CobordismGeneral.IsDataOf.isBirth_iff`: births.
* `Published2.Links.CobordismGeneral.IsDataOf.isAllowed_iff`: the points of functions of bounded
  index.
-/

open Filter Matrix
open scoped ContDiff Manifold Topology

namespace Published2.Links.CobordismGeneral

open FramedFunction
open _root_.CobordismGeneral (CriticalData)
open _root_.CobordismGeneral.Generation (Coord)

variable {n k : ℕ}

/-- The labels of `J` **agree with the frame** `v₁, …, vₖ` of a critical point if these vectors are
principal directions of the Hessian and, for `m ≤ k`, the values of the first `m` labels on the
first `m` vectors have a positive determinant. -/
def LabelsAgree (J : CriticalData n) (v : Fin k → Coord n) : Prop :=
  (∀ i u, v i ⬝ᵥ u = 0 → J.hessian (v i) u = 0) ∧ ∀ (m : ℕ) (h : m ≤ k) (h' : m ≤ n),
    0 < (Matrix.of fun i j : Fin m => J.label (i.castLE h') ⬝ᵥ v (j.castLE h)).det

/-- The labels of `J` **frame** the critical point by the vectors `v₁, …, vₖ` if they agree with
these and, at a birth–death singularity, also with one more vector, which lies in the kernel of the
Hessian on the side on which the cubic term is positive. -/
def LabelsFrame (J : CriticalData n) (v : Fin k → Coord n) : Prop :=
  LabelsAgree J v ∧ ∀ w, (∀ u, J.hessian w u = 0) → 0 < J.cubic w →
    LabelsAgree J (Fin.snoc v w : Fin (k + 1) → Coord n)

/-- The Hessian and the cubic term in the data `J` are those of the function `f` at the critical
point `0`. -/
structure IsDataOf (J : CriticalData n) (f : Coord n → ℝ) : Prop where
  smooth : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ f ξ
  critical : fderiv ℝ f 0 = 0
  hessian_eq (u w) : J.hessian u w = Manifold.chartHessianB 𝓘(ℝ, Coord n) f 0 u w
  cubic_eq (u) : J.cubic u = thirdDerivative 𝓘(ℝ, Coord n) f 0 u

namespace IsDataOf

variable {J : CriticalData n} {f : Coord n → ℝ} (h : IsDataOf J f)

include h

/-- The Hessian is symmetric. -/
theorem symm (u w : Coord n) : J.hessian u w = J.hessian w u := by
  rw [h.hessian_eq, h.hessian_eq]
  exact Manifold.chartHessian_comm BoundarylessManifold.isInteriorPoint
    (h.smooth.self_of_nhds.contMDiffAt.of_le (by norm_cast)) u w

/-- The Hessian is homogeneous in the first vector. -/
theorem smul_left (c : ℝ) (u w : Coord n) : J.hessian (c • u) w = c * J.hessian u w := by
  simp [h.hessian_eq]

/-- The cubic term is homogeneous of degree three. -/
theorem cubic_smul (c : ℝ) (u : Coord n) : J.cubic (c • u) = c ^ 3 * J.cubic u := by
  rw [h.cubic_eq, h.cubic_eq, thirdDerivative_smul]

/-- A vector on which the cubic term is positive is not zero. -/
theorem ne_zero_of_cubic_pos {u : Coord n} (hu : 0 < J.cubic u) : u ≠ 0 := by
  rintro rfl
  have h1 := h.cubic_smul 0 0
  rw [smul_zero, zero_pow three_ne_zero, zero_mul] at h1
  exact hu.ne' h1

/-- The index of the function at the critical point. -/
theorem morseIndexB_eq_iff {v : Fin k → Coord n}
    (hv : ∀ i j, J.hessian (v i) (v j) = if i = j then -2 else 0) :
    Manifold.morseIndexB 𝓘(ℝ, Coord n) f 0 = k ↔
      ∀ u, (∀ i, J.hessian (v i) u = 0) → 0 ≤ J.hessian u u := by
  simp only [h.hessian_eq] at hv ⊢
  rw [Manifold.morseIndex_eq_sigNeg f BoundarylessManifold.isInteriorPoint]
  exact sigNeg_eq_iff (fun u w => by simpa only [h.hessian_eq] using h.symm u w) hv

/-- The official frames of non-degenerate critical points. -/
theorem isFramedMorsePoint_iff (v : Fin k → Coord n) :
    IsFramedMorsePoint 𝓘(ℝ, Coord n) f 0 v ↔
      (∀ i j, J.hessian (v i) (v j) = if i = j then -2 else 0) ∧
        ∀ u ≠ 0, (∀ i, J.hessian (v i) u = 0) → 0 < J.hessian u u := by
  have hB (u w) : Manifold.chartHessianB 𝓘(ℝ, Coord n) f 0 u w = J.hessian u w :=
    (h.hessian_eq u w).symm
  have hc : Manifold.IsCriticalPoint 𝓘(ℝ, Coord n) f 0 := Manifold.isCriticalPoint_iff_fderiv.2
    ⟨h.smooth.self_of_nhds.differentiableAt (by simp), h.critical⟩
  have hn : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, Coord n) f 0 ↔
      ∀ u ≠ 0, ∃ w, J.hessian u w ≠ 0 := by
    simp only [← hB]
    exact ⟨fun h => h.2.2, fun h => ⟨BoundarylessManifold.isInteriorPoint, hc, h⟩⟩
  unfold IsFramedMorsePoint
  simp only [hB, hn]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h.morseIndexB_eq_iff h3] at h2
    refine ⟨h3, fun u hu0 hu => (h2 u hu).lt_of_ne fun h0 => ?_⟩
    obtain ⟨w, hw⟩ := h1 u hu0
    refine hw ?_
    simp only [h.hessian_eq] at h0 h2 h3 hu ⊢
    exact form_eq_zero (fun u w => by simpa only [h.hessian_eq] using h.symm u w) h3 h2 hu h0.symm w
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu => ?_, (h.morseIndexB_eq_iff h1).2 fun u hu => ?_, h1⟩
    · by_contra! h3
      exact (h2 u hu fun i => (h.symm _ _).trans (h3 _)).ne' (h3 u)
    · rcases eq_or_ne u 0 with rfl | hu0
      · simp [h.hessian_eq]
      · exact (h2 u hu0 hu).le

/-- The official frames of birth–death singularities. -/
theorem isFramedBirthDeathPoint_iff (v : Fin (k + 1) → Coord n) :
    IsFramedBirthDeathPoint 𝓘(ℝ, Coord n) f 0 v ↔
      (∀ i j : Fin k, J.hessian (v i.castSucc) (v j.castSucc) = if i = j then -2 else 0) ∧
        (∀ w, J.hessian (v (Fin.last k)) w = 0) ∧ 0 < J.cubic (v (Fin.last k)) ∧
          ∀ u, (∀ c : ℝ, u ≠ c • v (Fin.last k)) → (∀ i : Fin k, J.hessian (v i.castSucc) u = 0) →
            0 < J.hessian u u := by
  have hB (u w) : Manifold.chartHessianB 𝓘(ℝ, Coord n) f 0 u w = J.hessian u w :=
    (h.hessian_eq u w).symm
  have hc : Manifold.IsCriticalPoint 𝓘(ℝ, Coord n) f 0 := Manifold.isCriticalPoint_iff_fderiv.2
    ⟨h.smooth.self_of_nhds.differentiableAt (by simp), h.critical⟩
  have hs := BirthDeath.isSingularity_iff (I := 𝓘(ℝ, Coord n)) (m := k)
    (h.smooth.mono fun _ hx => hx.contMDiffAt) BoundarylessManifold.isInteriorPoint
  have hk {u : Coord n} : u ∈ LinearMap.ker (Manifold.chartHessianB 𝓘(ℝ, Coord n) f 0 :
      Coord n →ₗ[ℝ] Coord n →L[ℝ] ℝ) ↔ ∀ w, J.hessian u w = 0 := by
    simp only [← hB]
    exact ⟨fun h w => DFunLike.congr_fun h w, fun h => ContinuousLinearMap.ext h⟩
  unfold IsFramedBirthDeathPoint
  rw [hs, and_iff_right hc]
  simp only [hB, ← h.cubic_eq]
  constructor
  · rintro ⟨⟨h1, e, -, he, -⟩, h2, h3, h4⟩
    rw [h.morseIndexB_eq_iff h2] at h1
    refine ⟨h2, h3, h4, fun u hu hu' => (h1 u hu').lt_of_ne fun h0 => ?_⟩
    have h5 : u ∈ ℝ ∙ e := he ▸ hk.2 fun w => by
      simp only [h.hessian_eq] at h0 h1 h2 hu' ⊢
      exact form_eq_zero (fun u w => by simpa only [h.hessian_eq] using h.symm u w) h2 h1 hu'
        h0.symm w
    have h6 : v (Fin.last k) ∈ ℝ ∙ e := he ▸ hk.2 h3
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h5
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h6
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact h.ne_zero_of_cubic_pos h4 (by rw [← hb, zero_smul])
    exact hu (a / b) (by rw [← hb, smul_smul, div_mul_cancel₀ a hb0])
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨(h.morseIndexB_eq_iff h1).2 fun u hu => ?_, v (Fin.last k),
      h.ne_zero_of_cubic_pos h3, ?_, (h.cubic_eq _).symm.trans_ne h3.ne'⟩, h1, h2, h3⟩
    · by_cases hc : ∃ c : ℝ, u = c • v (Fin.last k)
      · obtain ⟨c, rfl⟩ := hc
        rw [h.smul_left, h2, mul_zero]
      · push Not at hc
        exact (h4 u hc hu).le
    · ext u
      rw [hk, Submodule.mem_span_singleton]
      constructor
      · intro hu
        by_contra! hc
        exact (h4 u (fun c hc' => hc c hc'.symm) fun i => (h.symm _ _).trans (hu _)).ne' (hu u)
      · rintro ⟨c, rfl⟩ w
        rw [h.smul_left, h2, mul_zero]

end IsDataOf

/-- A principal direction of the Hessian is orthogonal to the same vectors for the Hessian and for
the inner product. -/
theorem hessian_mul_dotProduct {J : CriticalData n} (hJ : J.IsRegular) {x : Coord n}
    (hx : J.hessian x x = -2) (he : ∀ u, x ⬝ᵥ u = 0 → J.hessian x u = 0) (u : Coord n) :
    J.hessian x u * (x ⬝ᵥ x) = -2 * (x ⬝ᵥ u) := by
  have h := he ((x ⬝ᵥ x) • u - (x ⬝ᵥ u) • x) (by simp [mul_comm])
  rw [hJ.hessian_eq, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, ← hJ.hessian_eq, ← hJ.hessian_eq, hx] at h
  simp only [smul_eq_mul] at h
  linarith

/-- The negative directions of a splitting have a frame of principal directions. -/
theorem exists_frame_of_isSplitting {J : CriticalData n} (hJ : J.IsRegular)
    {P : Coord n →ₗ[ℝ] Coord n} (hP : J.IsSplitting k P) : ∃ e : Fin k → Coord n,
      (∀ i, P (e i) = e i) ∧ (∀ u, (∀ i, e i ⬝ᵥ u = 0) → P u = 0) ∧
        (∀ i j, J.hessian (e i) (e j) = if i = j then -2 else 0) ∧
          ∀ i u, e i ⬝ᵥ u = 0 → J.hessian (e i) u = 0 := by
  have hN : ∀ u ∈ LinearMap.range P, P u = u := by
    rintro _ ⟨u, rfl⟩
    exact hP.idempotent u
  have hH : ∀ u ∈ LinearMap.range P, J.hessianMatrix *ᵥ u ∈ LinearMap.range P := by
    rintro _ ⟨u, rfl⟩
    refine ⟨J.hessianMatrix *ᵥ P u, (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => ?_)).symm⟩
    have h := (hP.orth u w).2
    rw [hJ.hessian_eq, sub_dotProduct] at h
    rwa [dotProduct_comm, dotProduct_sub, ← hP.symm]
  obtain ⟨e, μ, h1, h2, h3, h4⟩ := exists_eigenbasis hJ.transpose_eq hH hP.finrank_range
  have h5 (i u) : J.hessian (e i) u = μ i * (e i ⬝ᵥ u) := by
    rw [hJ.symm, hJ.hessian_eq, h4, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have h6 (i) : μ i < 0 := by
    have h := hP.neg (e i) (by
      rw [hN _ (h1 i)]
      intro h0
      have := h3 i i
      simp [h0] at this)
    rw [hN _ (h1 i), h5, h3, if_pos rfl, mul_one] at h
    exact h
  have h7 (i) : 0 < 2 / -μ i := div_pos two_pos (neg_pos.2 (h6 i))
  have h8 (i u) (hu : (√(2 / -μ i) • e i) ⬝ᵥ u = 0) : e i ⬝ᵥ u = 0 := by
    rw [smul_dotProduct, smul_eq_mul] at hu
    exact (mul_eq_zero.1 hu).resolve_left (Real.sqrt_pos.2 (h7 i)).ne'
  refine ⟨fun i => √(2 / -μ i) • e i, fun i => ?_, fun u hu => ?_, fun i j => ?_,
    fun i u hu => ?_⟩
  · rw [map_smul, hN _ (h1 i)]
  · refine h2 _ ⟨u, rfl⟩ fun i => ?_
    rw [← hP.symm, hN _ (h1 i)]
    exact h8 i u (hu i)
  · rw [hJ.hessian_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, ← hJ.hessian_eq, h5, h3]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt (h7 i).le]
      have := (h6 i).ne
      field_simp
    · simp
  · rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, h5, h8 i u hu, mul_zero, smul_zero]

/-- When the projected labels are independent, the negative directions of a splitting have a frame
with which the labels agree. -/
theorem exists_labelsAgree {J : CriticalData n} (hJ : J.IsRegular) {P : Coord n →ₗ[ℝ] Coord n}
    (hP : J.IsSplitting k P) (hk : k ≤ n)
    (hl : LinearIndependent ℝ fun i : Fin k => P (J.label (i.castLE hk))) :
    ∃ v : Fin k → Coord n, (∀ i, P (v i) = v i) ∧
      (∀ i j, J.hessian (v i) (v j) = if i = j then -2 else 0) ∧
        (∀ u, (∀ i, J.hessian (v i) u = 0) → P u = 0) ∧ LabelsAgree J v := by
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_frame_of_isSplitting hJ hP
  obtain ⟨σ, t, hσ, ht, h5⟩ := exists_minors_pos
    (of fun i j : Fin k => J.label (i.castLE hk) ⬝ᵥ e j) fun h0 => by
      obtain ⟨c, hc, hc'⟩ := exists_vecMul_eq_zero_iff.2 h0
      refine hc (funext (Fintype.linearIndependent_iff.1 hl c ?_))
      simp only [← map_smul, ← map_sum]
      refine h2 _ fun j => ?_
      rw [dotProduct_comm, sum_dotProduct]
      exact (Finset.sum_congr rfl fun i _ => smul_dotProduct _ _ _).trans (congrFun hc' j)
  have h6 (i) : t i ≠ 0 := left_ne_zero_of_mul_eq_one (ht i)
  have h7 (i u) : J.hessian (t i • e (σ i)) u = t i * J.hessian (e (σ i)) u := by
    rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, smul_eq_mul]
  refine ⟨fun i => t i • e (σ i), fun i => by rw [map_smul, h1], fun i j => ?_, fun u hu => ?_,
    fun i u hu => ?_, fun m h h' => ?_⟩
  · rw [h7, hJ.symm, h7, hJ.symm, h3]
    simp only [hσ.eq_iff]
    split_ifs with h
    · rw [h, ← mul_assoc, ht, one_mul]
    · simp
  · refine h2 u fun i => ?_
    obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hσ i
    have h8 := hessian_mul_dotProduct hJ ((h3 (σ j) (σ j)).trans (if_pos rfl)) (h4 (σ j)) u
    have h9 := hu j
    rw [h7] at h9
    rw [(mul_eq_zero.1 h9).resolve_left (h6 j), zero_mul] at h8
    linarith
  · rw [smul_dotProduct, smul_eq_mul] at hu
    rw [h7, h4 _ u ((mul_eq_zero.1 hu).resolve_left (h6 i)), mul_zero]
  · simpa [dotProduct_smul] using h5 m h

/-- Positive factors do not matter for the labels that agree with a frame. -/
theorem LabelsAgree.smul {J : CriticalData n} {v : Fin k → Coord n} (hv : LabelsAgree J v)
    (hJ : J.IsRegular) {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) : LabelsAgree J fun i => a i • v i := by
  refine ⟨fun i u hu => ?_, fun m h h' => ?_⟩
  · rw [smul_dotProduct, smul_eq_mul] at hu
    rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq,
      hv.1 _ u ((mul_eq_zero.1 hu).resolve_left (ha i).ne'), smul_zero]
  · simp only [dotProduct_smul, smul_eq_mul]
    refine (mul_pos (Finset.prod_pos fun i _ => ha (i.castLE h))
      (hv.2 m h h')).trans_eq (det_mul_row _ _).symm

namespace IsDataOf

variable {J : CriticalData n} {f : Coord n → ℝ} (h : IsDataOf J f)

include h

/-- The data of a function are regular. -/
theorem isRegular : J.IsRegular where
  hessian_eq u w := by
    conv_lhs => rw [h.hessian_eq, pi_eq_sum_univ' u, pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, dotProduct,
      mulVec, CriticalData.hessianMatrix, of_apply, h.hessian_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  transpose_eq := by
    ext i j
    exact h.symm _ _
  cubic_smul := h.cubic_smul

/-- A frame of principal directions gives a splitting. -/
theorem exists_isSplitting {v : Fin k → Coord n}
    (hv : ∀ i j, J.hessian (v i) (v j) = if i = j then -2 else 0)
    (he : ∀ i u, v i ⬝ᵥ u = 0 → J.hessian (v i) u = 0) :
    ∃ P : Coord n →ₗ[ℝ] Coord n, J.IsSplitting k P ∧ (∀ i, P (v i) = v i) ∧
      ∀ u, P u = 0 ↔ ∀ i, J.hessian (v i) u = 0 := by
  have hJ := h.isRegular
  set B := Manifold.chartHessianB 𝓘(ℝ, Coord n) f 0
  have hB (u w) : J.hessian u w = B u w := h.hessian_eq u w
  simp only [hB] at hv he ⊢
  let P : Coord n →ₗ[ℝ] Coord n := ∑ i, (B (v i)).toLinearMap.smulRight (-(1 / 2 : ℝ) • v i)
  have hP (u) : P u = ∑ i, (-(1 / 2) * B (v i) u) • v i := by
    simp [P, smul_smul, mul_comm]
  have h1 (i u) : B (v i) (P u) = B (v i) u := by
    rw [hP, form_sum hv]
    ring
  have h2 (i) : P (v i) = v i := by
    rw [hP, Finset.sum_eq_single i (fun j _ hj => by simp [hv, hj]) (by simp), hv, if_pos rfl]
    norm_num
  have h3 (u w) : B (P u) w = ∑ i, -(1 / 2) * B (v i) u * B (v i) w := by
    rw [hP, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul]
  have h4 (u w) : B (P u) (w - P w) = 0 := by
    rw [h3]
    exact Finset.sum_eq_zero fun i _ => by rw [map_sub, h1, sub_self, mul_zero]
  have h5 (u) : P u = 0 ↔ ∀ i, B (v i) u = 0 :=
    ⟨fun hu i => by rw [← h1, hu, map_zero], fun hu => by simp [hP, hu]⟩
  refine ⟨P, ⟨fun u => ?_, fun u w => ?_, ?_, fun u w => ?_, fun u hu => ?_⟩, h2, fun u => ?_⟩
  · rw [hP (P u), hP u]
    simp only [← hP, h1]
  · rw [hP, hP, sum_dotProduct, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h6 (u) := hessian_mul_dotProduct hJ (x := v i) (by simp [hB, hv])
      (fun u hu => (hB _ _).trans (he i u hu)) u
    simp only [hB] at h6
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u]
    linear_combination -(1 / 4) * B (v i) u * h6 w + 1 / 4 * B (v i) w * h6 u
  · have h6 : LinearMap.range P = Submodule.span ℝ (Set.range v) := by
      refine le_antisymm ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨u, rfl⟩
        rw [hP]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        exact ⟨v i, h2 i⟩
    rw [h6, finrank_span_eq_card (linearIndependent_of_frame hv), Fintype.card_fin]
  · rw [hJ.symm (w - P w), hB, h4]
    exact ⟨rfl, rfl⟩
  · rw [hB, h3]
    simp only [h1]
    obtain ⟨i, hi⟩ : ∃ i, B (v i) u ≠ 0 := by
      by_contra! h6
      exact hu ((h5 u).2 h6)
    refine Finset.sum_neg' (fun i _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · nlinarith [mul_self_nonneg (B (v i) u)]
    · nlinarith [mul_self_pos.2 hi]
  · exact h5 u

omit h in
/-- The labels are independent on a frame with which they agree. -/
theorem linearIndependent_of_labelsAgree {v : Fin k → Coord n} (hv : LabelsAgree J v)
    {P : Coord n →ₗ[ℝ] Coord n} (hP : J.IsSplitting k P) (hPv : ∀ i, P (v i) = v i) (hk : k ≤ n) :
    LinearIndependent ℝ fun i : Fin k => P (J.label (i.castLE hk)) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => congrFun
    (eq_zero_of_vecMul_eq_zero (hv.2 k le_rfl hk).ne' (funext fun j => ?_))
  have h1 := congrArg (· ⬝ᵥ v j) hc
  simp only [sum_dotProduct, smul_dotProduct, hP.symm, hPv, zero_dotProduct] at h1
  exact h1

/-- **Non-degenerate critical points.** The Morse points `CriticalData.IsMorse` of the proofs, which
have labels, are the non-degenerate critical points with an official frame with which the labels
agree. -/
theorem isMorse_iff : J.IsMorse k ↔ ∃ v : Fin k → Coord n,
    IsFramedMorsePoint 𝓘(ℝ, Coord n) f 0 v ∧ LabelsAgree J v := by
  simp only [h.isFramedMorsePoint_iff]
  constructor
  · rintro ⟨hk, P, hP, hpos, hl⟩
    obtain ⟨v, -, h1, h2, h3⟩ := exists_labelsAgree h.isRegular hP hk hl
    exact ⟨v, ⟨h1, fun u hu0 hu => hpos u (h2 u hu) hu0⟩, h3⟩
  · rintro ⟨v, ⟨h1, h2⟩, h3⟩
    obtain ⟨P, hP, h4, h5⟩ := h.exists_isSplitting h1 h3.1
    have hk : k ≤ n := by simpa [hP.finrank_range] using (LinearMap.range P).finrank_le
    exact ⟨hk, P, hP, fun u hu hu0 => h2 u hu0 ((h5 u).1 hu),
      linearIndependent_of_labelsAgree h3 hP h4 hk⟩

/-- **Births.** The births `CriticalData.IsBirth` of the proofs are the birth–death singularities
with an official frame with which the labels agree. -/
theorem isBirth_iff : J.IsBirth k ↔ ∃ v : Fin (k + 1) → Coord n,
    IsFramedBirthDeathPoint 𝓘(ℝ, Coord n) f 0 v ∧ LabelsAgree J v := by
  have hJ := h.isRegular
  constructor
  · rintro ⟨hk, P, e, z, hP, hPe, he, hker, hpos, hl, ⟨c, hc⟩, hz, hz', hcub⟩
    obtain ⟨v, h0, h1, h2, h3⟩ := exists_labelsAgree hJ hP hk.le hl
    have he0 := CriticalData.dotProduct_self_pos he
    have hc0 : 0 < c * J.cubic e := by
      have h4 := congrArg (· ⬝ᵥ e) hc
      simp only [sub_dotProduct, hP.symm, hPe, dotProduct_zero, sub_zero, smul_dotProduct,
        smul_eq_mul] at h4
      rw [h4] at hcub
      refine pos_of_mul_pos_right (a := e ⬝ᵥ e) ?_ he0.le
      linarith
    have hc1 : c ≠ 0 := left_ne_zero_of_mul hc0.ne'
    set w : Fin (k + 1) → Coord n := Fin.snoc v (c • e) with hw
    have hwc (i : Fin k) : w i.castSucc = v i := Fin.snoc_castSucc _ _ _
    have hwl : w (Fin.last k) = c • e := Fin.snoc_last _ _
    refine ⟨w, (h.isFramedBirthDeathPoint_iff w).2 ⟨fun i j => ?_, fun u => ?_, ?_,
      fun u hu hu' => ?_⟩, fun i u hu => ?_, fun m hm hm' => ?_⟩
    · rw [hwc, hwc, h1]
    · rw [hwl, h.smul_left, hker, mul_zero]
    · rw [hwl, h.cubic_smul]
      have h4 : 0 < c ^ 2 * (c * J.cubic e) := mul_pos (by positivity) hc0
      linarith
    · simp only [hwc] at hu'
      set r := (u ⬝ᵥ e) / (e ⬝ᵥ e) with hr
      have h4 : J.hessian (u - r • e) (u - r • e) = J.hessian u u := by
        have h5 (x) : J.hessian x (u - r • e) = J.hessian x u := by
          have h6 := hker x
          rw [h.symm] at h6
          rw [h.hessian_eq] at h6 ⊢
          rw [map_sub, map_smul, h6, smul_zero, sub_zero, h.hessian_eq]
        rw [h5, h.symm, h5]
      rw [← h4]
      refine hpos _ (by rw [map_sub, map_smul, hPe, smul_zero, sub_zero, h2 u hu']) ?_ fun h0 => ?_
      · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hr, div_mul_cancel₀ _ he0.ne', sub_self]
      · refine hu (r / c) ?_
        rw [hwl, smul_smul, div_mul_cancel₀ r hc1]
        exact sub_eq_zero.1 h0
    · induction i using Fin.lastCases with
      | last => rw [hwl, h.smul_left, hker, mul_zero]
      | cast i =>
        rw [hwc] at hu ⊢
        exact h3.1 i u hu
    · rcases hm.lt_or_eq with hmk | rfl
      · have h4 (l : Fin m) : l.castLE hm = (l.castLE (Nat.lt_succ_iff.1 hmk)).castSucc := rfl
        simpa only [h4, hwc] using h3.2 m (Nat.lt_succ_iff.1 hmk) hm'
      · set a : Fin k → ℝ := fun i => -(1 / 2) * J.hessian (v i) z with ha
        have h4 : P z = ∑ i, a i • v i := by
          have h5 := h2 (z - ∑ i, a i • v i) fun i => by
            simp only [h.hessian_eq] at h1 ha ⊢
            rw [map_sub, form_sum h1, ha]
            ring
          rw [map_sub, sub_eq_zero, map_sum] at h5
          rw [h5]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h0]
        set A := of fun i j : Fin (k + 1) => J.label (i.castLE hm') ⬝ᵥ w j with hA
        have h6 (i) : (A *ᵥ Fin.snoc a 1) i = J.label (i.castLE hm') ⬝ᵥ z := by
          have h7 : z = ∑ j, (Fin.snoc a 1 : Fin (k + 1) → ℝ) j • w j := by
            simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hwc, hwl, one_smul]
            rw [← h4, ← hc, add_sub_cancel]
          rw [hA, of_dotProduct_mulVec, ← h7]
        have h8 := det_mul_last (A := A) (c := Fin.snoc a 1) (funext fun i => by
          rw [h6]
          induction i using Fin.lastCases with
          | last => rw [Pi.single_eq_same]; exact hz'
          | cast i => rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne]; exact hz i)
        rw [Fin.snoc_last, mul_one] at h8
        change 0 < A.det
        rw [h8]
        have h9 := h3.2 k le_rfl hk.le
        simp only [← hwc] at h9
        exact h9
  · rintro ⟨v, hv, h5⟩
    obtain ⟨h1, h2, h3, h4⟩ := (h.isFramedBirthDeathPoint_iff v).1 hv
    have hk : k < n := by simpa using hv.linearIndependent.fintype_card_le_finrank
    have h6 : LabelsAgree J fun i : Fin k => v i.castSucc :=
      ⟨fun i => h5.1 _, fun m hm => h5.2 m (hm.trans k.le_succ)⟩
    obtain ⟨P, hP, h7, h8⟩ := h.exists_isSplitting h1 h6.1
    set e := v (Fin.last k)
    set A := of fun i j : Fin (k + 1) => J.label (i.castLE hk) ⬝ᵥ v j with hA
    have hA0 : 0 < A.det := h5.2 (k + 1) le_rfl hk
    set c := A⁻¹ *ᵥ Pi.single (Fin.last k) 1
    have hc : A *ᵥ c = Pi.single (Fin.last k) 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA0.ne'), one_mulVec]
    have hc0 : 0 < c (Fin.last k) := by
      refine pos_of_mul_pos_right (a := A.det) ?_ hA0.le
      rw [det_mul_last hc]
      exact h6.2 k le_rfl hk.le
    have hPe : P e = 0 := (h8 e).2 fun i => (h.symm _ _).trans (h2 _)
    have he : e ≠ 0 := h.ne_zero_of_cubic_pos h3
    have hz (i) : J.label (i.castLE hk) ⬝ᵥ ∑ j, c j • v j =
        (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℝ) i := by
      rw [← hc, hA, of_dotProduct_mulVec]
    have hPz : ∑ j, c j • v j - P (∑ j, c j • v j) = c (Fin.last k) • e := by
      simp only [Fin.sum_univ_castSucc, map_add, map_sum, map_smul, h7]
      rw [hPe, smul_zero, add_zero, add_sub_cancel_left]
    refine ⟨hk, P, e, ∑ j, c j • v j, hP, hPe, he, h2, fun u hu hue hu0 => h4 u ?_ ((h8 u).1 hu),
      linearIndependent_of_labelsAgree h6 hP h7 hk.le, ⟨_, hPz⟩, fun i => ?_, ?_, ?_⟩
    · rintro r rfl
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at hue
      rcases hue with rfl | hue
      · exact hu0 (zero_smul ℝ e)
      · exact he (dotProduct_self_eq_zero.1 hue)
    · exact (hz i.castSucc).trans (Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _)
    · exact (hz (Fin.last k)).trans (Pi.single_eq_same _ _)
    · have h9 := congrArg (· ⬝ᵥ e) hPz
      simp only [sub_dotProduct, hP.symm, hPe, dotProduct_zero, sub_zero, smul_dotProduct] at h9
      rw [h9]
      have := CriticalData.dotProduct_self_pos he
      positivity

/-- The critical points of functions of index at most `k`, in terms of official frames. -/
theorem isAllowed_iff_isFramedPoint : J.IsAllowed k ↔ ∃ j ≤ k, ∃ v : Fin j → Coord n,
    IsFramedPoint 𝓘(ℝ, Coord n) f 0 v ∧ LabelsAgree J v := by
  constructor
  · rintro (⟨i, hi, hJ⟩ | ⟨i, hi, hJ⟩)
    · obtain ⟨v, hv, hv'⟩ := h.isMorse_iff.1 hJ
      exact ⟨i, hi, v, by cases i; exacts [hv, .inl hv], hv'⟩
    · obtain ⟨v, hv, hv'⟩ := h.isBirth_iff.1 hJ
      exact ⟨i + 1, hi, v, .inr hv, hv'⟩
  · rintro ⟨i, hi, v, hv, hv'⟩
    cases i with
    | zero => exact .inl ⟨0, hi, h.isMorse_iff.2 ⟨v, hv, hv'⟩⟩
    | succ i =>
      exact hv.imp (fun hv => ⟨i + 1, hi, h.isMorse_iff.2 ⟨v, hv, hv'⟩⟩)
        fun hv => ⟨i, hi, h.isBirth_iff.2 ⟨v, hv, hv'⟩⟩

/-- **The critical points of framed functions.** The condition of the proofs that allows every index
up to the dimension holds exactly if the critical point has an official frame with which the labels
agree. -/
theorem isFramedPoint_iff : J.IsAllowed n ↔ ∃ (j : ℕ) (v : Fin j → Coord n),
    IsFramedPoint 𝓘(ℝ, Coord n) f 0 v ∧ LabelsAgree J v := by
  constructor
  · intro hJ
    obtain ⟨j, -, hv⟩ := h.isAllowed_iff_isFramedPoint.1 hJ
    exact ⟨j, hv⟩
  · rintro ⟨j, hv⟩
    exact (h.isAllowed_iff_isFramedPoint.2 ⟨j, le_rfl, hv⟩).imp
      (fun ⟨i, _, hi⟩ => ⟨i, hi.fst, hi⟩) fun ⟨i, _, hi⟩ => ⟨i, hi.fst, hi⟩

/-- **The critical points of the steps of index `k`.** The condition `CriticalData.IsAllowed k` of
the proofs holds exactly if the labels frame the critical point by vectors that are an official
frame of a non-degenerate critical point of index at most `k`, or of a birth–death singularity of
smaller index. -/
theorem isAllowed_iff : J.IsAllowed k ↔ ∃ (j : ℕ) (v : Fin j → Coord n), LabelsFrame J v ∧
    (IsFramedMorsePoint 𝓘(ℝ, Coord n) f 0 v ∧ j ≤ k ∨
      ∃ w, IsFramedBirthDeathPoint 𝓘(ℝ, Coord n) f 0 (Fin.snoc v w : Fin (j + 1) → Coord n) ∧
        j < k) := by
  constructor
  · rintro (⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩)
    · obtain ⟨v, hv, hv'⟩ := h.isMorse_iff.1 hJ
      refine ⟨j, v, ⟨hv', fun w hw hw0 => ?_⟩, .inl ⟨hv, hj⟩⟩
      exact absurd (((h.isFramedMorsePoint_iff v).1 hv).2 w (h.ne_zero_of_cubic_pos hw0) fun i =>
        (h.symm _ _).trans (hw _)) (by simp [hw])
    · obtain ⟨v, hv, hv'⟩ := h.isBirth_iff.1 hJ
      obtain ⟨-, -, -, h4⟩ := (h.isFramedBirthDeathPoint_iff v).1 hv
      have hv0 : (Fin.snoc (fun i : Fin j => v i.castSucc) (v (Fin.last j)) :
          Fin (j + 1) → Coord n) = v := Fin.snoc_init_self v
      refine ⟨j, fun i => v i.castSucc, ⟨⟨fun i => hv'.1 _, fun m hm =>
        hv'.2 m (hm.trans j.le_succ)⟩, fun w hw hw0 => ?_⟩, .inr ⟨v (Fin.last j), by rwa [hv0], hj⟩⟩
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, w = r • v (Fin.last j) := by
        by_contra! hc
        exact absurd (h4 w hc fun i => (h.symm _ _).trans (hw _)) (by simp [hw])
      have hr : 0 < r := by
        rw [h.cubic_smul] at hw0
        by_contra! hr
        have h3 := ((h.isFramedBirthDeathPoint_iff v).1 hv).2.2.1
        nlinarith [pow_nonneg (neg_nonneg.2 hr) 3]
      have h5 := hv'.smul h.isRegular (a := Fin.snoc (fun _ => 1) r) fun i => by
        induction i using Fin.lastCases <;> simp [hr]
      refine (congrArg (LabelsAgree J) (funext fun i => ?_)).mp h5
      induction i using Fin.lastCases <;> simp
  · rintro ⟨j, v, ⟨hv, hv'⟩, ⟨h1, hj⟩ | ⟨w, h1, hj⟩⟩
    · exact .inl ⟨j, hj, h.isMorse_iff.2 ⟨v, h1, hv⟩⟩
    · obtain ⟨-, h2, h3, -⟩ := (h.isFramedBirthDeathPoint_iff _).1 h1
      rw [Fin.snoc_last] at h2 h3
      exact .inr ⟨j, hj, h.isBirth_iff.2 ⟨_, h1, hv' w h2 h3⟩⟩

/-- The same for the conditions of the filtration, which allow nothing at first. -/
theorem isInFiltration_iff : CriticalData.IsInFiltration k J ↔ ∃ (j : ℕ) (v : Fin j → Coord n),
    LabelsFrame J v ∧ (IsFramedMorsePoint 𝓘(ℝ, Coord n) f 0 v ∧ (j : ℤ) ≤ k - 1 ∨
      ∃ w, IsFramedBirthDeathPoint 𝓘(ℝ, Coord n) f 0 (Fin.snoc v w : Fin (j + 1) → Coord n) ∧
        (j : ℤ) < k - 1) := by
  cases k with
  | zero =>
    refine iff_of_false J.not_isInFiltration_zero ?_
    rintro ⟨j, v, -, ⟨-, hj⟩ | ⟨w, -, hj⟩⟩ <;> simp only [Nat.cast_zero] at hj <;> omega
  | succ k =>
    rw [J.isInFiltration_succ, h.isAllowed_iff]
    simp

end IsDataOf

end Published2.Links.CobordismGeneral
