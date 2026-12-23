/-
Positive orthonormal frames of four-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant

/-!
# Positive frames of four-space

## Main results

* `SkeinCount.existsUnique_frame`: an orthonormal triple has one positive completion.
* `SkeinCount.greatCircle`: a great circle of the three-sphere with its frame.
-/

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace SkeinCount

variable {g T N M : EuclideanSpace ℝ (Fin 4)}

/-- An orthonormal family of three vectors and a fourth one orthogonal to them. -/
theorem orthonormal_four_iff : Orthonormal ℝ ![g, T, N, M] ↔
    Orthonormal ℝ ![g, T, N] ∧ ‖M‖ = 1 ∧ ⟪g, M⟫ = 0 ∧ ⟪T, M⟫ = 0 ∧ ⟪N, M⟫ = 0 := by
  simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  tauto

/-- The determinant is linear in the last vector. -/
theorem det_smul (c : ℝ) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, c • M] =
    c * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M] := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det.map_update_smul ![g, T, N, M] 3 c M
  have e : ∀ x, Function.update ![g, T, N, M] 3 x = ![g, T, N, x] := fun x => by
    funext i; fin_cases i <;> rfl
  rwa [e, e] at h

/-- The determinant does not change when the last two vectors change their signs. -/
theorem det_neg_neg : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, -N, -M] =
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M] := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det.toMultilinearMap.map_smul_univ
    ![1, 1, -1, -1] ![g, T, N, M]
  have e : (fun i => ![(1 : ℝ), 1, -1, -1] i • ![g, T, N, M] i) = ![g, T, -N, -M] :=
    funext fun i => by fin_cases i <;> simp
  simpa [e, Fin.prod_univ_four] using h

/-- The coordinates of a vector in an orthonormal frame. -/
theorem eq_combination (h : Orthonormal ℝ ![g, T, N, M]) (p : EuclideanSpace ℝ (Fin 4)) :
    p = ⟪g, p⟫ • g + ⟪T, p⟫ • T + ⟪N, p⟫ • N + ⟪M, p⟫ • M := by
  have hs := h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have h1 := (OrthonormalBasis.mk h hs.ge).sum_repr' p
  rw [Fin.sum_univ_four, OrthonormalBasis.coe_mk] at h1
  exact h1.symm

/-- The scalar products of a combination of the last three vectors. -/
theorem inner_combination (h : Orthonormal ℝ ![g, T, N, M]) (a b c : ℝ) :
    ⟪g, a • T + b • N + c • M⟫ = 0 ∧ ⟪T, a • T + b • N + c • M⟫ = a := by
  have h1 : ⟪g, T⟫ = 0 := h.2 (i := 0) (j := 1) (by decide)
  have h2 : ⟪g, N⟫ = 0 := h.2 (i := 0) (j := 2) (by decide)
  have h3 : ⟪g, M⟫ = 0 := h.2 (i := 0) (j := 3) (by decide)
  have h4 : ⟪T, N⟫ = 0 := h.2 (i := 1) (j := 2) (by decide)
  have h5 : ⟪T, M⟫ = 0 := h.2 (i := 1) (j := 3) (by decide)
  have h6 : ‖T‖ = 1 := h.1 1
  simp [inner_add_right, real_inner_smul_right, h1, h2, h3, h4, h5, h6]

/-- An orthonormal triple of four-space has exactly one completion to a positive frame. -/
theorem existsUnique_frame (h : Orthonormal ℝ ![g, T, N]) : ∃! M, Orthonormal ℝ ![g, T, N, M] ∧
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M] := by
  have huniq : ∀ {M M'}, Orthonormal ℝ ![g, T, N, M] → Orthonormal ℝ ![g, T, N, M'] →
      M' = ⟪M, M'⟫ • M ∧ ⟪M, M'⟫ ^ 2 = 1 := fun {M M'} hM hM' => by
    have h1 := eq_combination hM M'
    obtain ⟨-, h2, h3, h4, h5⟩ := orthonormal_four_iff.1 hM'
    rw [h3, h4, h5, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at h1
    refine ⟨h1, ?_⟩
    have h6 := congrArg norm h1
    rw [norm_smul, (orthonormal_four_iff.1 hM).2.1, mul_one, h2] at h6
    rw [← sq_abs, ← Real.norm_eq_abs, ← h6, one_pow]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 4)) (by simp) (v := ![g, T, N, 0]) (s := {i | i ≠ 3}) (by
      have hi : ∀ i : {i : Fin 4 | i ≠ 3}, i.1.1 < 3 := fun i =>
        lt_of_le_of_ne (Nat.le_of_lt_succ i.1.2) fun h => i.2 (Fin.ext h)
      have e : Set.domRestrict {i | i ≠ 3} ![g, T, N, 0] =
          ![g, T, N] ∘ fun i : {i : Fin 4 | i ≠ 3} => ⟨i.1.1, hi i⟩ := funext fun ⟨i, hi⟩ => by
        fin_cases i <;> first | rfl | exact absurd rfl hi
      rw [e]
      exact h.comp _ fun i j hij => Subtype.ext (Fin.ext (Fin.mk.inj hij)))
  have hb' : ⇑b = ![g, T, N, b 3] := by
    funext i
    fin_cases i
    · exact hb 0 (by simp)
    · exact hb 1 (by simp)
    · exact hb 2 (by simp)
    · rfl
  have hbo : Orthonormal ℝ ![g, T, N, b 3] := hb' ▸ b.orthonormal
  have hd : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, b 3] ≠ 0 := by
    have := ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnit_det b.toBasis).ne_zero
    rwa [b.coe_toBasis, hb'] at this
  obtain ⟨M, hM, hdM⟩ : ∃ M, Orthonormal ℝ ![g, T, N, M] ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M] := by
    rcases hd.lt_or_gt with hn | hp
    · refine ⟨(-1 : ℝ) • b 3, ?_, by rw [det_smul]; linarith⟩
      rw [orthonormal_four_iff] at hbo ⊢
      simpa using hbo
    · exact ⟨b 3, hbo, hp⟩
  refine ⟨M, ⟨hM, hdM⟩, fun M' hM' => ?_⟩
  obtain ⟨h1, h2⟩ := huniq hM hM'.1
  have h3 := hM'.2
  rw [h1, det_smul] at h3
  have h4 : ⟪M, M'⟫ = 1 := by nlinarith [pos_of_mul_pos_left h3 hdM.le]
  rw [h1, h4, one_smul]

/-- The frame of a framed knot at a point exists. -/
theorem exists_frame {d w : EuclideanSpace ℝ (Fin 4)} (hg : ‖g‖ = 1) (hd : ⟪g, d⟫ = 0)
    (hw : ⟪g, w⟫ = 0) (h : LinearIndependent ℝ ![d, w]) :
    ∃ T N M, Orthonormal ℝ ![g, T, N, M] ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M] ∧
      (∃ r : ℝ, 0 < r ∧ d = r • T) ∧ ∃ r b : ℝ, 0 < r ∧ w = r • N + b • T := by
  have hd0 : d ≠ 0 := h.ne_zero 0
  have hd1 := norm_pos_iff.2 hd0
  let T := ‖d‖⁻¹ • d
  have hT : ‖T‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hd0
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  let n := w - ⟪T, w⟫ • T
  have hn0 : n ≠ 0 := fun h0 => by
    have h1 := LinearIndependent.pair_iff.1 h (-(⟪T, w⟫ * ‖d‖⁻¹)) 1 (by
      rw [← h0]
      simp only [n, T]
      module)
    exact one_ne_zero h1.2
  have hn1 := norm_pos_iff.2 hn0
  have hN : ‖‖n‖⁻¹ • n‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hn0
  have hgT : ⟪g, T⟫ = 0 := by simp [T, real_inner_smul_right, hd]
  have ho : Orthonormal ℝ ![g, T, ‖n‖⁻¹ • n] := by
    simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
    refine ⟨hg, ⟨hgT, ?_⟩, hT, ?_, hN, ?_⟩
    · simp [n, real_inner_smul_right, inner_sub_right, hw, hgT]
    · simp [n, real_inner_smul_right, inner_sub_right, hT]
    · simp [Orthonormal]
  obtain ⟨M, ⟨hM, hdet⟩, -⟩ := existsUnique_frame ho
  exact ⟨T, _, M, hM, hdet, ⟨‖d‖, hd1, (smul_inv_smul₀ hd1.ne' d).symm⟩, ‖n‖, ⟪T, w⟫, hn1, by
    rw [smul_inv_smul₀ hn1.ne', sub_add_cancel]⟩

/-- The frame of a framed knot at a point: it is determined by the point, the velocity `d` and the
framing vector `w`. -/
theorem frame_unique {d w T₁ N₁ M₁ : EuclideanSpace ℝ (Fin 4)} (h : Orthonormal ℝ ![g, T, N, M])
    (hd : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M])
    (hT : ∃ r : ℝ, 0 < r ∧ d = r • T) (hw : ∃ r b : ℝ, 0 < r ∧ w = r • N + b • T)
    (h₁ : Orthonormal ℝ ![g, T₁, N₁, M₁])
    (hd₁ : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T₁, N₁, M₁])
    (hT₁ : ∃ r : ℝ, 0 < r ∧ d = r • T₁) (hw₁ : ∃ r b : ℝ, 0 < r ∧ w = r • N₁ + b • T₁) :
    T = T₁ ∧ N = N₁ ∧ M = M₁ := by
  have key : ∀ {r r₁ : ℝ} {x x₁ : EuclideanSpace ℝ (Fin 4)}, 0 < r → 0 < r₁ → ‖x‖ = 1 →
      ‖x₁‖ = 1 → r • x = r₁ • x₁ → x = x₁ := fun {r r₁ x x₁} hr hr₁ hx hx₁ he => by
    have hn := congrArg norm he
    rw [norm_smul, norm_smul, hx, hx₁, mul_one, mul_one, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr₁.le] at hn
    rw [hn] at he
    exact smul_right_injective _ hr₁.ne' he
  obtain ⟨r, hr, rfl⟩ := hT
  obtain ⟨r₁, hr₁, he⟩ := hT₁
  obtain rfl : T = T₁ := key hr hr₁ (h.1 1) (h₁.1 1) he
  obtain ⟨q, b, hq, rfl⟩ := hw
  obtain ⟨q₁, b₁, hq₁, he'⟩ := hw₁
  have hN : ⟪T, N⟫ = 0 := h.2 (i := 1) (j := 2) (by decide)
  have hN₁ : ⟪T, N₁⟫ = 0 := h₁.2 (i := 1) (j := 2) (by decide)
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖T‖ = 1 from h.1 1, one_pow]
  have hb := congrArg (fun x => ⟪T, x⟫) he'
  simp only [inner_add_right, real_inner_smul_right, hN, hN₁, hTT, mul_zero, mul_one,
    zero_add] at hb
  rw [hb, add_left_inj] at he'
  obtain rfl : N = N₁ := key hq hq₁ (h.1 2) (h₁.1 2) he'
  exact ⟨rfl, rfl, (existsUnique_frame (orthonormal_four_iff.1 h).1).unique ⟨h, hd⟩ ⟨h₁, hd₁⟩⟩

/-- The great circle of the first two coordinates. -/
def greatCircle (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos t, sin t, 0, 0]

/-- The derivative of the great circle. -/
theorem hasDerivAt_greatCircle (t : ℝ) : HasDerivAt greatCircle !₂[-sin t, cos t, 0, 0] t := by
  have h : HasDerivAt (fun t => ![cos t, sin t, 0, 0]) ![-sin t, cos t, 0, 0] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasDerivAt_cos t
      · exact hasDerivAt_sin t
      · exact hasDerivAt_const t 0
      · exact hasDerivAt_const t 0
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 =>
    ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The frame of the great circle. -/
theorem orthonormal_greatCircle (t : ℝ) : Orthonormal ℝ ![greatCircle t, !₂[-sin t, cos t, 0, 0],
    EuclideanSpace.single 2 1, EuclideanSpace.single 3 1] := by
  simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  simp [EuclideanSpace.norm_eq, greatCircle, Fin.sum_univ_four, PiLp.inner_apply, mul_comm]

/-- Different points of the great circle have different angles. -/
theorem greatCircle_injective {t t' : ℝ} (h : greatCircle t = greatCircle t') :
    ∃ n : ℤ, t - t' = n * (2 * π) := by
  have h0 : cos t = cos t' := congrArg (fun x => x 0) h
  have h1 : sin t = sin t' := congrArg (fun x => x 1) h
  obtain ⟨n, hn⟩ := (cos_eq_one_iff (t - t')).1 (by
    rw [cos_sub, h0, h1]
    linarith [cos_sq_add_sin_sq t'])
  exact ⟨n, hn.symm⟩

/-- The frame of the great circle is positively oriented. -/
theorem det_greatCircle (t : ℝ) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    ![greatCircle t, !₂[-sin t, cos t, 0, 0], EuclideanSpace.single 2 1,
      EuclideanSpace.single 3 1] = 1 := by
  rw [Module.Basis.det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, greatCircle, Module.Basis.toMatrix_apply,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl]
  linarith [cos_sq_add_sin_sq t]

/-- The covectors over the great circle determine the frame. -/
theorem eq_of_greatCircle {s s' t : ℝ} (hs : 0 < s) (hs' : 0 < s') (hT : ‖T‖ = 1)
    (h : ∀ v : ℂ, ((greatCircle t, !₂[-(s * sin t), s * cos t, v.re, v.im]) :
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) =
        (greatCircle t, s' • T + v.re • N + v.im • M)) :
    T = !₂[-sin t, cos t, 0, 0] ∧ N = EuclideanSpace.single 2 1 ∧
      M = EuclideanSpace.single 3 1 := by
  have h0 : s' • T = s • !₂[-sin t, cos t, 0, 0] := by
    have := congrArg Prod.snd (h 0)
    simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero] at this
    rw [← this]
    ext i
    fin_cases i <;> simp
  have hT' : ‖(!₂[-sin t, cos t, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    (orthonormal_greatCircle t).1 1
  have hn := congrArg norm h0
  rw [norm_smul, norm_smul, hT, hT', norm_of_nonneg hs.le, norm_of_nonneg hs'.le, mul_one,
    mul_one] at hn
  refine ⟨smul_right_injective _ hs.ne' (hn ▸ h0), ?_, ?_⟩
  · have h1 := congrArg Prod.snd (h 1)
    simp only [Complex.one_re, Complex.one_im, zero_smul, add_zero, one_smul, h0] at h1
    rw [← sub_eq_iff_eq_add'] at h1
    rw [← h1]
    ext i
    fin_cases i <;> simp
  · have h1 := congrArg Prod.snd (h Complex.I)
    simp only [Complex.I_re, Complex.I_im, zero_smul, add_zero, one_smul, h0] at h1
    rw [← sub_eq_iff_eq_add'] at h1
    rw [← h1]
    ext i
    fin_cases i <;> simp

end SkeinCount
