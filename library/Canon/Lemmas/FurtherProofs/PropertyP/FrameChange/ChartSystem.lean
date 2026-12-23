/-
The equation of anti-self-duality for a path of frames in a chart.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.AntiSelfDual
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.FlatInstanton
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.CoordinateDuality
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.LocalSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Path
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix

/-!
# Anti-self-duality along a path of frames

In a chart the solutions of the equations of anti-self-duality for the frames of a path satisfy
equations whose coefficients are uniformly smooth in the time.

## Main results

* `FurtherProofs.PropertyP.IsFramePath.contDiffOn_frameCoeff`: the frames in the chart.
* `FurtherProofs.PropertyP.IsFramePath.exists_isSystem`: the equations.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Metric Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] in
/-- The coordinate fields in two frames. -/
theorem frameCoeff_eq_transpose_mul {f : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) (p : E₄ → M) (y : E₄) :
    frameCoeff hf p y = (frameMatrix hf e (p y))ᵀ * frameCoeff he p y := by
  ext i j
  set v : TangentSpace I (p y) := mfderiv 𝓘(ℝ, E₄) I p y (EuclideanSpace.single j 1)
  have h1 : hf.coeff i (p y) v = ∑ k, he.coeff k (p y) v * hf.coeff i (p y) (e k (p y)) := by
    conv_lhs => rw [eq_sum_coeff he v]
    simp only [map_sum, map_smul, smul_eq_mul]
  refine h1.trans ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {f : Λ → Fin 4 → (x : M) → TangentSpace I x} {K : Set M}

/-- **The frames of a path in a chart depend smoothly on the time and the point.** -/
theorem IsFramePath.contDiffOn_frameCoeff [BoundarylessManifold I M] (h : IsFramePath he f K)
    {p : E₄ → M} {W : Set E₄} (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, E₄) I ∞ p W) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Λ × E₄ => frameCoeff (h.isLocalFrameOn z.1) p z.2 i j)
      (univ ×ˢ W) := by
  have h1 : ∀ k, ContDiffOn ℝ ∞ (fun y => frameCoeff he p y k j) W := fun k => by
    have h2 := (contDiffOn_formPullback (he := he) hW hp
      (A := fun l _ => if l = k then (1 : ℍ[ℝ]) else 0) fun l => contMDiff_const).clm_apply
        (contDiffOn_const (c := EuclideanSpace.single j 1))
    refine (realPart.contDiff.comp_contDiffOn h2).congr fun y hy => ?_
    rw [Function.comp_apply, formPullback_apply, realPart_apply]
    simp [frameCoeff]
  have hφ : ContMDiffOn 𝓘(ℝ, Λ × E₄) (𝓘(ℝ, Λ).prod I) ∞ (fun z : Λ × E₄ => (z.1, p z.2))
      (univ ×ˢ W) := by
    have h3 : ContMDiffOn 𝓘(ℝ, Λ × E₄) 𝓘(ℝ, Λ) ∞ (fun z : Λ × E₄ => z.1) (univ ×ˢ W) :=
      contDiff_fst.contMDiff.contMDiffOn
    have h4 : ContMDiffOn 𝓘(ℝ, Λ × E₄) 𝓘(ℝ, E₄) ∞ (fun z : Λ × E₄ => z.2) (univ ×ˢ W) :=
      contDiff_snd.contMDiff.contMDiffOn
    exact h3.prodMk (hp.comp h4 fun z hz => hz.2)
  have h2 : ∀ k l, ContDiffOn ℝ ∞ (fun z : Λ × E₄ => frameMatrix he (f z.1) (p z.2) k l)
      (univ ×ˢ W) := fun k l => ((h.contMDiff k l).comp_contMDiffOn hφ).contDiffOn
  have h3 : ∀ z : Λ × E₄, frameMatrix (h.isLocalFrameOn z.1) e (p z.2) =
      (frameMatrix he (f z.1) (p z.2))⁻¹ := fun z =>
    (Matrix.inv_eq_right_inv (frameMatrix_mul_symm he (h.isLocalFrameOn z.1) (p z.2))).symm
  simp only [frameCoeff_eq_transpose_mul he (h.isLocalFrameOn _), h3, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact ContDiffOn.sum fun k _ => (contDiffOn_matrix_inv_apply h2 (fun z _ =>
    (isUnit_det_frameMatrix he (h.isLocalFrameOn z.1) (p z.2)).ne_zero) k i).mul
      ((h1 k).comp contDiffOn_snd fun z hz => hz.2)

/-- The curvature of the pull-back of a connection to a chart. -/
theorem curv_formPullback [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
    {p : E₄ → M} {W : Set E₄} (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, E₄) I ∞ p W)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {y : E₄} (hy : y ∈ W)
    (i j : Fin 4) :
    curv quaternionBracket (fun i y => formPullback he p A y (EuclideanSpace.single i 1)) i j y =
        Local.formCurvature (formPullback he p A) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) ∧
      curv quaternionBracket (fun i y => formPullback he p A y (EuclideanSpace.single i 1)) i j y =
        rotated (frameCoeff he p y)ᵀ (fun a b => curvature he A a b (p y)) i j := by
  have hd : DifferentiableAt ℝ (formPullback he p A) y :=
    ((contDiffOn_formPullback hW hp hA).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
  have h1 : ∀ k l : Fin 4, pd k (fun y => formPullback he p A y (EuclideanSpace.single l 1)) y =
      fderiv ℝ (formPullback he p A) y (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) :=
    fun k l => by
      have h2 : HasFDerivAt (fun y => formPullback he p A y (EuclideanSpace.single l 1)) _ y :=
        hd.hasFDerivAt.clm_apply (hasFDerivAt_const _ y)
      exact (DFunLike.congr_fun h2.fderiv _).trans (by simp)
  have h2 : curv quaternionBracket (fun i y => formPullback he p A y (EuclideanSpace.single i 1))
      i j y = Local.formCurvature (formPullback he p A) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    rw [curv, h1, h1, quaternionBracket_apply, Local.formCurvature, Ring.lie_def]
  exact ⟨h2, h2.trans (curvature_formPullback hW hp hA hy _ _)⟩

/-- The inverse of the matrix of scalar products is bounded from below. -/
theorem sum_sq_le_of_abs_le {C : Matrix (Fin 4) (Fin 4) ℝ} (hC : C.det ≠ 0)
    (h2 : ∀ i j, |C i j| ≤ 2) (ξ : Fin 4 → ℝ) :
    1 / 64 * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ l, (Cᵀ * C)⁻¹ i l * ξ i * ξ l := by
  have hu : IsUnit C.det := hC.isUnit
  set η : Fin 4 → ℝ := fun k => ∑ i, C⁻¹ i k * ξ i
  have h3 : ∑ i, ∑ l, (Cᵀ * C)⁻¹ i l * ξ i * ξ l = ∑ k, η k ^ 2 := by
    have h4 : (Cᵀ * C)⁻¹ = C⁻¹ * C⁻¹ᵀ := by rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    simp only [h4, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have h4 : ∀ i, ξ i = ∑ k, C k i * η k := fun i => by
    have h5 : ∀ l, ∑ k, C⁻¹ l k * C k i = (1 : Matrix (Fin 4) (Fin 4) ℝ) l i := fun l => by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hu]
    simp only [η, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h6 : ∀ l, ∑ k, C k i * (C⁻¹ l k * ξ l) = (1 : Matrix (Fin 4) (Fin 4) ℝ) l i * ξ l :=
      fun l => by
        rw [← h5, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h6]
    simp [Matrix.one_apply]
  have h5 : ∀ i, ξ i ^ 2 ≤ 16 * ∑ k, η k ^ 2 := fun i => by
    rw [h4]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => C k i) η).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => sq_nonneg _))
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (by norm_num : ∑ _k : Fin 4, (4 : ℝ) = 16)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h2 k i) 2).trans_eq (by norm_num)
  rw [h3]
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  push_cast at h6
  linarith

/-- **The equations of anti-self-duality along a path of frames** have in a chart coefficients which
are uniformly smooth in the time. -/
theorem IsFramePath.exists_isSystem [BoundarylessManifold I M] (h : IsFramePath he f K)
    {p : E₄ → M} {R : ℝ} (hp : ContMDiffOn 𝓘(ℝ, E₄) I ∞ p (ball 0 R)) {T : Set Λ} (hT : IsCompact T)
    (hdet : ∀ t, ∀ y ∈ ball 0 R, (frameCoeff (h.isLocalFrameOn t) p y).det ≠ 0)
    (h2 : ∀ t ∈ T, ∀ y ∈ ball 0 R, ∀ i j, |frameCoeff (h.isLocalFrameOn t) p y i j| ≤ 2)
    (hR : 0 < R) :
    ∃ (G : T → Fin 4 → Fin 4 → E₄ → ℝ) (b : T → Fin 4 → Fin 4 → Fin 4 → E₄ → ℝ),
      IsSystem quaternionBracket (ball 0 (R / 2)) G b (fun _ _ _ => 0) (1 / 64) ∧
        ∀ (t : T) (s : Set E₄), IsOpen s → s ⊆ ball 0 (R / 2) → ∀ A : Fin 4 → M → ℍ[ℝ],
          (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
          (∀ i, ∀ y ∈ s, selfDualCurvature (h.isLocalFrameOn t) A i (p y) = 0) →
          ∀ (a : Fin 4 → E₄ → ℍ[ℝ]), (a = fun i y =>
            formPullback (h.isLocalFrameOn t) p A y (EuclideanSpace.single i 1)) →
          ∀ k, ∀ y ∈ s, ∑ i, ∑ l, G t i l y •
              covD quaternionBracket a l (curv quaternionBracket a i k) y =
            ∑ m, ∑ n, b t k m n y • curv quaternionBracket a m n y := by
  set C : Λ × E₄ → Matrix (Fin 4) (Fin 4) ℝ := fun z => frameCoeff (h.isLocalFrameOn z.1) p z.2
  set Ω : Set (Λ × E₄) := univ ×ˢ ball 0 R
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_ball
  have hC : ∀ i j, ContDiffOn ℝ ∞ (fun z => C z i j) Ω := h.contDiffOn_frameCoeff isOpen_ball hp
  have hCd : ∀ z ∈ Ω, (C z).det ≠ 0 := fun z hz => hdet z.1 z.2 hz.2
  have hH : ∀ i j, ContDiffOn ℝ ∞ (fun z => ((C z)ᵀ * C z) i j) Ω := fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ => (hC k i).mul (hC k j)
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => ((C z)ᵀ * C z)⁻¹ i j) Ω :=
    contDiffOn_matrix_inv_apply hH fun z hz => by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (hCd z hz) (hCd z hz)
  have hρ : ContDiffOn ℝ ∞ (fun z => (C z).det) Ω := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hC _ _)
  have hb : ∀ k m n, ContDiffOn ℝ ∞ (fun z : Λ × E₄ =>
      divCoeff (fun i j y => ((C (z.1, y))ᵀ * C (z.1, y))⁻¹ i j)
        (fun i j y => ((C (z.1, y))ᵀ * C (z.1, y)) i j) (fun y => (C (z.1, y)).det) k m n z.2) Ω :=
    fun k m n => ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      ((hρ.inv hCd).mul (hH k j)).mul (contDiffOn_pd_family hΩ (hρ.mul ((hG j m).mul (hG l n))) l)
  have hunif : ∀ {F : Λ × E₄ → ℝ}, ContDiffOn ℝ ∞ F Ω →
      UnifSmooth (ball 0 (R / 2)) fun (t : T) y => F (t, y) := fun hF =>
    unifSmooth_of_isCompact_prod hΩ hF hT (isCompact_closedBall 0 (R / 2)) ball_subset_closedBall
      (prod_mono (subset_univ _) (closedBall_subset_ball (half_lt_self hR)))
  have hsub : ball (0 : E₄) (R / 2) ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have hsymm : ∀ z i j, ((C z)ᵀ * C z)⁻¹ i j = ((C z)ᵀ * C z)⁻¹ j i := fun z i j => by
    have h3 : (((C z)ᵀ * C z)⁻¹)ᵀ = ((C z)ᵀ * C z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun h3 j) i
  have h0 : ∀ i k, curv quaternionBracket (fun (_ : Fin 4) (_ : E₄) => (0 : ℍ[ℝ])) i k =
      fun _ => 0 := fun i k => funext fun y => by simp [curv]
  refine ⟨fun t i j y => ((C (t, y))ᵀ * C (t, y))⁻¹ i j, fun t =>
    divCoeff (fun i j y => ((C (t, y))ᵀ * C (t, y))⁻¹ i j)
      (fun i j y => ((C (t, y))ᵀ * C (t, y)) i j) fun y => (C (t, y)).det,
    ⟨isOpen_ball, fun _ _ => contDiffOn_const, fun i l => hunif (hG i l),
      fun k m n => hunif (hb k m n), fun t i j y _ => hsymm (t, y) i j, by norm_num,
      fun t y hy ξ => sum_sq_le_of_abs_le (hdet t y (hsub hy)) (h2 t t.2 y (hsub hy)) ξ,
      fun t k y _ => by simp [h0]⟩, ?_⟩
  rintro t s hs hsR A hA hASD a rfl k y hy
  have hsR' := hsR.trans hsub
  have hslice : ∀ {F : Λ × E₄ → ℝ}, ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ (fun y => F (t, y)) s :=
    fun hF => hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
      ⟨mem_univ _, hsR' hy⟩
  refine divEq_of_algebraic (E := fun p q i j => -(alternator p q i j / 2)) hs
    (fun i => ((contDiffOn_formPullback isOpen_ball hp hA).mono hsR').clm_apply contDiffOn_const)
    (fun i j => hslice (hG i j)) (hslice hρ) (fun i j y _ => hsymm (t, y) i j)
    (fun y hy => hdet t y (hsR' hy)) (fun y hy i j => ?_) (fun p q i j => by rw [alternator_cycle])
    (fun y hy m n => ?_) k hy
  · have h3 : IsUnit ((C (t, y))ᵀ * C (t, y)).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact (mul_ne_zero (hdet t y (hsR' hy)) (hdet t y (hsR' hy))).isUnit
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ h3, Matrix.one_apply]
  · set Φ : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b => curvature (h.isLocalFrameOn t) A a b (p y)
    have h3 : dualForm Φ = -Φ := dualForm_eq_neg_of_selfDual
      (fun i j => curvature_swap _ _ j i _) fun i => hASD i y hy
    have h4 : rotated (C (t, y))ᵀ Φ = fun i j => curv quaternionBracket (fun i y =>
        formPullback (h.isLocalFrameOn t) p A y (EuclideanSpace.single i 1)) i j y :=
      funext fun i => funext fun j => (curv_formPullback _ isOpen_ball hp hA (hsR' hy) i j).2.symm
    have h5 := congrFun (congrFun (det_smul_rotated_eq_neg_dualForm (hdet t y (hsR' hy)) h3) m) n
    simp only [C] at h4
    rw [h4] at h5
    simpa only [Pi.smul_apply, rotated, Finset.smul_sum, smul_smul, dualForm, Pi.neg_apply,
      neg_smul, Finset.sum_neg_distrib] using h5

end FurtherProofs.PropertyP

end
