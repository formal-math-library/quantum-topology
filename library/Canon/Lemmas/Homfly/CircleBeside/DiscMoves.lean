/-
Small discs in an open subset of three-space are moved into each other inside the subset.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Discs in an open subset of space

Two oriented coordinate balls of a connected open subset of three-space, restricted to the unit
ball, are carried into each other by a family of diffeomorphisms supported in the subset.

## Main definitions and results

* `Homfly.Carries W φ φ'`: a family supported in `W` carries the map `φ`, near the closed unit
  ball, to `φ'`.
* `Homfly.IsChartIn.carries`: oriented coordinate balls of a connected open set.
-/

noncomputable section

namespace Homfly

open Set Function Manifold Metric Skein
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A family of diffeomorphisms supported in `W` ends in one that carries the map `φ`, near the
closed unit ball, to the map `φ'`. -/
def Carries (W : Set R3) (φ φ' : R3 → R3) : Prop :=
  ∃ Θ : ℝ → R3 → R3, IsSupportedFamily W Θ ∧
    ∀ᶠ x in 𝓝ˢ (closedBall (0 : R3) 1), Θ 1 (φ x) = φ' x

variable {W W' : Set R3} {φ φ' φ'' : R3 → R3}

namespace Carries

/-- Carrying can be undone. -/
theorem symm (h : Carries W φ φ') : Carries W φ' φ := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨Θ', hΘ', ?_⟩
  filter_upwards [h] with x hx
  rw [← hx, (hinv 1 _).1]

/-- One family after the other. -/
theorem trans (h : Carries W φ φ') (h' : Carries W φ' φ'') : Carries W φ φ'' := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨Θ', hΘ', h'⟩ := h'
  refine ⟨fun t x => Θ' t (Θ t x), hΘ'.comp hΘ, ?_⟩
  filter_upwards [h, h'] with x hx hx'
  rw [hx, hx']

/-- A family supported in a smaller set. -/
theorem mono (h : Carries W φ φ') (hW : W ⊆ W') : Carries W' φ φ' :=
  let ⟨Θ, hΘ, h⟩ := h
  ⟨Θ, hΘ.mono hW, h⟩

end Carries

/-- A smooth injective map of space into itself that preserves the orientation. -/
structure IsCell (e : R3 → R3) : Prop where
  contDiff : ContDiff ℝ ∞ e
  injective : Injective e
  det_pos : ∀ x, 0 < (fderiv ℝ e x).det

/-- An endomorphism with positive determinant is bijective. -/
theorem bijective_of_det_pos {A : R3 →L[ℝ] R3} (hA : 0 < A.det) : Bijective A :=
  ((A : R3 →ₗ[ℝ] R3).equivOfDetNeZero hA.ne').bijective

/-- A cell is open. -/
theorem IsCell.isOpen_range {e : R3 → R3} (he : IsCell e) : IsOpen (range e) := by
  have h := (contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ he.contDiff.contDiffOn
    he.injective.injOn fun x _ => bijective_of_det_pos (he.det_pos x)).1
  rwa [image_univ] at h

/-- **Discs in a cell**: an embedded unit ball in a cell is carried to the unit ball of the cell. -/
theorem IsCell.carries {e : R3 → R3} (he : IsCell e) {N : Set R3} (hN : IsOpen N)
    (hB : closedBall 0 1 ⊆ N) (hφ : ContDiffOn ℝ ∞ φ N) (hi : InjOn φ N)
    (hd : ∀ x ∈ N, 0 < (fderiv ℝ φ x).det) (hr : MapsTo φ (closedBall 0 1) (range e)) :
    Carries (range e) e φ := by
  have ho := he.isOpen_range
  have hinv := (contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ he.contDiff.contDiffOn
    he.injective.injOn fun x _ => bijective_of_det_pos (he.det_pos x)).2
  rw [image_univ] at hinv
  set ι := invFunOn e univ
  have hι : ∀ y ∈ range e, e (ι y) = y := fun y hy =>
    invFunOn_eq (by simpa using hy)
  have hN' : IsOpen (N ∩ φ ⁻¹' range e) := hφ.continuousOn.isOpen_inter_preimage hN ho
  have hψ : ContDiffOn ℝ ∞ (ι ∘ φ) (N ∩ φ ⁻¹' range e) :=
    hinv.comp (hφ.mono inter_subset_left) fun x hx => hx.2
  have hdet : ∀ x ∈ N ∩ φ ⁻¹' range e, 0 < (fderiv ℝ (ι ∘ φ) x).det := fun x hx => by
    have h1 : φ =ᶠ[𝓝 x] e ∘ (ι ∘ φ) := by
      filter_upwards [hN'.mem_nhds hx] with y hy using (hι _ hy.2).symm
    have h2 := hd x hx.1
    rw [h1.fderiv_eq, fderiv_comp x (he.contDiff.differentiable (by simp) _)
      ((hψ.contDiffAt (hN'.mem_nhds hx)).differentiableAt (by simp))] at h2
    have h3 : ((fderiv ℝ e ((ι ∘ φ) x)).comp (fderiv ℝ (ι ∘ φ) x)).det =
        (fderiv ℝ e ((ι ∘ φ) x)).det * (fderiv ℝ (ι ∘ φ) x).det := LinearMap.det_comp _ _
    rw [h3] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (he.det_pos _)
  obtain ⟨Θ, hΘ, h⟩ := exists_supportedFamily_eqOn_ball hN' (fun x hx => ⟨hB hx, hr hx⟩) hψ
    (fun x hx y hy hxy => hi hx.1 hy.1 (by
      rw [← hι _ hx.2, ← hι _ hy.2]
      exact congrArg e hxy))
    (fun x hx => bijective_of_det_pos (hdet x hx))
    (hdet 0 ⟨hB (mem_closedBall_self zero_le_one), hr (mem_closedBall_self zero_le_one)⟩)
  obtain ⟨S, hS, hSe⟩ := hΘ.exists_conj isOpen_univ he.contDiff.contDiffOn he.injective.injOn
    fun x _ => bijective_of_det_pos (he.det_pos x)
  rw [image_univ] at hS
  refine ⟨S, hS, ?_⟩
  filter_upwards [h, hN'.mem_nhdsSet.2 fun x hx => ⟨hB hx, hr hx⟩] with x hx hx'
  rw [hSe 1 x (mem_univ _), hx]
  exact hι _ hx'.2

/-- The whole space squeezed into the cube of an oriented coordinate ball. -/
theorem exists_isCell (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) :
    ∃ e, IsCell e ∧ range e ⊆ φ '' standardBall ∧ e 0 = φ 0 ∧
      ∀ x ∈ closedBall (0 : R3) 1, φ x ∈ range e := by
  have hs : ContDiff ℝ ∞ φ := hφ.1.contDiff
  have hd := (BallStandard.preserves_iff (hs.differentiable (by simp))).1 hφ.2.1
  have hb := (contDiff_ballCompress 1).differentiable (by simp)
  have hd' := (BallStandard.preserves_iff hb).1 (preserves_ballCompress one_pos)
  have hin : ∀ x, (1 / 2 : ℝ) • ballCompress 1 x ∈ standardBall := fun x k => by
    have := abs_ballCompress_lt one_pos x k
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  refine ⟨fun x => φ ((1 / 2 : ℝ) • ballCompress 1 x), ⟨?_, fun x y h => ?_, fun x => ?_⟩, ?_, ?_,
    fun x hx => ⟨(2 : ℝ) • x, ?_⟩⟩
  · exact hs.comp ((contDiff_ballCompress 1).const_smul (1 / 2 : ℝ))
  · exact injective_ballCompress one_pos (smul_right_injective R3 (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (hφ.2.2 (hin x) (hin y) h))
  · have h1 : HasFDerivAt (fun x => φ ((1 / 2 : ℝ) • ballCompress 1 x))
        ((fderiv ℝ φ ((1 / 2 : ℝ) • ballCompress 1 x)).comp
          ((1 / 2 : ℝ) • fderiv ℝ (ballCompress 1) x)) x :=
      (hs.differentiable (by simp) _).hasFDerivAt.comp x ((hb x).hasFDerivAt.const_smul (1 / 2 : ℝ))
    rw [h1.fderiv]
    have h2 : ((fderiv ℝ φ ((1 / 2 : ℝ) • ballCompress 1 x)).comp
        ((1 / 2 : ℝ) • fderiv ℝ (ballCompress 1) x)).det =
        (fderiv ℝ φ ((1 / 2 : ℝ) • ballCompress 1 x)).det *
          ((1 / 2 : ℝ) ^ Module.finrank ℝ R3 * (fderiv ℝ (ballCompress 1) x).det) :=
      (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_smul _ _))
    rw [h2]
    have := hd' x
    have := hd ((1 / 2 : ℝ) • ballCompress 1 x)
    positivity
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hin x, rfl⟩
  · simp [ballCompress_of_mem_standardBall one_pos (x := 0) (fun k => by simp)]
  · have h1 : (2 : ℝ) • x ∈ standardBall := fun k => by
      have h2 : |x k| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x k
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mem_closedBall_zero_iff.1 hx]
    simp only [ballCompress_of_mem_standardBall one_pos h1, smul_smul]
    norm_num

/-- A ball of radius at most one in a coordinate ball, moved by a diffeomorphism into a cell, is
carried to the unit ball of the cell. -/
theorem IsCell.carries_smul {e : R3 → R3} (he : IsCell e)
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {Θ : ℝ → R3 → R3}
    (hΘ : IsSupportedFamily W Θ) (t : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hr : ∀ x ∈ closedBall (0 : R3) 1, Θ t (φ (ε • x)) ∈ range e) :
    Carries (range e) e fun x => Θ t (φ (ε • x)) := by
  have hs : ContDiff ℝ ∞ φ := hφ.1.contDiff
  have hd := (BallStandard.preserves_iff (hs.differentiable (by simp))).1 hφ.2.1
  have hin : ∀ x ∈ ball (0 : R3) 2, ε • x ∈ standardBall := fun x hx k => by
    have h2 : |x k| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x k
    have h3 := mem_ball_zero_iff.1 hx
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h0]
    nlinarith [abs_nonneg (x k)]
  refine he.carries isOpen_ball (closedBall_subset_ball one_lt_two)
    ((hΘ.contDiff t).comp (hs.comp (contDiff_id.const_smul ε))).contDiffOn
    (fun x hx y hy h => smul_right_injective R3 h0.ne'
      (hφ.2.2 (hin x hx) (hin y hy) ((hΘ.bijective t).injective h))) (fun x _ => ?_) hr
  have h2 : HasFDerivAt (fun x => Θ t (φ (ε • x))) ((fderiv ℝ (Θ t) (φ (ε • x))).comp
      ((fderiv ℝ φ (ε • x)).comp (ε • ContinuousLinearMap.id ℝ R3))) x :=
    ((hΘ.contDiff t).differentiable (by simp) _).hasFDerivAt.comp x
      ((hs.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul ε))
  rw [h2.fderiv]
  have h3 : ((fderiv ℝ (Θ t) (φ (ε • x))).comp
      ((fderiv ℝ φ (ε • x)).comp (ε • ContinuousLinearMap.id ℝ R3))).det =
      (fderiv ℝ (Θ t) (φ (ε • x))).det * ((fderiv ℝ φ (ε • x)).det *
        (ε ^ Module.finrank ℝ R3 * 1)) :=
    (LinearMap.det_comp _ _).trans (congrArg _ ((LinearMap.det_comp _ _).trans
      (congrArg _ ((LinearMap.det_smul _ _).trans (congrArg _ LinearMap.det_id)))))
  rw [h3]
  have := hΘ.det_fderiv_pos t (φ (ε • x))
  have := hd (ε • x)
  positivity

/-- **Discs in a connected open subset** of space are carried into each other. -/
theorem IsChartIn.carries (hW : IsOpen W) (hc : IsPreconnected W) (hφ : IsChartIn W φ)
    (hφ' : IsChartIn W φ') : Carries W φ φ' := by
  have h00 : (0 : R3) ∈ standardBall := fun k => by simp
  obtain ⟨e, he, hr, -, hB⟩ := exists_isCell hφ.1
  obtain ⟨e', he', hr', h0, hB'⟩ := exists_isCell hφ'.1
  obtain ⟨Θ, hΘ, hx⟩ := exists_isSupportedFamily_apply_eq hW hc (hφ.2 ⟨0, h00, rfl⟩)
    (hφ'.2 ⟨0, h00, rfl⟩)
  have hs : Continuous φ := hφ.1.1.continuous
  have hnhds : (fun x => Θ 1 (φ x)) ⁻¹' range e' ∈ 𝓝 (0 : R3) :=
    ((hΘ.contDiff 1).continuous.comp hs).continuousAt.preimage_mem_nhds
      (he'.isOpen_range.mem_nhds ⟨0, by rw [h0]; exact hx.symm⟩)
  obtain ⟨ε, hε, hε'⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hsm : ∀ x ∈ closedBall (0 : R3) 1, ‖min ε 1 • x‖ ≤ min ε 1 := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.1 hx)
  have k1 : Carries W e φ := by
    simpa using (he.carries_smul hφ.1 (IsSupportedFamily.refl W) 0 one_pos le_rfl
      (by simpa using hB)).mono (hr.trans hφ.2)
  have k2 : Carries W e fun x => φ (min ε 1 • x) :=
    (he.carries_smul hφ.1 (IsSupportedFamily.refl W) 0 hδ (min_le_right _ _) fun x hx =>
      hB _ (mem_closedBall_zero_iff.2 ((hsm x hx).trans (min_le_right _ _)))).mono (hr.trans hφ.2)
  have k3 : Carries W e' fun x => Θ 1 (φ (min ε 1 • x)) :=
    (he'.carries_smul hφ.1 hΘ 1 hδ (min_le_right _ _) fun x hx =>
      hε' (mem_closedBall_zero_iff.2 ((hsm x hx).trans (min_le_left _ _)))).mono (hr'.trans hφ'.2)
  have k4 : Carries W e' φ' := by
    simpa using (he'.carries_smul hφ'.1 (IsSupportedFamily.refl W) 0 one_pos le_rfl
      (by simpa using hB')).mono (hr'.trans hφ'.2)
  have k5 : Carries W (fun x => φ (min ε 1 • x)) fun x => Θ 1 (φ (min ε 1 • x)) :=
    ⟨Θ, hΘ, Filter.Eventually.of_forall fun _ => rfl⟩
  exact k1.symm.trans (k2.trans (k5.trans (k3.symm.trans k4)))

end Homfly
