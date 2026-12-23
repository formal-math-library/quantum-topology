/-
Charts of space that carry the lines parallel to the first axis to vertical lines.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ColumnChartCriterion
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CrossingBall

/-!
# Vertical charts

## Main results

* `FurtherProofs.SingularCube.exists_fderiv_single`: the differential of a vertical chart.
* `FurtherProofs.SingularCube.eventually_eq_of_vertProj_eq`: near the first axis a vertical chart
  carries different lines to different vertical lines.
-/

open Diagram Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The two arcs with the rays form a closed set. -/
theorem isClosed_longArcs : IsClosed longArcs :=
  isClosed_eq (InstantonFloer.CubeExample.contDiff_ballEquation.continuous.comp (by fun_prop))
    continuous_const

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A vertical chart carries the lines parallel to the first axis into vertical lines. -/
theorem vertProj_apply_add (hv : IsVerticalChart φ) (p : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    vertProj (φ (p + h • EuclideanSpace.single 0 1)) = vertProj (φ p) := by
  rcases lt_trichotomy h 0 with h1 | rfl | h1
  · have h2 := (hv (p + h • EuclideanSpace.single 0 1) (-h) (neg_pos.2 h1)).1
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h2
    exact h2.symm
  · rw [zero_smul, add_zero]
  · exact (hv p h h1).1

/-- A vertical chart lifts the points of the lines parallel to the first axis. -/
theorem strictMono_apply_add (hv : IsVerticalChart φ) (p : EuclideanSpace ℝ (Fin 3)) :
    StrictMono fun t : ℝ => φ (p + t • EuclideanSpace.single 0 1) 2 := fun t u h => by
  have h1 := (hv (p + t • EuclideanSpace.single 0 1) (u - t) (sub_pos.2 h)).2
  rwa [add_assoc, ← add_smul, add_sub_cancel] at h1

/-- The differential of a vertical chart. -/
theorem exists_fderiv_single (hφ : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hv : IsVerticalChart φ) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ κ > (0 : ℝ), fderiv ℝ φ p (EuclideanSpace.single 0 1) = κ • EuclideanSpace.single 2 1 ∧
      0 < planeDet (vertProj (fderiv ℝ φ p (EuclideanSpace.single 1 1)))
        (vertProj (fderiv ℝ φ p (EuclideanSpace.single 2 1))) := by
  have hl : HasDerivAt (fun t : ℝ => φ (p + t • EuclideanSpace.single 0 1))
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (hφ.1.contDiff.differentiable (by simp) p).hasFDerivAt
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))).const_add p) (by simp)
  set w := fderiv ℝ φ p (EuclideanSpace.single 0 1)
  have h1 : vertProj w = 0 := by
    refine (vertProjL.hasFDerivAt.comp_hasDerivAt 0 hl).unique
      ((hasDerivAt_const (0 : ℝ) (vertProj (φ p))).congr_of_eventuallyEq (.of_forall fun t => ?_))
    exact vertProj_apply_add hv p t
  have h2 : 0 ≤ w 2 := by
    have h3 : HasDerivAt (fun t : ℝ => φ (p + t • EuclideanSpace.single 0 1) 2) (w 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hl
    rw [← h3.deriv]
    refine Monotone.deriv_nonneg fun t u htu => ?_
    rcases htu.eq_or_lt with rfl | h4
    · exact le_rfl
    · have h5 := (hv (p + t • EuclideanSpace.single 0 1) (u - t) (sub_pos.2 h4)).2
      rw [add_assoc, ← add_smul, add_sub_cancel] at h5
      exact h5.le
  have h3 : w = w 2 • EuclideanSpace.single 2 1 := by
    have h4 := congrArg (· 0) h1
    have h5 := congrArg (· 1) h1
    simp only [vertProj] at h4 h5
    ext k
    fin_cases k <;> simp_all
  have h4 : 0 < w 2 * planeDet (vertProj (fderiv ℝ φ p (EuclideanSpace.single 1 1)))
      (vertProj (fderiv ℝ φ p (EuclideanSpace.single 2 1))) := by
    have h4 := hφ.2.1 p
    have h5 : w 0 = 0 := by rw [h3]; simp
    have h6 : w 1 = 0 := by rw [h3]; simp
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three] at h4
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr] at h4
    refine h4.trans_eq ?_
    simp only [w] at h5 h6 ⊢
    simp [planeDet, vertProj, h5, h6]
    ring
  have h5 : 0 < w 2 := h2.lt_of_ne' fun h5 => by
    rw [h5, zero_mul] at h4
    exact lt_irrefl _ h4
  exact ⟨w 2, h5, h3, (mul_pos_iff_of_pos_left h5).1 h4⟩

/-- Near the first axis a vertical chart carries different lines parallel to this axis to different
vertical lines. -/
theorem eventually_eq_of_vertProj_eq
    (hφ : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ) (hv : IsVerticalChart φ)
    {t₀ : ℝ} (h0 : |t₀| ≤ 1) :
    ∀ᶠ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in
      𝓝 (0, t₀ • EuclideanSpace.single 0 1),
      vertProj (φ z.1) = vertProj (φ z.2) → z.1 1 = z.2 1 ∧ z.1 2 = z.2 2 := by
  have hc : Continuous φ := hφ.1.continuous
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hm := strictMono_apply_add hv 0
  have h1 : ∀ᶠ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, t₀ • e),
      φ (z.1 + (-2 : ℝ) • e) 2 < φ z.2 2 := by
    refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_
    have := hm (show -2 < t₀ by linarith [(abs_le.1 h0).1])
    simpa [e] using this
  have h2 : ∀ᶠ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, t₀ • e),
      φ z.2 2 < φ (z.1 + (2 : ℝ) • e) 2 := by
    refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_
    have := hm (show t₀ < 2 by linarith [(abs_le.1 h0).2])
    simpa [e] using this
  have h3 : ∀ᶠ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, t₀ • e),
      ‖z.1‖ < 1 ∧ ‖z.2‖ < 2 := by
    refine ((isOpen_lt (by fun_prop) continuous_const).and
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨by simp, ?_⟩
    simp [e, norm_smul]
    linarith
  filter_upwards [h1, h2, h3] with z h4 h5 h6 h7
  obtain ⟨t, ht, h8⟩ := intermediate_value_Icc (α := ℝ) (δ := ℝ) (a := -2) (b := 2) (by norm_num)
    (f := fun t : ℝ => φ (z.1 + t • e) 2) (by fun_prop) ⟨h4.le, h5.le⟩
  have h9 : z.1 + t • e = z.2 := by
    refine hφ.2.2 (fun k => ?_) (fun k => ?_)
      (eq_of_vertProj_eq_of_apply_two_eq ((vertProj_apply_add hv z.1 t).trans h7) h8)
    · refine (PiLp.norm_apply_le (z.1 + t • e) k).trans ((norm_add_le _ _).trans ?_)
      have h9 : ‖t • e‖ ≤ 2 := by simpa [e, norm_smul] using abs_le.2 ht
      linarith [h6.1]
    · exact (PiLp.norm_apply_le z.2 k).trans (by linarith [h6.2])
  simp [← h9, e]

end FurtherProofs.SingularCube
