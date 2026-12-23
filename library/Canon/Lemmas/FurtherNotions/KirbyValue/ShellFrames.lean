/-
The part of a framed link in a shell round a foot of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameFigure
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellBox

/-!
# Frames in the coordinates of a shell

The part of a shell round a foot of an upright 1-handle that lies over a square of directions has
the coordinates of a cube (`KirbyValue.ShellBox`).  The frames of the cores of a family of bands are
read in these coordinates.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footShell`: the coordinates.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_footShell_lift`: smooth maps to the shell are read in them.
* `FurtherNotions.RelativeHandlebody.footShell_not`: the coordinates at the two feet of a handle differ
  by a half turn.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinates of the part over a square of directions of the shell between the spheres of
radius `a` and `b` round the foot `φ e`. -/
def footShell (φ : AttachingMap) (e top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  φ e (mirror e (shellBox top a b q))

/-- A smooth map is lifted through a smooth map with bijective differential. -/
theorem exists_lift_of_bijective {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {q : E} (hf : ContDiffAt ℝ ∞ f q)
    (hb : Bijective (fderiv ℝ f q)) {k : G → F} {x : G} (hk : ContDiffAt ℝ ∞ k x)
    (h : k x = f q) :
    ∃ κ : G → E, ContDiffAt ℝ ∞ κ x ∧ κ x = q ∧ ∀ᶠ z in 𝓝 x, f (κ z) = k z := by
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.ofBijective (fderiv ℝ f q)
      (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2) : E ≃L[ℝ] F) :
        E →L[ℝ] F) q := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hl := hf.localInverse_apply_image hd (by simp)
  have hr := (hf.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  refine ⟨hf.localInverse hd (by simp) ∘ k, ?_, ?_, ?_⟩
  · refine ContDiffAt.comp x ?_ hk
    rw [h]
    exact hf.to_localInverse hd (by simp)
  · rw [comp_apply, h, hl]
  · have h' := hk.continuousAt.tendsto
    rw [h] at h'
    exact h'.eventually hr

variable {φ : AttachingMap} {e top : Bool} {a b r₀ : ℝ} {q : ℝ × ℝ × ℝ}

/-- The coordinates of a shell are a local diffeomorphism. -/
theorem bijective_fderiv_shellBox (top : Bool) (ha : 0 < a) (hab : a < b) (q : ℝ × ℝ × ℝ) :
    Bijective (fderiv ℝ (shellBox top a b) q) := by
  have hinj : Injective (fderiv ℝ (shellBox top a b) q) := by
    let P : Space →L[ℝ] ℝ × ℝ × ℝ := (-(EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)).prod
      ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).prod (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ))
    exact Injective.of_comp (f := P) (injective_of_det3_pos
      (L := P.comp (fderiv ℝ (shellBox top a b) q)) (det3_fderiv_shellBox_pos top ha hab q))
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  simp

/-- The coordinates round an upright foot. -/
theorem footShell_eq (hup : IsUprightFoot φ e r₀) (h : ‖shellBox top a b q‖ ≤ 2) :
    footShell φ e top a b q = φ e 0 + r₀ • shellBox top a b q := by
  rw [footShell, hup.2 _ (mem_closedBall_zero_iff.2 (by rwa [norm_mirror])), mirror_mirror]

/-- Near the points inside the ball of an upright foot the coordinates are those of the shell,
moved and enlarged. -/
theorem footShell_eventuallyEq (hup : IsUprightFoot φ e r₀) (h : ‖shellBox top a b q‖ < 2) :
    footShell φ e top a b =ᶠ[𝓝 q] fun q => φ e 0 + r₀ • shellBox top a b q := by
  filter_upwards [(contDiff_shellBox top a b).continuous.norm.continuousAt.eventually
    (gt_mem_nhds h)] with q' hq'
  exact footShell_eq hup hq'.le

/-- The coordinates of a shell round an upright foot are a local diffeomorphism. -/
theorem bijective_fderiv_footShell (hup : IsUprightFoot φ e r₀) (ha : 0 < a) (hab : a < b)
    (h : ‖shellBox top a b q‖ < 2) : Bijective (fderiv ℝ (footShell φ e top a b) q) := by
  rw [(footShell_eventuallyEq hup h).fderiv_eq, fderiv_const_add, fderiv_fun_const_smul
    ((contDiff_shellBox top a b).differentiable (by simp) q)]
  have h1 : Bijective fun v : Space => r₀ • v := (Homeomorph.smulOfNeZero r₀ hup.1.ne').bijective
  exact h1.comp (bijective_fderiv_shellBox top ha hab q)

/-- The coordinates of a shell round an upright foot are smooth inside the ball of the foot. -/
theorem contDiffAt_footShell (hup : IsUprightFoot φ e r₀) (h : ‖shellBox top a b q‖ < 2) :
    ContDiffAt ℝ ∞ (footShell φ e top a b) q :=
  (contDiffAt_const.add
    ((contDiff_shellBox top a b).contDiffAt.const_smul r₀)).congr_of_eventuallyEq
      (footShell_eventuallyEq hup h)

/-- **Smooth maps to a shell** are read in its coordinates. -/
theorem exists_footShell_lift (hup : IsUprightFoot φ e r₀) (ha : 0 < a) (hab : a < b)
    (h : ‖shellBox top a b q‖ < 2) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : G → Space} {x : G} (hk : ContDiffAt ℝ ∞ k x) (hkx : k x = footShell φ e top a b q) :
    ∃ κ : G → ℝ × ℝ × ℝ, ContDiffAt ℝ ∞ κ x ∧ κ x = q ∧
      ∀ᶠ z in 𝓝 x, footShell φ e top a b (κ z) = k z :=
  exists_lift_of_bijective (contDiffAt_footShell hup h) (bijective_fderiv_footShell hup ha hab h) hk
    hkx

/-- **The two feet of a handle.**  Points of the shells round the two feet that are identified in
the front boundary have coordinates that differ by a half turn. -/
theorem footShell_not (φ : AttachingMap) (e top : Bool) (a b : ℝ) (q : ℝ × ℝ × ℝ) :
    footShell φ (!e) top b⁻¹ a⁻¹ (q.1, 1 - q.2.1, 1 - q.2.2) =
      φ (!e) (invert (mirror e (shellBox top a b q))) := by
  have h0 : ∀ v, mirror false v = v := fun v => by
    ext i
    fin_cases i <;> simp [mirror]
  rw [footShell, ← mirror_invert_shellBox]
  cases e
  · rw [h0, Bool.not_false, mirror_mirror]
  · have h1 : invert (mirror true (shellBox top a b q)) =
        mirror true (invert (shellBox top a b q)) := by
      ext i
      rw [invert_apply, norm_mirror]
      fin_cases i <;> simp [mirror, invert_apply]
    rw [h1, Bool.not_true, h0]

end FurtherNotions.RelativeHandlebody

end
