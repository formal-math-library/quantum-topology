/-
Turning space around a circle, angle by angle.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Profile
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Toroidal

/-!
# Turns around a circle

A change of the angle that depends smoothly on the toroidal radius gives a map of space: the
toroidal coordinate `v` is kept and the angle is changed.  On the circle itself it is the identity.

* `HandleCalculus.Stabilising.turnDiffeo`: the turn as a partial diffeomorphism off the circle.
-/

open Set Complex
open scoped Real ContDiff Manifold Topology

noncomputable section

namespace HandleCalculus.Stabilising

/-- A smooth family of diffeomorphisms of the line with a smooth inverse. -/
structure AngleChange where
  /-- The change of the angle. -/
  toFun : ℝ → ℝ → ℝ
  /-- The inverse change. -/
  invFun : ℝ → ℝ → ℝ
  left_inv : ∀ C β, invFun C (toFun C β) = β
  right_inv : ∀ C β, toFun C (invFun C β) = β
  contDiff_toFun : ContDiff ℝ ∞ fun p : ℝ × ℝ => toFun p.1 p.2
  contDiff_invFun : ContDiff ℝ ∞ fun p : ℝ × ℝ => invFun p.1 p.2

/-- The inverse change of the angle. -/
def AngleChange.symm (P : AngleChange) : AngleChange :=
  ⟨P.invFun, P.toFun, P.right_inv, P.left_inv, P.contDiff_invFun, P.contDiff_toFun⟩

/-- The opening of a straight angle to a third of the circle, fixed far from the circle. -/
def openingChange : AngleChange :=
  ⟨openAngle, closeAngle, closeAngle_openAngle, openAngle_closeAngle, contDiff_openAngle,
    contDiff_closeAngle⟩

/-- The linear opening of the straight angle around `π`. -/
def middleChange : AngleChange where
  toFun _ β := π + 2 / 3 * (β - π)
  invFun _ β := π + 3 / 2 * (β - π)
  left_inv _ β := by ring
  right_inv _ β := by ring
  contDiff_toFun := by fun_prop
  contDiff_invFun := by fun_prop

/-- The new angle of a point. -/
def newAngle (m : ℝ) (P : AngleChange) (x : ℂ × ℝ) : ℝ :=
  P.toFun (radius (vec x)) (angle m (bipolar x))

/-- The turn, the identity on the circle. -/
def turnMap (m : ℝ) (P : AngleChange) (x : ℂ × ℝ) : ℂ × ℝ :=
  if bipolar x = 0 then x else point (vec x, newAngle m P x)

/-- The points at which the turn is a diffeomorphism. -/
def turnDomain (m : ℝ) (P : AngleChange) : Set (ℂ × ℝ) :=
  {x | bipolar x ∈ branchDomain m ∧ pointDomain (vec x, newAngle m P x) ∧
    newAngle m P x ∈ Ioo (m - π) (m + π)}

variable {m : ℝ} {P : AngleChange} {x : ℂ × ℝ}

theorem turnMap_eq_point (hx : bipolar x ≠ 0) : turnMap m P x = point (vec x, newAngle m P x) :=
  if_neg hx

theorem turnMap_coords (hx : bipolar x ≠ 0) (hq : pointDomain (vec x, newAngle m P x))
    (hm : newAngle m P x ∈ Ioc (m - π) (m + π)) :
    bipolar (turnMap m P x) ≠ 0 ∧ vec (turnMap m P x) = vec x ∧
      angle m (bipolar (turnMap m P x)) = newAngle m P x := by
  have hpos : 0 < 2 * core ^ 2 / (radius (vec x) - Real.cos (newAngle m P x)) :=
    div_pos (by positivity [core_pos]) hq
  rw [turnMap_eq_point hx]
  refine ⟨?_, vec_point hq, ?_⟩
  · rw [← norm_ne_zero_iff, norm_bipolar_point hq]
    exact hpos.ne'
  · rw [bipolar_point hq]
    exact angle_smul_dirPoint hpos hm

theorem turnMap_mem (hx : x ∈ turnDomain m P) : turnMap m P x ∈ turnDomain m P.symm := by
  obtain ⟨hb, hq, hm⟩ := hx
  have h0 := ne_zero_of_mem_branchDomain hb
  obtain ⟨-, hv, ha⟩ := turnMap_coords h0 hq (Ioo_subset_Ioc_self hm)
  have hn : newAngle m P.symm (turnMap m P x) = angle m (bipolar x) := by
    rw [newAngle, hv, ha]
    exact P.left_inv _ _
  refine ⟨?_, ?_, hn ▸ angle_mem_Ioo hb⟩
  · rw [turnMap_eq_point h0, bipolar_point hq]
    exact smul_dirPoint_mem_branchDomain (div_pos (by positivity [core_pos]) hq) hm
  · rw [pointDomain, hv, hn, pointDomain_vec_angle m h0]
    exact div_pos (by positivity [core_pos]) (norm_pos_iff.2 h0)

theorem turnMap_turnMap (hx : bipolar x ≠ 0) (hq : pointDomain (vec x, newAngle m P x))
    (hm : newAngle m P x ∈ Ioc (m - π) (m + π)) :
    turnMap m P.symm (turnMap m P x) = x := by
  obtain ⟨h0, hv, ha⟩ := turnMap_coords hx hq hm
  rw [turnMap_eq_point h0, newAngle, hv, ha]
  conv_rhs => rw [← point_vec_angle m hx]
  exact congrArg (fun t => point (vec x, t)) (P.left_inv _ _)

theorem contDiffAt_newAngle (hb : bipolar x ∈ branchDomain m) :
    ContDiffAt ℝ ∞ (newAngle m P) x :=
  P.contDiff_toFun.contDiffAt.comp x ((contDiff_radius.contDiffAt.comp x
    (contDiffAt_vec (ne_zero_of_mem_branchDomain hb))).prodMk
    ((contDiffAt_angle hb).comp x contDiff_bipolar.contDiffAt))

theorem contDiffAt_turnMap (hx : x ∈ turnDomain m P) : ContDiffAt ℝ ∞ (turnMap m P) x := by
  obtain ⟨hb, hq, -⟩ := hx
  have h0 := ne_zero_of_mem_branchDomain hb
  refine ((contDiffAt_point hq).comp x
    ((contDiffAt_vec h0).prodMk (contDiffAt_newAngle hb))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage contDiff_bipolar.continuous).mem_nhds
    (show x ∈ bipolar ⁻¹' {w | w ≠ 0} from h0)] with y hy using turnMap_eq_point hy

theorem isOpen_turnDomain (m : ℝ) (P : AngleChange) : IsOpen (turnDomain m P) := by
  have hB : IsOpen (bipolar ⁻¹' branchDomain m) :=
    (isOpen_branchDomain m).preimage contDiff_bipolar.continuous
  have hc : ContinuousOn (fun x => (vec x, newAngle m P x)) (bipolar ⁻¹' branchDomain m) :=
    fun x hx => ((contDiffAt_vec (ne_zero_of_mem_branchDomain hx)).prodMk
      (contDiffAt_newAngle hx)).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hB ((toroidalDiffeo m).open_target)

/-- The turn as a partial diffeomorphism off the circle. -/
def turnDiffeo (m : ℝ) (P : AngleChange) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun := turnMap m P
  invFun := turnMap m P.symm
  source := turnDomain m P
  target := turnDomain m P.symm
  map_source' _ hx := turnMap_mem hx
  map_target' _ hx := turnMap_mem (P := P.symm) hx
  left_inv' _ hx := turnMap_turnMap (ne_zero_of_mem_branchDomain hx.1) hx.2.1
    (Ioo_subset_Ioc_self hx.2.2)
  right_inv' _ hx := turnMap_turnMap (P := P.symm) (ne_zero_of_mem_branchDomain hx.1) hx.2.1
    (Ioo_subset_Ioc_self hx.2.2)
  open_source := isOpen_turnDomain m P
  open_target := isOpen_turnDomain m P.symm
  contMDiffOn_toFun _ hx := (contDiffAt_turnMap hx).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun _ hx := (contDiffAt_turnMap hx).contMDiffAt.contMDiffWithinAt

/-- Far from the circle the angle is small and the toroidal radius is near one. -/
theorem far_bounds {m : ℝ} (hm : m = π / 2) (hx : 1 / 2 < heightSq x) :
    bipolar x ≠ 0 ∧ radius (vec x) ≤ 3 / 2 ∧ angle m (bipolar x) ≤ π / 4 := by
  have hh : x.2 ^ 2 ≤ heightSq x := by unfold heightSq; nlinarith [sq_nonneg ‖x.1‖]
  have hre : (bipolar x).re = heightSq x - 1 / 16 := by simp [bipolar, core]; norm_num
  have him : (bipolar x).im = x.2 / 2 := by simp [bipolar, core]; ring
  have hbig : |(bipolar x).im| < (bipolar x).re := by
    rw [hre, him]
    refine abs_lt_of_sq_lt_sq ?_ (by linarith)
    nlinarith
  have h0 : bipolar x ≠ 0 := fun h => by simp [h] at hbig
  refine ⟨h0, ?_, ?_⟩
  · rw [radius_vec h0, div_le_iff₀ (norm_pos_iff.2 h0)]
    have := (bipolar x).re_le_norm
    rw [hre] at this
    simp only [core]
    linarith
  · subst hm
    obtain ⟨hc, hs⟩ := cos_angle_eq (π / 2) h0
    by_contra! hlt
    set β := angle (π / 2) (bipolar x)
    have hmem := angle_mem_Ioc (π / 2) (bipolar x)
    have hcos : Real.sin β < Real.cos β := by
      rw [hc, hs, div_lt_div_iff_of_pos_right (norm_pos_iff.2 h0)]
      have e1 := (abs_lt.1 hbig).2
      simp only [bipolar] at e1
      linarith
    rcases le_or_gt β (π / 2) with hb | hb
    · rw [← Real.cos_pi_div_two_sub] at hcos
      exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith : π / 2 - β ≤ β)) (not_le.2 hcos)
    · have : Real.cos β ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hb.le (by linarith [hmem.2])
      have hre' : 0 < (bipolar x).re := (abs_nonneg _).trans_lt hbig
      rw [hc, div_nonpos_iff] at this
      simp only [bipolar] at hre'
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact h0 (norm_le_zero_iff.1 h)
      · linarith

/-- The opening turn is the identity far from the circle. -/
theorem turnMap_far (P : AngleChange)
    (hP : ∀ C β, C ≤ 3 / 2 → β ≤ π / 4 → P.toFun C β = β) (hx : 1 / 2 < heightSq x) :
    turnMap (π / 2) P x = x := by
  obtain ⟨h0, hC, hβ⟩ := far_bounds rfl hx
  rw [turnMap_eq_point h0, newAngle, hP _ _ hC hβ]
  exact point_vec_angle _ h0

end HandleCalculus.Stabilising

end
