/-
A circle-valued function about the core of a leaf, with a vertical wall above the core.
-/
import Canon.Lemmas.Clasper.CoreWindingClasp
import Canon.Lemmas.Clasper.SurgeryHomology
import Canon.Lemmas.FurtherTheory.HomologyCylinders.HoledDouble

/-!
# The wall above the core of a leaf

The flat Y-clasper lies over a disc with three holes.  The function `leafWall` winds about the core
of its leaf at the slot `0` and is `1` away from a wall above this core.  The parallel of the node
at this slot meets the wall once, the parallels at the other slots do not meet it.  In the product
of a surface and an interval the wall ends on the top surface or on the bottom surface.

## Main results

* `FurtherTheory.HomologyCylinders.leafWall`, `FurtherTheory.HomologyCylinders.surfaceWall`: the
  function in the model and in the product.
* `FurtherTheory.HomologyCylinders.degree_leafWall_node`: the degree along the parallel of the node.
* `FurtherTheory.HomologyCylinders.leafWall_ray`: the function along a ray across the wall.
* `FurtherTheory.HomologyCylinders.continuousOn_surfaceWall`: it is continuous off the core.
-/

open Set Metric Topology Clasper

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-- The function that winds round the core of the leaf at slot `0` of the flat Y-clasper and is `1`
away from the wall above this core. -/
def leafWall (p : ℝ × ℂ) : Circle := wedgeCollapse (Complex.I * coreLevel (stdFlip false p))

theorem coreLevel_stdFlip (p : ℝ × ℂ) : coreLevel (stdFlip false p) =
    ⟨‖p.2 - 21 / 5‖ - 2, p.1 - ((p.2 - 21 / 5) ^ 3).im / 32⟩ := by
  have e : (26 / 5 - p.2 - 1 : ℂ) = -(p.2 - 21 / 5) := by ring
  simp only [coreLevel, stdFlip, Bool.false_eq_true, if_false, e, norm_neg]
  rw [Odd.neg_pow (by decide), Complex.neg_im, neg_div, ← sub_eq_add_neg]

theorem leafWall_eq_one_of_not {p : ℝ × ℂ} (h : ¬ (0 < (coreLevel (stdFlip false p)).im ∧
    8 * |‖p.2 - 21 / 5‖ - 2| < 1)) : leafWall p = 1 := by
  refine wedgeCollapse_eq_one fun h' => h ⟨?_, ?_⟩
  · simpa using h'.1
  · have := h'.2.trans_le (min_le_left _ _)
    simpa [coreLevel_stdFlip] using this

/-- The wall lies over a thin ring. -/
theorem leafWall_eq_one {p : ℝ × ℂ} (h : 1 / 8 ≤ |‖p.2 - 21 / 5‖ - 2|) : leafWall p = 1 :=
  leafWall_eq_one_of_not fun h' => by linarith [h'.2]

/-- The wall lies above the core. -/
theorem leafWall_eq_one_of_le {p : ℝ × ℂ} (h : p.1 ≤ -1) : leafWall p = 1 :=
  leafWall_eq_one_of_not fun ⟨h1, h2⟩ => by
    have h3 : ‖p.2 - 21 / 5‖ < 3 := by
      have := (abs_lt.1 (show |‖p.2 - 21 / 5‖ - 2| < 1 by linarith)).2
      linarith
    have h4 := (abs_le.1 (Complex.abs_im_le_norm ((p.2 - 21 / 5) ^ 3))).1
    rw [norm_pow] at h4
    have h5 : ‖p.2 - 21 / 5‖ ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h3 (norm_nonneg _) (by norm_num)
    rw [coreLevel_stdFlip] at h1
    simp only at h1
    linarith

/-- The function is continuous off the core. -/
theorem continuousOn_leafWall : ContinuousOn leafWall {p | coreLevel (stdFlip false p) ≠ 0} :=
  continuousOn_wedgeCollapse.comp (continuous_const.mul
    (continuous_coreLevel.comp (continuous_stdFlip false))).continuousOn fun _ hp =>
      mul_ne_zero Complex.I_ne_zero hp

/-- **The wall meets the parallel of the node at slot `0` once.** -/
theorem degree_leafWall_node (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = leafWall (stdTube ((z : ℂ).arg, 1))) : Circle.degree f = -1 := by
  have hne : ∀ z : Circle, coreLevel (stdFlip false (stdTube ((z : ℂ).arg, 1))) ≠ 0 := fun z h => by
    obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero h
    exact stdTube_ne_stdFlip_stdTube false t _ (by simp) (by simp) ht.symm
  have hc : Continuous fun z : Circle => coreLevel (stdFlip false (stdTube ((z : ℂ).arg, 1))) :=
    continuous_coreLevel.comp ((continuous_stdFlip false).comp
      (continuous_stdTube_arg continuous_id continuous_const))
  -- turning the wall down into the disc of the leaf
  let F : C(unitInterval × Circle, Circle) :=
    ⟨fun x => wedgeCollapse ((Circle.exp (x.1 * (Real.pi / 2)) : Circle) *
        coreLevel (stdFlip false (stdTube ((x.2 : ℂ).arg, 1)))),
      continuousOn_wedgeCollapse.comp_continuous (.mul (by fun_prop) (hc.comp continuous_snd))
        fun x => mul_ne_zero (Circle.coe_ne_zero _) (hne _)⟩
  let f₀ : C(Circle, Circle) := ⟨fun z => F (0, z), by fun_prop⟩
  have h0 := degree_coreWinding_stdFlip_parallel false f₀ fun z => by
    show wedgeCollapse _ = wedgeCollapse _
    simp
  refine Eq.trans (Circle.degree_eq_of_homotopic (g := f₀) ?_) h0
  refine ContinuousMap.Homotopic.symm ⟨⟨F, fun z => rfl, fun z => ?_⟩⟩
  rw [hf]
  show wedgeCollapse _ = wedgeCollapse _
  simp [Complex.exp_pi_div_two_mul_I]

/-- The parallels of the node at the other slots do not meet the wall. -/
theorem leafWall_slotRot {k : Fin 3} (hk : k ≠ 0) (z : Circle) :
    leafWall (slotRot k (stdTube ((z : ℂ).arg, 1))) = 1 := by
  refine leafWall_eq_one ?_
  have e : (slotRot k (stdTube ((z : ℂ).arg, 1))).2 =
      slotDir k + ((2 + 1 / 20 : ℝ) : ℂ) * (slotDir k * z) := by
    rw [stdTube_arg]
    simp only [slotRot, Complex.one_re]
    ring
  have h1 := slotDir_re_of_ne_zero hk
  have h2 : (slotDir k * z).re ≤ 1 := (Complex.re_le_norm _).trans (by
    rw [norm_mul, Circle.norm_coe, norm_slotDir, mul_one])
  have h3 := Complex.re_le_norm (21 / 5 - (slotDir k + ((2 + 1 / 20 : ℝ) : ℂ) * (slotDir k * z)))
  rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, h1] at h3
  have h4 : (21 / 5 : ℂ).re = 21 / 5 := by norm_num
  rw [e, norm_sub_rev]
  refine le_trans ?_ (le_abs_self _)
  rw [h4] at h3
  linarith

/-- The wall over the ray out of the leaf, far above the core. -/
theorem leafWall_ray {x : ℝ} (hx : 21 / 5 ≤ x) : leafWall (2, (x : ℂ)) =
    Circle.exp (2 * Real.pi * max 0 (min 1 ((8 * (x - 31 / 5) + 1) / 2))) := by
  have e : (x : ℂ) - 21 / 5 = ((x - 21 / 5 : ℝ) : ℂ) := by push_cast; ring
  have hu : Complex.I * coreLevel (stdFlip false (2, (x : ℂ))) = ⟨-2, x - 31 / 5⟩ := by
    rw [coreLevel_stdFlip, e, ← Complex.ofReal_pow]
    simp only [Complex.norm_real, Complex.ofReal_im, Real.norm_of_nonneg (sub_nonneg.2 hx)]
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  have h8 : (x - 31 / 5) / (min 1 (- -2) / 8) = 8 * (x - 31 / 5) := by
    rw [neg_neg, min_eq_left one_le_two]
    ring
  rw [leafWall, hu, wedgeCollapse, if_pos (by norm_num), h8]

/-- The ring over which the wall lies. -/
def wallRing : Set ℂ := {ζ | |‖ζ - 21 / 5‖ - 2| ≤ 1 / 8}

theorem isCompact_wallRing : IsCompact wallRing :=
  (isCompact_closedBall (21 / 5 : ℂ) (17 / 8)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun ζ hζ => by
      have := (abs_le.1 (show |‖ζ - 21 / 5‖ - 2| ≤ 1 / 8 from hζ)).2
      rw [mem_closedBall, dist_eq_norm]
      linarith

theorem wallRing_subset : wallRing ⊆ threeHoledDisc := fun ζ hζ => by
  obtain ⟨h1, h2⟩ := abs_le.1 (show |‖ζ - 21 / 5‖ - 2| ≤ 1 / 8 from hζ)
  have h21 : ‖(21 / 5 : ℂ)‖ = 21 / 5 := by norm_num
  refine ⟨?_, fun k => ?_⟩
  · have := norm_sub_norm_le ζ (21 / 5)
    rw [h21] at this
    linarith
  · by_cases hk : k = 0
    · subst hk
      have h3 : slotDir 0 = 1 := by simp [slotDir_eq_cases]
      have h4 : ζ - 21 / 5 = (ζ - 26 / 5 * slotDir 0) + 1 := by rw [h3]; ring
      have h5 := norm_add_le (ζ - 26 / 5 * slotDir 0) 1
      rw [← h4, norm_one] at h5
      linarith
    · have h3 := slotDir_re_of_ne_zero hk
      have h4 := Complex.re_le_norm (21 / 5 - 26 / 5 * slotDir k)
      have h5 : (21 / 5 - 26 / 5 * slotDir k).re = 34 / 5 := by
        have e1 : (21 / 5 : ℂ) = ((21 / 5 : ℝ) : ℂ) := by push_cast; rfl
        have e2 : (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) := by push_cast; rfl
        rw [e1, e2, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, h3]
        norm_num
      have h6 := norm_sub_norm_le (21 / 5 - 26 / 5 * slotDir k) (21 / 5 - ζ)
      rw [sub_sub_sub_cancel_left, norm_sub_rev (21 / 5) ζ] at h6
      linarith

section Surface

variable {X : Type*} [TopologicalSpace X] {e : ℂ → X} {r : C(X, ℂ)} {s : ℝ}

open Classical in
/-- The wall in the product of a surface and an interval: `e` places the disc with three holes in
the surface, `r` reads its points, and `s` is the sense of the heights. -/
def surfaceWall (e : ℂ → X) (r : C(X, ℂ)) (s : ℝ) (y : X × Icc (-1 : ℝ) 1) : Circle :=
  if y.1 ∈ e '' wallRing then leafWall (2 * (s * y.2), r y.1) else 1

theorem surfaceWall_apply (hr : ∀ ζ ∈ threeHoledDisc, r (e ζ) = ζ) {ζ : ℂ}
    (hζ : ζ ∈ threeHoledDisc) (τ : Icc (-1 : ℝ) 1) :
    surfaceWall e r s (e ζ, τ) = leafWall (2 * (s * τ), ζ) := by
  unfold surfaceWall
  split_ifs with h
  · rw [hr ζ hζ]
  · refine (leafWall_eq_one (not_lt.1 fun h' => h ⟨ζ, ?_, rfl⟩)).symm
    exact le_of_lt h'

theorem surfaceWall_eq_one {y : X × Icc (-1 : ℝ) 1} (h : y.1 ∉ e '' threeHoledDisc) :
    surfaceWall e r s y = 1 :=
  if_neg fun h' => h (image_mono wallRing_subset h')

/-- The wall function is continuous off the core. -/
theorem continuousOn_surfaceWall [T2Space X] (he : IsOpenEmbedding (threeHoledDisc.domRestrict e))
    (hr : ∀ ζ ∈ threeHoledDisc, r (e ζ) = ζ) : ContinuousOn (surfaceWall e r s)
      {y | ∀ ζ ∈ threeHoledDisc, e ζ = y.1 → coreLevel (stdFlip false (2 * (s * y.2), ζ)) ≠ 0} := by
  have hc : ContinuousOn e threeHoledDisc := continuousOn_iff_continuous_domRestrict.2 he.continuous
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : y.1 ∈ e '' threeHoledDisc
  · have hO : IsOpen (e '' threeHoledDisc) := by
      rw [← range_domRestrict]
      exact he.isOpen_range
    have hev : (fun y : X × Icc (-1 : ℝ) 1 => leafWall (2 * (s * y.2), r y.1)) =ᶠ[𝓝 y]
        surfaceWall e r s := by
      filter_upwards [(hO.preimage continuous_fst).mem_nhds h] with z hz
      obtain ⟨ζ, hζ, hz⟩ := hz
      have := surfaceWall_apply (s := s) hr hζ z.2
      rw [hz] at this
      exact (by rw [← hz, hr ζ hζ, this])
    obtain ⟨ζ, hζ, hζy⟩ := h
    have hO' : IsOpen {p : ℝ × ℂ | coreLevel (stdFlip false p) ≠ 0} :=
      (isClosed_singleton.preimage
        (continuous_coreLevel.comp (continuous_stdFlip false))).isOpen_compl
    have hp : (2 * (s * (y.2 : ℝ)), r y.1) ∈ {p : ℝ × ℂ | coreLevel (stdFlip false p) ≠ 0} := by
      rw [← hζy, hr ζ hζ]
      exact hy ζ hζ hζy
    exact ((continuousOn_leafWall.continuousAt (hO'.mem_nhds hp)).comp
      (f := fun y : X × Icc (-1 : ℝ) 1 => (2 * (s * (y.2 : ℝ)), r y.1)) (by fun_prop)).congr hev
  · have hC : IsClosed (e '' wallRing) :=
      (isCompact_wallRing.image_of_continuousOn (hc.mono wallRing_subset)).isClosed
    have hy' : y.1 ∈ (e '' wallRing)ᶜ := fun h' => h (image_mono wallRing_subset h')
    refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [(hC.isOpen_compl.preimage continuous_fst).mem_nhds hy'] with z hz
    exact (if_neg hz).symm

end Surface

end FurtherTheory.HomologyCylinders

end
