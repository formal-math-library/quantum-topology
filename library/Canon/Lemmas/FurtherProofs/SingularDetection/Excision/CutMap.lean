/-
The map that cuts the exterior of a knot and of its meridian from their tubes.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.ClosureParts
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.SphereCharts
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.SphereParts
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.TubeParts

/-!
# Cutting out the tubes of a knot and of its meridian

The 3-sphere without a torus about a knot and one about its meridian has three parts.  The two tubes
go to the two halves of another 3-sphere, and the rest goes to the closure of the knot.

## Main definitions and results

* `SingularDetection.cutMap`: the map.
-/

open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior FarTopology.Excision Lasagna.SphereSquare
open Set Filter Topology Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)

open Classical in
/-- The map of the two tubes to the halves of a 3-sphere and of the rest to the closure. -/
def cutMap (m : ℝ) (G : ℂ → ℂ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ Closed T :=
  let w := discCoord T y
  let ξ : ℂ := (‖w‖⁻¹ : ℝ) * (angleCoord T y : ℂ)
  if y ∉ T 0 '' (univ ×ˢ ball 0 2) then .inr (outerPoint T y)
  else if ‖w‖ < rexp (-m) then .inl (unitPoint (-(angleCoord T y : ℂ), rexp m * w))
  else if ‖ξ + 1‖ < rexp (-m) then .inl (unitPoint (-(rexp m * (ξ + 1)), phase w))
  else .inr (closurePlanePoint T m (phase w) (G ξ))

variable {T} {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}

/-- The map off the tube. -/
theorem cutMap_of_notMem (m : ℝ) (G : ℂ → ℂ) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) : cutMap T m G y = .inr (outerPoint T y) :=
  if_pos hy

/-- The map near the knot. -/
theorem cutMap_tubePoint (hm : 0 < m) (G : ℂ → ℂ) (a : Circle) {w : ℂ} (hw : ‖w‖ < rexp (-m)) :
    cutMap T m G (tubePoint T a w) = .inl (unitPoint (-(a : ℂ), rexp m * w)) := by
  have h1 : rexp (-m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : tubePoint T a w ∈ T 0 '' (univ ×ˢ ball 0 2) :=
    ⟨_, ⟨trivial, by rw [mem_ball_zero_iff]; linarith⟩, rfl⟩
  have h3 : discCoord T (tubePoint T a w) = w := discCoord_apply T _ w
  have h4 : angleCoord T (tubePoint T a w) = a :=
    (angleCoord_apply T _ w).trans (Circle.exp_arg a)
  rw [cutMap]
  simp only [h3, h4, h2, not_true, if_false, hw, if_true]

/-- The map in the meridian coordinate. -/
theorem cutMap_meridianPoint (G : ℂ → ℂ) (p : Circle) {ξ : ℂ} (h1 : 1 / 2 < ‖ξ‖)
    (h2 : ‖ξ‖ ≤ rexp m) : cutMap T m G (meridianPoint T p ξ) =
      if ‖ξ + 1‖ < rexp (-m) then .inl (unitPoint (-(rexp m * (ξ + 1)), p))
      else .inr (closurePlanePoint T m p (G ξ)) := by
  have h0 : 0 < ‖ξ‖ := by linarith
  have hw := norm_disc_meridianPoint p ξ
  have h3 : meridianPoint T p ξ ∈ T 0 '' (univ ×ˢ ball 0 2) := by
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff, hw, inv_lt_comm₀ h0 two_pos]
    linarith
  have h4 : discCoord T (meridianPoint T p ξ) = (‖ξ‖⁻¹ : ℝ) * (p : ℂ) := discCoord_apply T _ _
  have h5 : angleCoord T (meridianPoint T p ξ) = phase ξ := angleCoord_apply T _ _
  have h6 : ((‖ξ‖⁻¹⁻¹ : ℝ) : ℂ) * (phase ξ : ℂ) = ξ := by
    rw [inv_inv, coe_phase (norm_pos_iff.1 h0),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]
  have h7 : ¬‖ξ‖⁻¹ < rexp (-m) := by
    rw [Real.exp_neg, inv_lt_inv₀ h0 (exp_pos m)]
    exact h2.not_gt
  rw [cutMap]
  simp only [h4, h5, hw, h6, h3, h7, not_true, if_false, phase_ofReal_mul (inv_pos.2 h0)]

/-- The map near the knot in the meridian coordinate. -/
theorem cutMap_meridianPoint_of_lt (hm : 0 < m) (G : ℂ → ℂ) (p : Circle) {ξ : ℂ}
    (h : rexp m < ‖ξ‖) :
    cutMap T m G (meridianPoint T p ξ) = .inl (unitPoint (-(rexp (-m) * ξ), p)) := by
  have h0 : 0 < ‖ξ‖ := (exp_pos m).trans h
  have h1 : ‖((‖ξ‖⁻¹ : ℝ) : ℂ) * (p : ℂ)‖ < rexp (-m) := by
    rwa [norm_disc_meridianPoint, Real.exp_neg, inv_lt_inv₀ h0 (exp_pos m)]
  have h2 : meridianPoint T p ξ = tubePoint T (phase ξ : ℂ) ((‖ξ‖⁻¹ : ℝ) * (p : ℂ)) :=
    apply_eq_tubePoint _ _
  rw [h2, cutMap_tubePoint hm G _ h1,
    ← unitPoint_smul (mul_pos (exp_pos m) (inv_pos.2 h0)) (-(rexp (-m) * ξ), (p : ℂ))]
  congr 2
  refine Prod.ext ?_ ?_
  · rw [coe_phase (norm_pos_iff.1 h0)]
    simp only [Prod.smul_fst, Complex.real_smul]
    have h3 : (rexp m : ℂ) * rexp (-m) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    push_cast at h3 ⊢
    linear_combination (ξ / ‖ξ‖) * h3
  · simp only [Prod.smul_snd, Complex.real_smul]
    push_cast
    ring

/-- The two tori: one about the knot and one about its meridian. -/
def cutTori (T : Knot.Tube K) (m : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {y | ∃ p ξ, (‖ξ‖ = rexp m ∨ ‖ξ + 1‖ = rexp (-m)) ∧ meridianPoint T p ξ = y}

/-- The part of the plane between the circles. -/
def cutPlane (m : ℝ) : Set ℂ := {ξ | 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < rexp m ∧ rexp (-m) < ‖ξ + 1‖}

/-- A point off the two tori lies near the knot, near the meridian, in the tube between them, or off
the tube. -/
theorem exists_of_notMem_cutTori {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ cutTori T m) : (∃ (a : Circle) (w : ℂ), ‖w‖ < rexp (-m) ∧ tubePoint T a w = y) ∨
      (∃ p ξ, ‖ξ + 1‖ < rexp (-m) ∧ meridianPoint T p ξ = y) ∨
      (∃ p, ∃ ξ ∈ cutPlane m, meridianPoint T p ξ = y) ∨ y ∉ T 0 '' (univ ×ˢ ball 0 2) := by
  by_cases h : y ∈ T 0 '' (univ ×ˢ ball 0 2)
  swap
  · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := h
  rcases lt_or_ge ‖w‖ (rexp (-m)) with h1 | h1
  · exact Or.inl ⟨Circle.exp t, w, h1, (apply_eq_tubePoint t w).symm⟩
  have h0 : 0 < ‖w‖ := (exp_pos _).trans_le h1
  rw [apply_eq_meridianPoint T t (norm_pos_iff.1 h0)] at hy ⊢
  set ξ : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * (Circle.exp t : ℂ)
  have h2 : ‖ξ‖ = ‖w‖⁻¹ := norm_disc_meridianPoint (Circle.exp t) w
  have h3 : 1 / 2 < ‖ξ‖ := by
    rw [h2, one_div]
    exact inv_strictAnti₀ h0 (mem_ball_zero_iff.1 hw)
  have h4 : ‖ξ‖ ≤ rexp m := by
    rw [h2, inv_le_comm₀ h0 (exp_pos m), ← Real.exp_neg]
    exact h1
  rcases lt_trichotomy ‖ξ + 1‖ (rexp (-m)) with h5 | h5 | h5
  · exact Or.inr (Or.inl ⟨_, ξ, h5, rfl⟩)
  · exact absurd ⟨_, ξ, Or.inr h5, rfl⟩ hy
  · exact Or.inr (Or.inr (Or.inl ⟨_, ξ, ⟨h3, h4.lt_of_ne fun h => hy ⟨_, ξ, Or.inl h, rfl⟩, h5⟩,
      rfl⟩))

/-- The points near the meridian lie in the shell of the tube. -/
theorem IsPlaneMap.norm_mem_Ioo_of_lt (h : IsPlaneMap m δ G) {ξ : ℂ} (hξ : ‖ξ + 1‖ ≤ rexp (-m)) :
    ‖ξ‖ ∈ Ioo (1 / 2) (rexp m) := by
  have h1 : ‖ξ + 1‖ ≤ rexp (-m) + δ := by linarith [h.delta_pos]
  exact ⟨h.half_lt_norm h1 (hξ.trans_lt (Real.exp_lt_exp.2 (by linarith [h.pos]))),
    (h.norm_lt_of_norm_add_one_le h1).trans (by linarith [h.delta_pos])⟩

/-- The map near the meridian. -/
theorem cutMap_of_norm_add_one_lt (h : IsPlaneMap m δ G) (p : Circle) {ξ : ℂ}
    (hξ : ‖ξ + 1‖ < rexp (-m)) : cutMap T m G (meridianPoint T p ξ) =
      .inl (unitPoint (-(rexp m * (ξ + 1)), p)) := by
  obtain ⟨h1, h2⟩ := h.norm_mem_Ioo_of_lt hξ.le
  rw [cutMap_meridianPoint G p h1 h2.le, if_pos hξ]

/-- The map between the circles. -/
theorem cutMap_of_mem_cutPlane (G : ℂ → ℂ) (p : Circle) {ξ : ℂ} (hξ : ξ ∈ cutPlane m) :
    cutMap T m G (meridianPoint T p ξ) = .inr (closurePlanePoint T m p (G ξ)) := by
  rw [cutMap_meridianPoint G p hξ.1 hξ.2.1.le, if_neg hξ.2.2.not_gt]

/-- The points off the tube lie in the complement of its closure. -/
theorem mem_exteriorInterior_of_notMem {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) : y ∈ exteriorInterior T := by
  by_cases h : y ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    refine (apply_mem_exteriorInterior_iff T t w).2 (lt_of_not_ge fun hw => hy ?_)
    exact ⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
  · show 0 < levelFn T y
    rw [levelFn_of_notMem T h]
    exact one_pos

/-- Off the tube of radius `2` the map is the inclusion of the exterior. -/
theorem eventually_cutMap_eq (h : IsPlaneMap m δ G) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) :
    ∀ᶠ z in 𝓝 y, cutMap T m G z = .inr (outerPoint T z) := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (by norm_num : (1 / 2 : ℝ) < 1)
    (lt_add_of_pos_right (1 / 2) h.delta_pos))
  have hr0 : 0 < r := by linarith
  have h1 : y ∉ T 0 '' (univ ×ˢ closedBall 0 r⁻¹) := fun h1 => hy (image_mono
    (prod_mono_right (closedBall_subset_ball (by rwa [inv_lt_comm₀ hr0 two_pos, ← one_div]))) h1)
  filter_upwards [(T.isCompact_image_closedBall 0 r⁻¹).isClosed.isOpen_compl.mem_nhds h1] with z hz
  by_cases h2 : z ∈ T 0 '' (univ ×ˢ ball 0 2)
  swap
  · exact cutMap_of_notMem m G h2
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := h2
  have h3 : r⁻¹ < ‖w‖ := not_le.1 fun h3 => hz ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 h3⟩, rfl⟩
  have h0 : 0 < ‖w‖ := (inv_pos.2 hr0).trans h3
  rw [apply_eq_meridianPoint T t (norm_pos_iff.1 h0)]
  set ξ : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * (Circle.exp t : ℂ)
  have h2 : ‖ξ‖ = ‖w‖⁻¹ := norm_disc_meridianPoint (Circle.exp t) w
  have h4 : 1 / 2 < ‖ξ‖ := by
    rw [h2, one_div]
    exact inv_strictAnti₀ h0 (mem_ball_zero_iff.1 hw)
  have h5 : ‖ξ‖ < min 1 (1 / 2 + δ) := by
    rw [h2]
    exact (inv_lt_of_inv_lt₀ hr0 h3).trans hr'
  obtain ⟨h6, h7⟩ := lt_min_iff.1 h5
  have h8 : ¬‖ξ + 1‖ < rexp (-m) := fun h8 => by
    have h9 := h.exp_neg_le_norm h4.le h7.le h6.le
    rw [h.eq_add_one ξ (by linarith [h.delta_pos])] at h9
    exact h8.not_ge h9
  rw [cutMap_meridianPoint G _ h4 (h6.le.trans (Real.one_le_exp h.pos.le)), if_neg h8,
    outerPoint_meridianPoint h.pos.ne' _ h4 h6, h.eq_planePoint ξ h4.le h7.le]

end FurtherProofs.SingularDetection
