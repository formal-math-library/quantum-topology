/-
Lifts to the plane of the holomorphic polygons of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.GraphPolygons
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# Polygons of a thin triple in the plane

A holomorphic disc of the torus with its right side on the lower circle, its lower left side on the
thin circle of height `h` and its upper left side on the thin circle or the upper one lifts to the
plane.  The lift is real on the right, on the graph over the thin circle on the lower left and on
this graph or on one upright line on the upper left.

## Main results

* `FurtherProofs.NeckTriangles.thinHeight_facts`: the signs of the height.
* `FurtherProofs.NeckTriangles.exists_lift_thin`: the lift.
* `FurtherProofs.NeckTriangles.eq_of_thinTriple_upper`: discs on the upper circle and one of the
  others are constant.
-/

open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis FloerAnalysis.Stab
  FloerAnalysis.OneHandle AngleTorus

open scoped Real Manifold

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- The height has the signs of the cosine. -/
theorem thinHeight_facts (x : ℝ) : (0 < Real.cos x → 0 < thinHeight x) ∧
    (Real.cos x < 0 → thinHeight x < 0) ∧ (thinHeight x = 0 ↔ Real.cos x = 0) := by
  refine ⟨fun h => thinHeight_eq x ▸ profile_pos h, fun h => ?_, ?_⟩
  · have := profile_pos (neg_pos.2 h)
    rw [profile_neg] at this
    rw [thinHeight_eq]
    linarith
  · rw [thinHeight, lensHeight_eq_zero_iff, Real.sin_add_pi_div_two]

/-- A point of the lower left quarter of the circle by its angle. -/
theorem exists_circlePt_of_im_nonpos {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hre : (z : ℂ).re ≤ 0) (him : (z : ℂ).im ≤ 0) : ∃ t ∈ Icc π (3 * π / 2), z = circlePt t := by
  obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
  refine ⟨t, ⟨?_, ht.2⟩, rfl⟩
  by_contra! hlt
  rw [im_circlePt] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := t) (by linarith [ht.1, Real.pi_pos]) hlt]

/-- A point of the upper left quarter of the circle by its angle. -/
theorem exists_circlePt_of_im_nonneg {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hre : (z : ℂ).re ≤ 0) (him : 0 ≤ (z : ℂ).im) : ∃ t ∈ Icc (π / 2) π, z = circlePt t := by
  obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
  refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
  by_contra! hlt
  rw [im_circlePt] at him
  have := Real.sin_pos_of_pos_of_lt_pi (x := t - π) (by linarith) (by linarith [ht.2])
  rw [Real.sin_sub_pi] at this
  linarith

variable {h a : ℝ} {e : C(closedBall (0 : ℂ) 1, AngleTorus)}

/-- Along an arc on the thin circle the height of a lift over the graph is constant. -/
theorem lift_sub_graph_eq {v : C(closedBall (0 : ℂ) 1, ℂ)} (hv : ∀ z, proj (v z) = e z) {t₀ t₁ : ℝ}
    (hmem : ∀ r ∈ Icc t₀ t₁, e (circlePt r) ∈ range (thinLower h)) {t t' : ℝ} (ht : t ∈ Icc t₀ t₁)
    (ht' : t' ∈ Icc t₀ t₁) :
    (v (circlePt t)).im - h * thinHeight (v (circlePt t)).re =
      (v (circlePt t')).im - h * thinHeight (v (circlePt t')).re := by
  refine TorusDisk.apply_circlePt_eq ⟨fun w => (v w).im - h * thinHeight (v w).re,
    (continuous_im.comp v.continuous).sub (continuous_const.mul
      (contDiff_thinHeight.continuous.comp (continuous_re.comp v.continuous)))⟩ (c := 1)
    (fun r hr => ?_) ht ht'
  obtain ⟨u, hu⟩ := hmem r hr
  rw [← hv] at hu
  obtain rfl : u = Circle.exp (v (circlePt r)).re := congrArg Prod.fst hu
  rw [thinLower_exp, proj_ofReal_add] at hu
  have h2 := congrArg Prod.snd hu
  show Circle.exp ((v (circlePt r)).im - h * thinHeight (v (circlePt r)).re) = 1
  rw [Circle.exp_sub]
  exact div_eq_one.2 h2.symm

/-- Along an arc on the upper circle the abscissa of a lift is constant. -/
theorem lift_re_eq {v : C(closedBall (0 : ℂ) 1, ℂ)} (hv : ∀ z, proj (v z) = e z) {t₀ t₁ : ℝ}
    (hmem : ∀ r ∈ Icc t₀ t₁, e (circlePt r) ∈ range torusUpper) {t t' : ℝ} (ht : t ∈ Icc t₀ t₁)
    (ht' : t' ∈ Icc t₀ t₁) : (v (circlePt t)).re = (v (circlePt t')).re := by
  refine TorusDisk.apply_circlePt_eq ⟨fun w => (v w).re, by fun_prop⟩ (c := 1) (fun r hr => ?_) ht
    ht'
  obtain ⟨u, hu⟩ := hmem r hr
  exact (congrArg Prod.fst (hu.trans (hv _).symm)).symm

/-- **The lift of a polygon of the thin triple.** -/
theorem exists_lift_thin (ha : Real.cos a = 0)
    (hx : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → e z = proj a)
    (hA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → e z ∈ range torusLower)
    (hB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 →
      e z ∈ range (thinLower h))
    (hup : (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
      e z ∈ range (thinLower h)) ∨
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
        e z ∈ range torusUpper)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z) :
    ∃ v : C(closedBall (0 : ℂ) 1, ℂ), (∀ z, proj (v z) = e z) ∧ diskExtension v (-I) = a ∧
      IsGraphPolygon (fun x => h * thinHeight x) (diskExtension v) := by
  have hπ := Real.pi_pos
  set zm := circlePt (-(π / 2)) with hzm
  have hm : (zm : ℂ) = -I := coe_circlePt_neg_pi_div_two
  obtain ⟨v, hv0, hv⟩ := TorusDisk.exists_lift e zm a (hx zm hm).symm
  have hFv : ∀ z : closedBall (0 : ℂ) 1, diskExtension v z = v z := fun z =>
    PlaneModel.diskExtension_of_mem v z.2
  have hFm : diskExtension v (-I) = a := by rw [← hm, hFv, hv0]
  have hcos : ∀ t ∈ Icc (π / 2) (3 * π / 2), (circlePt t : ℂ).re ≤ 0 := fun t ht => by
    rw [re_circlePt]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have hlow : ∀ t ∈ Icc π (3 * π / 2),
      (v (circlePt t)).im - h * thinHeight (v (circlePt t)).re = 0 := fun t ht => by
    refine (lift_sub_graph_eq (h := h) hv (t₀ := π) (t₁ := 3 * π / 2) (fun r hr => hB _
      (norm_circlePt r) (hcos r ⟨by linarith [hr.1], hr.2⟩) ?_) ht ⟨by linarith, le_rfl⟩).trans ?_
    · rw [im_circlePt, show r = r - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.2]) (by linarith [hr.1])
    · rw [TorusDisk.circlePt_three_pi_div_two, ← hzm]
      simp [hv0, (thinHeight_facts a).2.2.2 ha]
  have hsin : ∀ r ∈ Icc (π / 2) π, 0 ≤ (circlePt r : ℂ).im := fun r hr => by
    rw [im_circlePt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) hr.2
  have hlift : ∀ z : ℂ, ∀ hz : ‖z‖ = 1, diskExtension v z = v ⟨z, by simp [hz]⟩ := fun z hz =>
    hFv ⟨z, by simp [hz]⟩
  refine ⟨v, hv, hFm, PlaneModel.continuousOn_diskExtension v,
    fun z hz => (differentiableAt_lift hv hz (hol z hz)).differentiableWithinAt,
    fun z hz hre => ?_, fun z hz hre him => ?_, ?_⟩
  · rw [hlift z hz]
    obtain ⟨t, ht, he⟩ := exists_circlePt_of_re_nonneg (z := ⟨z, by simp [hz]⟩) hz hre
    rw [he]
    refine (TorusDisk.apply_circlePt_eq ⟨fun w => (v w).im, by fun_prop⟩ (c := 1)
      (t₀ := -(π / 2)) (t₁ := π / 2) (fun r hr => ?_) ht ⟨le_rfl, by linarith⟩).trans
      (by simp [← hzm, hv0])
    obtain ⟨u, hu⟩ := hA (circlePt r) (norm_circlePt r)
      (by rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hr)
    exact (congrArg Prod.snd (hu.trans (hv _).symm)).symm
  · rw [hlift z hz]
    obtain ⟨t, ht, he⟩ := exists_circlePt_of_im_nonpos (z := ⟨z, by simp [hz]⟩) hz hre him
    rw [he]
    exact sub_eq_zero.1 (hlow t ht)
  · refine hup.imp (fun hup z hz hre him => ?_) fun hup z hz hre him => ?_
    · rw [hlift z hz]
      obtain ⟨t, ht, he⟩ := exists_circlePt_of_im_nonneg (z := ⟨z, by simp [hz]⟩) hz hre him
      rw [he]
      refine sub_eq_zero.1 ((lift_sub_graph_eq (h := h) hv (t₀ := π / 2) (t₁ := π) (fun r hr =>
        hup _ (norm_circlePt r) (hcos r ⟨hr.1, by linarith [hr.2]⟩) (hsin r hr)) ht (t' := π)
          ⟨by linarith, le_rfl⟩).trans (hlow π ⟨le_rfl, by linarith⟩))
    · rw [hlift z hz]
      obtain ⟨t, ht, he⟩ := exists_circlePt_of_im_nonneg (z := ⟨z, by simp [hz]⟩) hz hre him
      rw [he, ← coe_circlePt_pi_div_two, hFv]
      exact lift_re_eq hv (t₀ := π / 2) (t₁ := π) (fun r hr => hup (circlePt r) (norm_circlePt r)
        (hcos r ⟨hr.1, by linarith [hr.2]⟩) (hsin r hr)) ht ⟨le_rfl, by linarith⟩

/-- **A holomorphic disc on a thin circle and the upper one is constant.**  For `h = 0` the first
one is the lower circle. -/
theorem eq_of_thin_of_upper {x y : AngleTorus}
    (he : IsWhitneyDisk (range (thinLower h)) (range torusUpper) x y e)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z)
    (z w : closedBall (0 : ℂ) 1) : e z = e w := by
  have hπ := Real.pi_pos
  set zm := circlePt (-(π / 2)) with hzm
  have hm : (zm : ℂ) = -I := coe_circlePt_neg_pi_div_two
  obtain ⟨t, ht⟩ := he.2.2.1 zm (by simp [hm]) (by simp [hm])
  obtain ⟨u, hu⟩ := he.2.2.2 zm (by simp [hm]) (by simp [hm])
  have ht1 : Circle.exp 0 = t := Circle.exp_zero.trans (congrArg Prod.fst (hu.trans ht.symm))
  obtain ⟨v, hv0, hv⟩ := TorusDisk.exists_lift e zm
    (((0 : ℝ) : ℂ) + ((h * thinHeight 0 : ℝ) : ℂ) * I) (by rw [← thinLower_exp, ht1, ht])
  have hFv : ∀ z : closedBall (0 : ℂ) 1, diskExtension v z = v z := fun z =>
    PlaneModel.diskExtension_of_mem v z.2
  rw [← hv, ← hv, ← hFv, ← hFv]
  refine congrArg proj (eq_of_graph_of_re_eq (s := fun x => h * thinHeight x) (c := 0)
    (PlaneModel.continuousOn_diskExtension v)
    (fun z hz => (differentiableAt_lift hv hz (hol z hz)).differentiableWithinAt)
    (fun z hz hre => ?_) (fun z hz hre => ?_) z.2 w.2)
  · obtain ⟨r, hr, he'⟩ := exists_circlePt_of_re_nonneg (z := ⟨z, by simp [hz]⟩) hz hre
    have h2 := lift_sub_graph_eq (h := h) hv (t₀ := -(π / 2)) (t₁ := π / 2) (fun r hr =>
      he.2.2.1 _ (norm_circlePt r) (by rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hr)) hr
      ⟨le_rfl, by linarith⟩
    rw [← he', ← hzm, hv0, ← hFv] at h2
    exact sub_eq_zero.1 (h2.trans (by simp))
  · obtain ⟨r, hr, he'⟩ := exists_circlePt_of_re_nonpos (z := ⟨z, by simp [hz]⟩) hz hre
    have h2 := lift_re_eq hv (t₀ := π / 2) (t₁ := 3 * π / 2) (fun r hr => he.2.2.2 _
      (norm_circlePt r) (by
        rw [re_circlePt]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hr.1 (by linarith [hr.2]))) hr
      ⟨by linarith, le_rfl⟩
    rw [← he', TorusDisk.circlePt_three_pi_div_two, ← hzm, hv0, ← hFv] at h2
    exact h2.trans (by simp)

/-- **The holomorphic discs on the upper circle of a thin triple and one of the others are
constant.** -/
theorem eq_of_thinTriple_upper {i : Fin 3} (hi : i < 2) {x y : AngleTorus}
    (he : IsWhitneyDisk (range (thinTriple h i)) (range (thinTriple h 2)) x y e)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z)
    (z w : closedBall (0 : ℂ) 1) : e z = e w := by
  obtain ⟨r, hr⟩ : ∃ r, thinTriple h i = thinLower r := by
    fin_cases i
    · exact ⟨0, funext fun t => by simp [thinTriple, thinLower, torusLower]⟩
    · exact ⟨h, rfl⟩
    · exact absurd hi (by decide)
  exact eq_of_thin_of_upper (h := r) (hr ▸ he) hol z w

end FurtherProofs.NeckTriangles

end
