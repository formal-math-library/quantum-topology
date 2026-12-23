/-
The circles at right angles to the meridian of the once-punctured torus.
-/
import Canon.Lemmas.FurtherTheory.SeamSystem.Seams
import Canon.Lemmas.Surface.PuncturedTorusMeridian

/-!
# The torus cut along two circles at right angles to its meridian

The circles at right angles to the meridian of the once-punctured torus at the angles `0` and `π`,
the first of them through the puncture, cross the meridian and cut the pair of pants that is left
of the torus into two hexagons.  The statements need no definition of seams.

## Main statements

* `FurtherTheory.TorusTwist.exists_crossing`: the crossings.
* `FurtherTheory.TorusTwist.exists_hexagons`: the pair of pants.
* `FurtherTheory.TorusTwist.raised_meridian`: loops round the meridian that do not meet it again.
-/

open Set Topology

noncomputable section

namespace FurtherTheory.TorusTwist

open Surface (puncturedTorus)

/-- The point of the circle at twice the angle of slope `r`. -/
def slopePoint (r : ℝ) : Circle :=
  Circle.ofConjDivSelf (1 - r * Complex.I) fun h => by simpa using congrArg Complex.re h

/-- The slope of half the angle of a point of the circle. -/
def slope (z : Circle) : ℝ := (z : ℂ).im / (1 + (z : ℂ).re)

theorem coe_slopePoint (r : ℝ) :
    (slopePoint r : ℂ) = (1 + r * Complex.I) / (1 - r * Complex.I) := by
  simp [slopePoint, Circle.ofConjDivSelf]

theorem continuous_slopePoint : Continuous slopePoint := by
  refine continuous_induced_rng.2 ((Continuous.div (by fun_prop) (by fun_prop) fun r h => ?_).congr
    fun r => (coe_slopePoint r).symm)
  simpa using congrArg Complex.re h

theorem slopePoint_re_im (r : ℝ) : (slopePoint r : ℂ).re = (1 - r ^ 2) / (1 + r ^ 2) ∧
    (slopePoint r : ℂ).im = 2 * r / (1 + r ^ 2) := by
  have h0 : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  rw [coe_slopePoint]
  constructor
  · simp [Complex.div_re, Complex.normSq_apply]
    field_simp
    ring
  · simp [Complex.div_im, Complex.normSq_apply]
    field_simp
    ring

theorem one_add_re_ne_zero {z : Circle} (hz : z ≠ Circle.exp Real.pi) : 1 + (z : ℂ).re ≠ 0 := by
  intro h
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  have hre : (z : ℂ).re = -1 := by linarith
  have him : (z : ℂ).im = 0 := by
    rw [hre] at h1
    exact mul_self_eq_zero.1 (by linarith)
  exact hz (Circle.ext (Complex.ext (by simp [hre]) (by simp [him])))

theorem slope_slopePoint (r : ℝ) : slope (slopePoint r) = r := by
  obtain ⟨h1, h2⟩ := slopePoint_re_im r
  have h0 : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  rw [slope, h1, h2]
  field_simp
  ring

theorem slopePoint_slope {z : Circle} (hz : z ≠ Circle.exp Real.pi) : slopePoint (slope z) = z := by
  have h0 := one_add_re_ne_zero hz
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  obtain ⟨h2, h3⟩ := slopePoint_re_im (slope z)
  have h4 : 1 + slope z ^ 2 = 2 / (1 + (z : ℂ).re) := by
    rw [slope]
    field_simp
    linear_combination h1
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [h2, h4, show 1 - slope z ^ 2 = 2 - (1 + slope z ^ 2) by ring, h4]
    field_simp
    ring
  · rw [h3, h4, slope]
    field_simp

theorem slopePoint_ne (r : ℝ) : slopePoint r ≠ Circle.exp Real.pi := by
  intro h
  have h1 := (slopePoint_re_im r).1
  rw [h] at h1
  have h0 : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  simp [-one_div, eq_div_iff h0] at h1
  linarith

/-- **The torus without the meridian** is the plane without `0` and `1`, in polar coordinates. -/
theorem exists_meridianCompl_homeomorph :
    ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ Surface.meridianCompl, ∀ u : ({0, 1}ᶜ : Set ℂ),
      (((e u : puncturedTorus) : Circle × Circle).1 : ℂ) = u / (‖(u : ℂ)‖ : ℝ) := by
  have hne : ∀ u : ({0, 1}ᶜ : Set ℂ), (u : ℂ) ≠ 0 ∧ (u : ℂ) ≠ 1 := fun u => by
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using u.2
  let dir : ({0, 1}ᶜ : Set ℂ) → Circle := fun u =>
    ⟨(u : ℂ) / (‖(u : ℂ)‖ : ℝ), mem_sphere_zero_iff_norm.2 (by simp [(hne u).1])⟩
  let f : ({0, 1}ᶜ : Set ℂ) → Circle × Circle := fun u =>
    (dir u, slopePoint (Real.log ‖(u : ℂ)‖))
  have hf1 : ∀ u, f u ≠ 1 := fun u h => by
    have h2 : Real.log ‖(u : ℂ)‖ = 0 := by
      rw [← slope_slopePoint (Real.log ‖(u : ℂ)‖), show slopePoint _ = 1 from congrArg Prod.snd h]
      simp [slope]
    have hn : ‖(u : ℂ)‖ = 1 := by
      rw [← Real.exp_log (norm_pos_iff.2 (hne u).1), h2, Real.exp_zero]
    refine (hne u).2 ?_
    have hd := congrArg (fun w : Circle × Circle => (w.1 : ℂ)) h
    simpa [f, dir, hn] using hd
  let g : Surface.meridianCompl → ℂ := fun w =>
    (w.1.1.1 : ℂ) * (Real.exp (slope w.1.1.2) : ℝ)
  have hgn : ∀ w, ‖g w‖ = Real.exp (slope w.1.1.2) := fun w => by
    simp [g, -Complex.ofReal_exp, abs_of_pos (Real.exp_pos _), Circle.norm_coe]
  have hg : ∀ w, g w ∈ ({0, 1}ᶜ : Set ℂ) := fun w => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => Real.exp_ne_zero (slope w.1.1.2) (by rw [← hgn, h, norm_zero]), fun h => ?_⟩
    have h0 : slope w.1.1.2 = 0 := (Real.exp_eq_one_iff _).1 (by rw [← hgn, h, norm_one])
    have h2 : w.1.1.2 = 1 := by
      rw [← slopePoint_slope w.2, h0]
      exact Circle.ext (by simp [slopePoint, Circle.ofConjDivSelf])
    have h1 : (w.1.1.1 : ℂ) = 1 := by
      have h' : (w.1.1.1 : ℂ) * (Real.exp (slope w.1.1.2) : ℝ) = 1 := h
      simpa only [h0, Real.exp_zero, Complex.ofReal_one, mul_one] using h'
    exact w.1.2 (Prod.ext (Circle.ext h1) h2)
  refine ⟨⟨⟨fun u => ⟨⟨f u, hf1 u⟩, slopePoint_ne _⟩, fun w => ⟨g w, hg w⟩, fun u => ?_,
    fun w => ?_⟩, ?_, ?_⟩, fun u => rfl⟩
  · refine Subtype.ext ?_
    have hn : ((‖(u : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simp [(hne u).1]
    simp only [g, f, dir]
    rw [slope_slopePoint, Real.exp_log (norm_pos_iff.2 (hne u).1), div_mul_cancel₀ _ hn]
  · refine Subtype.ext (Subtype.ext (Prod.ext (Circle.ext ?_) ?_))
    · show g w / (‖g w‖ : ℝ) = _
      rw [hgn]
      exact mul_div_cancel_right₀ _ (by exact_mod_cast (Real.exp_pos _).ne')
    · show slopePoint (Real.log ‖g w‖) = _
      rw [hgn, Real.log_exp, slopePoint_slope w.2]
  · have hn : ∀ u : ({0, 1}ᶜ : Set ℂ), (‖(u : ℂ)‖ : ℝ) ≠ 0 := fun u => norm_ne_zero_iff.2 (hne u).1
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact Continuous.subtype_mk (continuous_subtype_val.div
        (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun u =>
          Complex.ofReal_ne_zero.2 (hn u)) _
    · exact continuous_slopePoint.comp (continuous_subtype_val.norm.log hn)
  · refine Continuous.subtype_mk ?_ _
    have hs : Continuous fun w : Surface.meridianCompl => slope w.1.1.2 :=
      Continuous.div (by fun_prop) (by fun_prop) fun w => one_add_re_ne_zero w.2
    exact (by fun_prop : Continuous fun w : Surface.meridianCompl => (w.1.1.1 : ℂ)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hs))

variable {c : Unit → C(Circle, puncturedTorus)}
  (hmer : ∀ z, (c () z : Circle × Circle) = (z, Circle.exp Real.pi))

include hmer

theorem compl_meridian : (⋃ i, range (c i))ᶜ = Surface.meridianCompl := by
  ext w
  simp only [mem_compl_iff, mem_iUnion, mem_range, Surface.meridianCompl, mem_ofPred_eq]
  exact not_congr ⟨fun ⟨_, z, hz⟩ => hz ▸ congrArg Prod.snd (hmer z),
    fun h => ⟨(), w.1.1, Subtype.ext ((hmer _).trans (Prod.ext rfl h.symm))⟩⟩

/-- **The crossings**: the circles cross the meridian at its points with the angles `0` and `π`. -/
theorem exists_crossing {x : puncturedTorus} (hi : ((x : Circle × Circle).1 : ℂ).im = 0)
    (hx : x ∈ range (c ())) :
    ∃ φ : ℝ × ℝ → puncturedTorus, IsOpenEmbedding φ ∧ φ (0, 0) = x ∧
      φ ⁻¹' {w | ((w : Circle × Circle).1 : ℂ).im = 0} = {p | p.2 = 0} ∧
      φ ⁻¹' range (c ()) = {p | p.1 = 0} := by
  obtain ⟨z, rfl⟩ := hx
  have hz : (z : ℂ).im = 0 := by simpa [hmer] using hi
  obtain ⟨m, hm, hm0, hmp⟩ := SeamSystem.exists_planeChart hz
  let f : ℝ × ℝ → Circle × Circle := fun p => ((m p).1, Circle.exp (Real.pi + (m p).2))
  have hexp : ∀ {a b : ℝ}, |a| < 1 / 2 → b = -Real.pi ∨ |b| < 1 / 2 →
      Circle.exp (Real.pi + a) = Circle.exp (Real.pi + b) → a = b := by
    intro a b ha hb h
    have hpi := Real.pi_gt_three
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have hk' : a - b = k * (2 * Real.pi) := by linarith
    rw [abs_lt] at ha
    have h1 : (k : ℝ) < 1 := by
      rcases hb with rfl | hb
      · nlinarith
      · rw [abs_lt] at hb
        nlinarith
    have h2 : (-1 : ℝ) < k := by
      rcases hb with rfl | hb
      · nlinarith
      · rw [abs_lt] at hb
        nlinarith
    have h3 : k = 0 := by
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      omega
    rw [h3] at hk'
    simpa [sub_eq_zero] using hk'
  have hf1 : ∀ p, f p ≠ 1 := fun p h => by
    have h1 := hexp (hmp p).1 (Or.inl rfl) ((congrArg Prod.snd h).trans (by simp))
    have h2 := (hmp p).1
    rw [h1, abs_neg, abs_of_pos Real.pi_pos] at h2
    linarith [Real.pi_gt_three]
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ (fun p q h => ?_) ?_
    · exact (continuous_fst.comp hm.continuous).prodMk (Circle.exp.continuous.comp
        (continuous_const.add (continuous_snd.comp hm.continuous)))
    · obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
      exact hm.injective (Prod.ext h1 (hexp (hmp p).1 (Or.inr (hmp q).1) h2))
    · exact (IsOpenMap.id.prodMap (isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.addLeft Real.pi).isOpenMap)).comp hm.isOpenMap
  refine ⟨fun p => ⟨f p, hf1 p⟩, IsOpenEmbedding.of_comp _
    puncturedTorus.isOpen.isOpenEmbedding_subtypeVal hf, Subtype.ext ?_, ?_, ?_⟩
  · simp [f, hm0, hmer]
  · ext p
    exact (hmp p).2.2
  · ext p
    rw [mem_ofPred_eq, ← (hmp p).2.1]
    refine ⟨fun ⟨z', hz'⟩ => hexp (hmp p).1 (Or.inr (by norm_num)) ?_, fun h => ⟨(m p).1, ?_⟩⟩
    · have := congrArg (fun w : puncturedTorus => (w : Circle × Circle).2) hz'
      rw [add_zero]
      exact this.symm.trans (by rw [hmer])
    · exact Subtype.ext ((hmer _).trans (Prod.ext rfl (by simp [f, h])))

/-- **The pair of pants** that is left of the torus, with the circles as its real axis. -/
theorem exists_hexagons {y : puncturedTorus} (hy : y ∈ (⋃ i, range (c i))ᶜ) :
    ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ connectedComponentIn (⋃ i, range (c i))ᶜ y,
      ∀ z, (((e z : puncturedTorus) : Circle × Circle).1 : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
  rw [compl_meridian hmer] at hy ⊢
  obtain ⟨e, he⟩ := exists_meridianCompl_homeomorph
  have hpre : PreconnectedSpace ({0, 1}ᶜ : Set ℂ) := isPreconnected_iff_preconnectedSpace.1
    ((toFinite ({0, 1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
      (by simp)).isPreconnected
  have hp : IsPreconnected Surface.meridianCompl := isPreconnected_iff_preconnectedSpace.2
    (e.surjective.denseRange.preconnectedSpace e.continuous)
  rw [hp.connectedComponentIn hy]
  refine ⟨e, fun u => ?_⟩
  have hn : ‖(u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => u.2 (Or.inl h)
  rw [he, Complex.div_ofReal_im, div_eq_zero_iff, or_iff_left hn]

omit hmer in
/-- The heights `1 - re z` stay below half a turn, and vanish at the first point only. -/
theorem exp_pi_add {z : Circle} : Circle.exp (Real.pi + (1 - (z : ℂ).re)) ≠ 1 ∧
    (Circle.exp (Real.pi + (1 - (z : ℂ).re)) = Circle.exp Real.pi → z = 1) := by
  have h3 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h3
  have h4 : |(z : ℂ).re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  have h7 := Real.pi_gt_three
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have h8 : (n : ℝ) < 1 := by nlinarith
    have h9 : (0 : ℝ) < n := by nlinarith
    have h8' : n < 1 := by exact_mod_cast h8
    have h9' : 0 < n := by exact_mod_cast h9
    omega
  · rw [Circle.exp_add, mul_eq_left] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have h8 : (n : ℝ) < 1 := by nlinarith
    have h9 : (-1 : ℝ) < n := by nlinarith
    have h10 : n = 0 := by
      have h8' : n < 1 := by exact_mod_cast h8
      have h9' : -1 < n := by exact_mod_cast h9
      omega
    rw [h10, Int.cast_zero, zero_mul] at hn
    have h11 : (z : ℂ).re = 1 := by linarith
    rw [h11] at h3
    exact Circle.ext (Complex.ext (by simp [h11]) (by simpa using h3))

/-- **A loop raised above the meridian** except at its first point, once or several times round it,
starts on the circles and does not meet the meridian again. -/
theorem raised_meridian {k : ℕ} {a : C(Circle, puncturedTorus)}
    (ha : ∀ z, (a z : Circle × Circle) = (z ^ k, Circle.exp (Real.pi + (1 - (z : ℂ).re)))) :
    a 1 = c () 1 ∧ (((c () 1 : Circle × Circle).1 : ℂ).im = 0) ∧
      ∀ j, ∀ z ≠ 1, a z ∉ range (c j) := by
  refine ⟨Subtype.ext (by simp [ha, hmer]), by simp [hmer], ?_⟩
  rintro _ z hz ⟨w, hw⟩
  have h2 := congrArg (fun w : puncturedTorus => (w : Circle × Circle).2) hw
  simp only [ha, hmer] at h2
  exact hz (exp_pi_add.2 h2.symm)

omit hmer in
/-- Once round the meridian it meets the circles once more. -/
theorem existsUnique_raised_meridian {a : C(Circle, puncturedTorus)}
    (ha : ∀ z, (a z : Circle × Circle) = (z ^ 1, Circle.exp (Real.pi + (1 - (z : ℂ).re)))) :
    ∃! z, z ≠ 1 ∧ ((a z : Circle × Circle).1 : ℂ).im = 0 := by
  refine ⟨-1, ⟨fun h => ?_, by simp [ha]⟩, ?_⟩
  · have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  · rintro z ⟨hz, hi⟩
    rw [ha, pow_one] at hi
    have hi' : (z : ℂ).im = 0 := hi
    have h3 := Circle.normSq_coe z
    rw [Complex.normSq_apply, hi', mul_zero, add_zero, mul_self_eq_one_iff] at h3
    exact Circle.ext (Complex.ext (by simpa using h3.resolve_left fun h => hz (Circle.ext
      (Complex.ext (by simp [h]) (by simp [hi'])))) (by simp [hi']))

end FurtherTheory.TorusTwist
