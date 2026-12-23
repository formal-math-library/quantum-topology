/-
The multiplicities of straight triangles with the opposite orientation.
-/
import Canon.Lemmas.FurtherTheory.PositiveFraming.ReversedTriangle

/-!
# The multiplicities of reversed straight triangles

A reversed straight triangle covers the torus of two angles with the opposite orientation.  So its
multiplicity at a point off the three circles is minus the number of its inner points over it.

## Main results

* `FurtherNotions.ReversedLens.isTriangleMultiplicity_reversedClass`: the multiplicity.
-/

noncomputable section

open Complex Metric Set Filter
open scoped Topology
open HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

namespace FurtherNotions.ReversedLens

open FloerAnalysis StraightTriangle TorusTriangle TriangleModel PlaneTriangle ScaledTriangle

variable {A B C : Set AngleTorus} {x y z : AngleTorus} {p v w : ℂ}

/-- **The multiplicity of a reversed triangle** at a point off the three subsets is minus the number
of the points of the open triangle over it. -/
theorem isTriangleMultiplicity_reversedClass (h : IsStraightTriangle B A C x z y p w v)
    {q : AngleTorus} (hq : q ∉ A ∪ B ∪ C) (T : Finset ℂ)
    (hT : ∀ a : ℂ, a ∈ T ↔
      0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1 ∧ proj (framePoint p v w a) = q) :
    IsTriangleMultiplicity q h.reversedClass (-T.card) := by
  classical
  refine ⟨_, h.isWhitneyTriangle_reversed, rfl,
    (ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective (fun _ => rfl)
      _ _ _).2 ?_⟩
  have hinj : Function.Injective preimagePoint := fun a b h =>
    Complex.ext (congrArg Complex.im h) (neg_injective (congrArg Complex.re h))
  have hdisc : ∀ a ∈ T, ‖preimagePoint a‖ < 1 := by
    intro a ha
    obtain ⟨h1, h2, h3, -⟩ := (hT a).1 ha
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp [preimagePoint, abs_of_pos h1, abs_of_pos h2]
    linarith
  refine ⟨T.image preimagePoint, fun _ => -1, fun z hz => ?_, fun z₀ hz₀ => ?_, ?_⟩
  · have hmap : diskExtension triangleDisk z = triangleMap z := dif_pos hz
    constructor
    · rintro ⟨r, hr, k, hk⟩
      have hk' : proj (framePoint p v w (triangleMap z)) = q := by
        have := congrFun hr k
        rw [diskExtension_disk p v w hz, hmap] at this
        exact this.symm.trans hk
      obtain ⟨b1, b2, b3⟩ := triangleMap_bounds hz
      have c1 : 0 < (triangleMap z).re := b1.lt_of_ne fun e => hq (Or.inl (Or.inr (by
        rw [← hk', framePoint, ← e]
        simpa using h.first (triangleMap z).im)))
      have c2 : 0 < (triangleMap z).im := b2.lt_of_ne fun e => hq (Or.inl (Or.inl (by
        rw [← hk', framePoint, ← e]
        simpa using h.second (triangleMap z).re)))
      have c3 : (triangleMap z).re + (triangleMap z).im < 1 := b3.lt_of_ne fun e => hq (Or.inr (by
        have e' := h.third_swap (triangleMap z).im
        rw [← hk', framePoint, eq_sub_of_add_eq e]
        convert e' using 2
        push_cast
        ring))
      refine Finset.mem_image.2 ⟨_, (hT _).2 ⟨c1, c2, c3, hk'⟩, ?_⟩
      exact ((diskExtension_eq_iff c1 c2 c3 hz).1 hmap).symm
    · intro hzT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hzT
      obtain ⟨h1, h2, h3, h4⟩ := (hT a).1 ha
      refine ⟨_, rfl, 0, ?_⟩
      rw [diskExtension_disk p v w hz, (diskExtension_eq_iff h1 h2 h3 hz).2 rfl]
      exact h4
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz₀
    obtain ⟨h1, h2, h3, h4⟩ := (hT a).1 ha
    have hn := hdisc a ha
    have hzb : preimagePoint a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    have he : diskExtension triangleDisk (preimagePoint a) = a :=
      (diskExtension_eq_iff h1 h2 h3 hzb).2 rfl
    set L : ℂ →L[ℝ] ℂ := imCLM.smulRight v - reCLM.smulRight w with hL
    have hLd : HasFDerivAt (fun z => framePoint p v w (diskExtension triangleDisk z)) L
        (preimagePoint a) := by
      refine (L.hasFDerivAt.const_add p).congr_of_eventuallyEq ?_
      have o : IsOpen {z : ℂ | z.re < 0 ∧ 0 < z.im ∧ -z.re + z.im < 1} :=
        (isOpen_lt continuous_re continuous_const).inter
          ((isOpen_lt continuous_const continuous_im).inter
            (isOpen_lt (continuous_re.neg.add continuous_im) continuous_const))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn),
        o.mem_nhds (show preimagePoint a ∈ _ from ⟨by simp [preimagePoint, h2],
          by simp [preimagePoint, h1], by simp [preimagePoint]; linarith⟩)] with z hz hzo
      obtain ⟨g1, g2, g3⟩ := hzo
      rw [(diskExtension_eq_iff (w := -I * z) (by simpa using g2) (by simpa using g1)
        (by simp; linarith) (ball_subset_closedBall hz)).2 (by apply Complex.ext <;> simp)]
      simp [hL, framePoint]
      ring
    obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj q (framePoint p v w a)
      (h4.symm ▸ mem_chart_source ℂ q)
    have hcont : Tendsto (fun z => framePoint p v w (diskExtension triangleDisk z))
        (𝓝 (preimagePoint a)) (𝓝 (framePoint p v w a)) := by
      conv => arg 3; rw [← he]
      exact hLd.continuousAt
    refine ⟨hn, fun r hr => ?_, fun z => proj (framePoint p v w (diskExtension triangleDisk z)),
      L, by show proj _ = _; rw [he, h4], continuous_proj.continuousAt.comp hLd.continuousAt, ?_,
      (hLd.add_const c).congr_of_eventuallyEq ((hcont.eventually hc).mono fun z hz => hz),
      Or.inr rfl, ?_⟩
    · rw [diskExtension_disk p v w hzb] at hr
      refine ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩
      rw [← h4, ← he]
      exact congrFun hr 0
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with z hz
      exact ⟨_, (diskExtension_disk p v w (ball_subset_closedBall hz)).symm, 0, rfl⟩
    · rw [hL, det_frameLinear]
      have e : ((starRingEnd ℂ) v * w).im = -((starRingEnd ℂ) w * v).im := by
        simp
        ring
      rw [e]
      simpa using h.pos
  · rw [Finset.sum_const, Finset.card_image_of_injective _ hinj]
    simp

end FurtherNotions.ReversedLens
