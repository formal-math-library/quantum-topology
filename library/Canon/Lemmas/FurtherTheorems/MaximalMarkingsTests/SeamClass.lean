/-
The class of the closed seam of a chart in which two arcs run below the holes.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Turns
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.LowerHalf
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The class of the closed seam

A map of the standard pair of pants closes up the segment between the lowest points of the holes
to a loop.  Its class is known when the chart has two arcs in the lower half which reach the two
ends from a common point: the lower half is contractible, so the coordinates of the torus lift
to the line there.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.torusClass_of_arcs`
-/

open Set Function Surface.Planar BordismPresentation.OneHoledTorus

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- Two real functions with the same angles on a preconnected set have the same differences. -/
theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {F A : X → ℝ} (hF : ContinuousOn F s) (hA : ContinuousOn A s)
    (h : ∀ z ∈ s, Circle.exp (F z) = Circle.exp (A z)) {z w : X} (hz : z ∈ s) (hw : w ∈ s) :
    F z - F w = A z - A w := by
  have h1 : ∀ z ∈ s, Circle.exp (F z - A z) = 1 := fun z hz => by
    rw [Circle.exp_sub, h z hz, div_self']
  have := Circle.isCoveringMap_exp.constOn_of_comp hs (hF.sub hA)
    (fun a ha b hb => (h1 a ha).trans (h1 b hb).symm) hz hw
  rw [Pi.sub_apply, Pi.sub_apply] at this
  linarith

/-- The segment between the lowest points of the holes lies in the lower half. -/
theorem segment_subset_lowerHalf : segment ℝ leftPoint rightPoint ⊆ lowerHalf := fun z hz => by
  refine ⟨seamSegment_subset hz, ?_⟩
  show z.im ≤ 0
  rw [(mem_seamSegment.1 hz).1]
  norm_num

/-- The coordinates of a loop along the closed seam turn as they do between the ends of the
seam. -/
theorem exists_degree_seam {φ : ℂ → Body} (hφ : ContinuousOn φ (holedDisc 2 pantsHoles))
    (he : φ leftPoint = φ rightPoint) {γ : C(Circle, Body)} (hγ : Injective γ)
    (hr : range γ = φ '' segment ℝ leftPoint rightPoint) :
    ∃ d : ℤ, ∀ (c : C(Body, Circle)) (F : C(lowerHalf, ℝ)), (∀ z, Circle.exp (F z) = c (φ z)) →
      F ⟨rightPoint, segment_subset_lowerHalf rightPoint_mem⟩ -
        F ⟨leftPoint, segment_subset_lowerHalf leftPoint_mem⟩ =
          d * Circle.degree (c.comp γ) * (2 * Real.pi) := by
  have hγe : Topology.IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have hg : ∀ t : unitInterval, AffineMap.lineMap leftPoint rightPoint (t : ℝ) ∈
      segment ℝ leftPoint rightPoint := fun t => by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ t.2
  let g : C(unitInterval, lowerHalf) :=
    ⟨fun t => ⟨AffineMap.lineMap leftPoint rightPoint (t : ℝ), segment_subset_lowerHalf (hg t)⟩,
      by fun_prop⟩
  have hg0 : g 0 = ⟨leftPoint, segment_subset_lowerHalf leftPoint_mem⟩ := Subtype.ext (by simp [g])
  have hg1 : g 1 = ⟨rightPoint, segment_subset_lowerHalf rightPoint_mem⟩ :=
    Subtype.ext (by simp [g])
  have hmem : ∀ t, φ (g t) ∈ range γ := fun t => hr ▸ mem_image_of_mem φ (hg t)
  let P : C(unitInterval, Circle) := ⟨fun t => hγe.toHomeomorph.symm ⟨φ (g t), hmem t⟩,
    hγe.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (hφ.comp_continuous
      (continuous_subtype_val.comp g.continuous) fun t => (g t).2.1) _)⟩
  have hP : ∀ t, γ (P t) = φ (g t) := fun t =>
    congrArg Subtype.val (hγe.toHomeomorph.apply_symm_apply ⟨φ (g t), hmem t⟩)
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Θ, hΘ⟩ := Bruschlinsky.isNull_of_contractibleSpace P
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Θ 1 = Θ 0 + d * (2 * Real.pi) := Circle.exp_eq_exp.1 (by
    rw [← hΘ, ← hΘ]
    refine hγ ?_
    rw [hP, hP, hg0, hg1]
    exact he.symm)
  refine ⟨d, fun c F hF => ?_⟩
  obtain ⟨L, hL⟩ := Circle.exists_lift (c.comp γ)
  have key := sub_eq_sub_of_exp_eq (s := univ) (F := fun t => F (g t)) (A := fun t => L (Θ t))
    isPreconnected_univ (by fun_prop) (by fun_prop) (fun t _ => by
      rw [hF, hL, ← hΘ]
      exact congrArg c (hP t).symm) (mem_univ 1) (mem_univ 0)
  simp only [hg0, hg1, hd] at key
  rw [key, Circle.lift_add_int_mul L.continuous hL]
  ring

/-- The angle of a point of the upper half circle is the arccosine of its real part. -/
theorem exp_arccos_re {q : Circle} (h : 0 ≤ (q : ℂ).im) :
    Circle.exp (Real.arccos (q : ℂ).re) = q := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_circle_re_le q)
  refine Subtype.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos h1 h2]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arccos,
      show 1 - (q : ℂ).re ^ 2 = (q : ℂ).im ^ 2 by linear_combination - (circle_re_im q),
      Real.sqrt_sq h]

/-- The angle of a point of the lower half circle is minus the arccosine of its real part. -/
theorem exp_neg_arccos_re {q : Circle} (h : (q : ℂ).im ≤ 0) :
    Circle.exp (-Real.arccos (q : ℂ).re) = q := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_circle_re_le q)
  refine Subtype.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos h1 h2]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos,
      show 1 - (q : ℂ).re ^ 2 = (-(q : ℂ).im) ^ 2 by linear_combination - (circle_re_im q),
      Real.sqrt_sq (by linarith), neg_neg]

/-- **The class of the closed seam.**  Two arcs in the lower half run from a common point with first
coordinate `1` to the two ends of the seam.  The first coordinate stays in the lower half circle
along one of them, in the upper one along the other, and the second coordinate stays in the upper
half circle.  Then the closed seam runs once along the first circle. -/
theorem torusClass_of_arcs {φ : ℂ → Body} (hφ : ContinuousOn φ (holedDisc 2 pantsHoles))
    {s₁ s₂ : Set ℂ} (h₁ : s₁ ⊆ lowerHalf) (h₂ : s₂ ⊆ lowerHalf) (hc₁ : IsPreconnected s₁)
    (hc₂ : IsPreconnected s₂) (hu₁ : ∀ z ∈ s₁, (φ z : ℂ × ℂ).1.im ≤ 0)
    (hu₂ : ∀ z ∈ s₂, 0 ≤ (φ z : ℂ × ℂ).1.im) (hw : ∀ z ∈ s₁ ∪ s₂, 0 ≤ (φ z : ℂ × ℂ).2.im)
    {z₀ q₁ q₂ : ℂ} (hz₁ : z₀ ∈ s₁) (hz₂ : z₀ ∈ s₂) (hz₀ : (φ z₀ : ℂ × ℂ).1 = 1) (hq₁ : q₁ ∈ s₁)
    (hq₂ : q₂ ∈ s₂) (he₁ : φ q₁ = basePoint) (he₂ : φ q₂ = basePoint)
    (hl₁ : q₁ = leftPoint ∨ q₁ = rightPoint) (hl₂ : q₂ = leftPoint ∨ q₂ = rightPoint)
    {γ : C(Circle, Body)} (hγ : Injective γ)
    (hr : range γ = φ '' segment ℝ leftPoint rightPoint) :
    torusClass γ = ![1, 0] ∨ torusClass γ = ![-1, 0] := by
  let f : C(lowerHalf, Body) := ⟨fun z => φ z, hφ.comp_continuous continuous_subtype_val
    fun z => z.2.1⟩
  let w : C(Body, Circle) := ContinuousMap.snd.comp inclusion
  obtain ⟨U, hU⟩ := Bruschlinsky.isNull_of_contractibleSpace (firstCoord.comp f)
  obtain ⟨W, hW⟩ := Bruschlinsky.isNull_of_contractibleSpace (w.comp f)
  have hpre : ∀ s ⊆ lowerHalf, IsPreconnected s →
      IsPreconnected (Subtype.val ⁻¹' s : Set lowerHalf) :=
    fun s hs hc => Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hs])
  let z₀' : lowerHalf := ⟨z₀, h₁ hz₁⟩
  let q₁' : lowerHalf := ⟨q₁, h₁ hq₁⟩
  let q₂' : lowerHalf := ⟨q₂, h₂ hq₂⟩
  have hb : (firstCoord basePoint : ℂ).re = -1 := rfl
  have h0 : (firstCoord (f z₀') : ℂ).re = 1 := congrArg Complex.re hz₀
  have hU₁ : U q₁' - U z₀' = -Real.pi := by
    rw [sub_eq_sub_of_exp_eq (hpre s₁ h₁ hc₁) (F := U)
      (A := fun z => -Real.arccos (firstCoord (f z) : ℂ).re) (by fun_prop) (by fun_prop)
      (fun z hz => (hU z).symm.trans (exp_neg_arccos_re (hu₁ z hz)).symm) (z := q₁') (w := z₀')
      hq₁ hz₁, h0, show f q₁' = basePoint from he₁, hb, Real.arccos_one, Real.arccos_neg_one]
    ring
  have hU₂ : U q₂' - U z₀' = Real.pi := by
    rw [sub_eq_sub_of_exp_eq (hpre s₂ h₂ hc₂) (F := U)
      (A := fun z => Real.arccos (firstCoord (f z) : ℂ).re) (by fun_prop) (by fun_prop)
      (fun z hz => (hU z).symm.trans (exp_arccos_re (hu₂ z hz)).symm) (z := q₂') (w := z₀')
      hq₂ hz₂, h0, show f q₂' = basePoint from he₂, hb, Real.arccos_one, Real.arccos_neg_one]
    ring
  have hW₁ : W q₂' = W q₁' := by
    have e₁ := sub_eq_sub_of_exp_eq (hpre s₁ h₁ hc₁) (F := W)
      (A := fun z => Real.arccos (w (f z) : ℂ).re) (by fun_prop) (by fun_prop)
      (fun z hz => (hW z).symm.trans (exp_arccos_re (hw z (.inl hz))).symm) (z := q₁') (w := z₀')
      hq₁ hz₁
    have e₂ := sub_eq_sub_of_exp_eq (hpre s₂ h₂ hc₂) (F := W)
      (A := fun z => Real.arccos (w (f z) : ℂ).re) (by fun_prop) (by fun_prop)
      (fun z hz => (hW z).symm.trans (exp_arccos_re (hw z (.inr hz))).symm) (z := q₂') (w := z₀')
      hq₂ hz₂
    rw [show f q₁' = basePoint from he₁] at e₁
    rw [show f q₂' = basePoint from he₂] at e₂
    linarith
  have hpi := Real.pi_pos
  -- the two arcs end at different ends of the seam
  have key : ∀ e : ℤ, e = 1 ∨ e = -1 → φ leftPoint = φ rightPoint →
      U ⟨rightPoint, segment_subset_lowerHalf rightPoint_mem⟩ -
        U ⟨leftPoint, segment_subset_lowerHalf leftPoint_mem⟩ = e * (2 * Real.pi) →
      W ⟨rightPoint, segment_subset_lowerHalf rightPoint_mem⟩ =
        W ⟨leftPoint, segment_subset_lowerHalf leftPoint_mem⟩ →
      torusClass γ = ![1, 0] ∨ torusClass γ = ![-1, 0] := by
    intro e he hends hUe hWe
    obtain ⟨d, hd⟩ := exists_degree_seam hφ hends hγ hr
    have a1 := hd firstCoord U fun z => (hU z).symm
    have a2 := hd w W fun z => (hW z).symm
    rw [hUe] at a1
    rw [hWe, sub_self] at a2
    have b1 : d * torusClass γ 0 = e := by
      have : (e : ℝ) = d * Circle.degree (firstCoord.comp γ) :=
        mul_right_cancel₀ (by positivity) a1
      exact_mod_cast this.symm
    have b2 : d * torusClass γ 1 = 0 := by
      have : (d : ℝ) * Circle.degree (w.comp γ) = 0 :=
        (mul_eq_zero.1 a2.symm).resolve_right (by positivity)
      exact_mod_cast this
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at b1
      rcases he with rfl | rfl <;> simp at b1
    have c1 : torusClass γ 0 = 1 ∨ torusClass γ 0 = -1 := by
      refine Int.isUnit_iff.1 (isUnit_of_dvd_unit (Dvd.intro_left d b1) (Int.isUnit_iff.2 he))
    have c2 : torusClass γ 1 = 0 := (mul_eq_zero.1 b2).resolve_left hd0
    rcases c1 with c1 | c1
    · exact .inl (by ext i; fin_cases i; exacts [c1, c2])
    · exact .inr (by ext i; fin_cases i; exacts [c1, c2])
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
  · exact absurd (hU₁.symm.trans hU₂) (by linarith)
  · exact key 1 (.inl rfl) (he₁.trans he₂.symm) (by push_cast; linarith) hW₁
  · exact key (-1) (.inr rfl) (he₂.trans he₁.symm) (by push_cast; linarith) hW₁.symm
  · exact absurd (hU₁.symm.trans hU₂) (by linarith)

end FurtherTheorems.MaximalMarkings.OneHoledTorus
