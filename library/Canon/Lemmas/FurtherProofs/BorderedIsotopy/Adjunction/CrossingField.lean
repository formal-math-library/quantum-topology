/-
Fields that cross the curves of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists

/-!
# Crossing fields

A continuous field that crosses all curves of a diagram and is the turn near the puncture becomes
an angular field after a change off the curves and off any closed set where it does not vanish.
There are two such fields that leave the α-curves to the same sides and the β-circles to opposite
ones: the second one is made for the circles run through backwards.

## Main definitions

* `BorderedFloer.Isotopy.IsCrossingField`: these fields.
* `BorderedFloer.Isotopy.reversed`: the β-circles run through backwards.

## Main results

* `BorderedFloer.Isotopy.IsCrossingField.exists_isAngularField`: the angular field.
* `BorderedFloer.Isotopy.exists_opposite_fields`: the two fields.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField
  BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A continuous field that crosses all curves and is the turn by `f` near the puncture. -/
structure IsCrossingField (f : ℂ → ℝ) (V : H.Surface → ℂ) : Prop where
  /-- The field is continuous. -/
  continuous : IsContinuousField V
  /-- It crosses the α-curves off the puncture. -/
  cross_alpha : ∀ i s, alphaCurve H i s ≠ H.puncture →
    (conj (velocity (alphaCurve H i) s) * V (alphaCurve H i s)).im ≠ 0
  /-- It crosses the β-circles. -/
  cross_beta : ∀ j s, (conj (velocity (H.beta j) s) * V (H.beta j s)).im ≠ 0
  /-- Near the puncture it is the turn. -/
  near_puncture : ∀ a ∈ H.endChart.source, ‖H.endChart a‖ ≤ 1 / 8 →
    component V H.endChart a = spin f (H.endChart a) * H.endChart a

variable {H}

/-- **Angular fields from crossing fields.** -/
theorem IsCrossingField.exists_isAngularField {f : ℂ → ℝ} {V : H.Surface → ℂ}
    (h : IsCrossingField H f V) (hf : IsEndProfile H f) {K : Set H.Surface} (hK : IsClosed K)
    (h0 : ∀ a ∈ K, V a ≠ 0) : ∃ V', IsAngularField H V' ∧ ∀ a ∈ K, V' a ≠ 0 := by
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨hDs, hDc, hDn⟩ := closedDisc_spec H (r := 1 / 16) (by norm_num)
  set O : Set H.Surface :=
    (H.endChart.source ∩ H.endChart ⁻¹' Metric.ball 0 (1 / 8)) ∪ {p | V p ≠ 0}
  have hOo : IsOpen O := by
    refine (H.endChart.isOpen_inter_preimage Metric.isOpen_ball).union
      (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    filter_upwards [((h.continuous _ hm).continuousAt ((chartAt ℂ p).open_source.mem_nhds
      (mem_chart_source ℂ p))).eventually_ne (show component V (chartAt ℂ p) p ≠ 0 by
        rwa [component_chartAt]),
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q hq hqs
    exact fun h => hq ((component_eq_zero_iff hm V hqs).2 h)
  set F : Set H.Surface := H.alphaSet ∪ H.betaSet ∪
    H.endChart.symm '' Metric.closedBall (0 : ℂ) (1 / 16) ∪ K
  have hF : IsClosed F :=
    (((isClosed_alphaSet H).union (isClosed_betaSet H)).union hDc).union hK
  have hFO : F ⊆ O := by
    rintro p (((hp | hp) | hp) | hp)
    · rcases eq_or_ne p H.puncture with rfl | hne
      · exact Or.inl ⟨hsrc, by simp [hctr]⟩
      obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hp hne
      exact Or.inr fun h' => h.cross_alpha i s hne (by rw [h', mul_zero, Complex.zero_im])
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr fun h' => h.cross_beta j s (by rw [h', mul_zero, Complex.zero_im])
    · exact Or.inl ⟨hDs hp, mem_ball_zero_iff.2
        (lt_of_le_of_lt ((hDn p (hDs hp)).1 hp) (by norm_num))⟩
    · exact Or.inr (h0 p hp)
  have hfin : {p ∈ O | V p = 0}.Finite := by
    refine (finite_singleton H.puncture).subset ?_
    rintro p ⟨hpO | hpO, hp0⟩
    · have h' := h.near_puncture p hpO.1 (mem_ball_zero_iff.1 hpO.2).le
      rw [show component V H.endChart p = 0 by simp [component, hp0]] at h'
      have hz : H.endChart p = 0 := (mul_eq_zero.1 h'.symm).resolve_left fun e => by
        simpa [e] using norm_spin (f := f) (H.endChart p)
      exact H.endChart.injOn hpO.1 hsrc (hz.trans hctr.symm)
    · exact absurd hp0 hpO
  obtain ⟨V', hV'c, hV'0, hev⟩ := exists_finite_zeros h.continuous hF hOo hFO hfin
  have hcross : ∀ i s, alphaCurve H i s ≠ H.puncture →
      (conj (velocity (alphaCurve H i) s) * V' (alphaCurve H i s)).im ≠ 0 := fun i s hs => by
    rw [hev.self_of_nhdsSet _ (Or.inl (Or.inl (Or.inl ?_)))]
    · exact h.cross_alpha i s hs
    · rcases i with i | i
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩))
      · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self s⟩)
  refine ⟨V', ⟨hV'c, hV'0, fun j s => ?_, fun i s => hcross (.inl i) s fun e => ?_,
    fun i s hs => hcross (.inr i) s fun e => ?_, 1 / 16, by norm_num, f, hf, fun p hp hr => ?_⟩,
    fun a ha => by rw [hev.self_of_nhdsSet a (Or.inr ha)]; exact h0 a ha⟩
  · rw [hev.self_of_nhdsSet _
      (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨j, mem_range_self s⟩))))]
    exact h.cross_beta j s
  · exact disjoint_left.1 (H.circle_spec.2.1 i).2 (mem_range_self s)
      (show H.alpha i s ∈ H.endChart.source from (show H.alpha i s = H.puncture from e) ▸ hsrc)
  · exact hs ((H.arc_spec.1 i).1.injective ((show H.arc i s = H.puncture from e).trans
      (H.arc_spec.1 i).2.1.symm))
  · rw [component, hev.self_of_nhdsSet p (Or.inl (Or.inr ((hDn p hp).2 hr.le))), ← component,
      h.near_puncture p hp (hr.le.trans (by norm_num))]

/-- The velocity of a circle run through backwards. -/
theorem velocity_comp_inv {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (γ : Circle → S)
    (s : Circle) : velocity (fun t => γ t⁻¹) s = -velocity γ s⁻¹ := by
  have h := deriv_comp_neg (fun θ : ℝ => chartAt ℂ (γ s⁻¹) (γ (s⁻¹ * Circle.exp θ))) 0
  rw [neg_zero] at h
  rw [velocity, velocity, ← h]
  congr 1
  funext θ
  rw [mul_inv, Circle.exp_neg]

variable (H)

/-- The diagram with the β-circles run through backwards. -/
@[reducible] def reversed : AnalyticBorderedDiagram Z :=
  have hr : ∀ j, range (fun s => H.beta j s⁻¹) = range (H.beta j) := fun j =>
    (Equiv.inv Circle).surjective.range_comp (H.beta j)
  { H with
    beta := fun j s => H.beta j s⁻¹
    circle_spec := by
      simp only [hr]
      refine ⟨fun j => ⟨?_, (H.circle_spec.1 j).2⟩, H.circle_spec.2⟩
      have hj := (H.circle_spec.1 j).1
      refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) (a := fun s => H.beta j s⁻¹)
        contMDiff_id (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl)
        (hj.isEmbedding.injective.comp inv_injective) ?_ fun s => ?_
      · simp only [← Circle.exp_neg]
        exact hj.contMDiff.comp (contMDiff_circleExp.comp contDiff_neg.contMDiff)
      · exact (velocity_comp_inv (H.beta j) s).trans_ne
          (neg_ne_zero.2 (velocity_ne_zero hj _))
    transverse := by
      simp only [velocity_comp_inv, mul_neg, Complex.neg_im, neg_ne_zero]
      exact ⟨fun i j s t h => H.transverse.1 i j s t⁻¹ h,
        fun i j s t h => H.transverse.2 i j s t⁻¹ h⟩
    connected := by
      simp only [hr]
      exact H.connected }

/-- **Two crossing fields** on the same sides of the α-curves and on opposite sides of the
β-circles. -/
theorem exists_opposite_fields : ∃ (f : ℂ → ℝ) (V W : H.Surface → ℂ), IsEndProfile H f ∧
    IsCrossingField H f V ∧ IsCrossingField H f W ∧
    (∀ i s, alphaCurve H i s ≠ H.puncture →
      0 < (conj (velocity (alphaCurve H i) s) * V (alphaCurve H i s)).im *
        (conj (velocity (alphaCurve H i) s) * W (alphaCurve H i s)).im) ∧
    ∀ j s, (conj (velocity (H.beta j) s) * V (H.beta j s)).im *
      (conj (velocity (H.beta j) s) * W (H.beta j s)).im < 0 := by
  obtain ⟨f, hf⟩ := exists_isEndProfile H
  obtain ⟨σ, hσ0, hσ⟩ := exists_arc_side H hf
  set τ : Fin H.alphaCount ⊕ Fin (2 * k) → ℝ := Sum.elim (fun _ => 1) σ
  have hτ : ∀ i, τ i ≠ 0 := by rintro (i | i) <;> simp [τ, hσ0]
  have hend : ∀ i s, alphaCurve H i s ≠ H.puncture → alphaCurve H i s ∈ H.endChart.source →
      0 < τ i * (conj (component (fun _ => velocity (alphaCurve H i) s) H.endChart
        (alphaCurve H i s)) *
        (spin f (H.endChart (alphaCurve H i s)) * H.endChart (alphaCurve H i s))).im := by
    intro i s hs hsrc
    rcases i with i | i
    · exact absurd hsrc (disjoint_left.1 (H.circle_spec.2.1 i).2 (mem_range_self s))
    · exact hσ i s (fun h1 => hs (h1 ▸ (H.arc_spec.1 i).2.1)) hsrc
  obtain ⟨V, hVc, hVα, hVβ, hV⟩ := exists_sideField H hf hτ hend
  obtain ⟨W, hWc, hWα, hWβ, hW⟩ := exists_sideField (reversed H)
    (f := f) ⟨hf.continuousOn, hf.abs_le, hf.ray⟩ (τ := τ) hτ hend
  have hWβ' : ∀ j s, (conj (velocity (H.beta j) s) * W (H.beta j s)).im < 0 := fun j s => by
    have h : 0 < (conj (velocity (fun t => H.beta j t⁻¹) s⁻¹) * W (H.beta j s⁻¹⁻¹)).im := hWβ j s⁻¹
    rw [velocity_comp_inv, inv_inv, map_neg, neg_mul, Complex.neg_im] at h
    linarith
  have hne : ∀ {a b : ℝ}, 0 < a * b → b ≠ 0 := fun h => right_ne_zero_of_mul h.ne'
  refine ⟨f, V, W, hf, ⟨hVc, fun i s hs => hne (hVα i s hs), fun j s => (hVβ j s).ne', hV⟩,
    ⟨hWc, fun i s hs => hne (hWα i s hs), fun j s => (hWβ' j s).ne, hW⟩, fun i s hs => ?_,
    fun j s => mul_neg_of_pos_of_neg (hVβ j s) (hWβ' j s)⟩
  have h1 := mul_pos (hVα i s hs) (hWα i s hs)
  rw [mul_mul_mul_comm] at h1
  exact pos_of_mul_pos_right h1 (mul_self_nonneg _)

end BorderedFloer.Isotopy
