/-
The capped surface closes a bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedDomain
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.CapTuples
import Canon.Lemmas.FurtherProofs.BorderedRigid.Closing
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.CollarChart

/-!
# The capped surface closes a diagram

The collar in the surface of a diagram capped by another one is the circle of radius `1/2` at the
puncture.  For the diagram with the chart shrunk to half the radius it is inside the disc of radius
`1/2` of the first chart, so outside this disc the capped surface has the conformal structure of
the diagram, which is a side of the collar.

## Main definitions

* `FurtherProofs.BorderedRigid.halved`: the diagram with the smaller chart.

## Main results

* `FurtherProofs.BorderedRigid.isClosing`: the capped surface closes the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FurtherProofs.BorderedNice
open FloerTheory.BorderedPairing
open FloerTheory.BorderedUniqueness.Nice (shift_of_notMem)

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The diagram with the chart at the puncture shrunk to half its radius. -/
abbrev halved (H : AnalyticBorderedDiagram Z) : AnalyticBorderedDiagram Z :=
  H.withBeta (r := 1 / 2) (by norm_num) H.beta
    ⟨fun j => ⟨(H.circle_spec.1 j).1, (H.circle_spec.1 j).2.mono_right (by
      rw [← H.shrunkChart_source (r := 1 / 2) (by norm_num)]
      exact fun x hx => hx.1.1)⟩, H.circle_spec.2.2.1⟩ H.transverse H.connected.2

variable (C : AnalyticBorderedDiagram Z.reverse) (H : AnalyticBorderedDiagram Z)

/-- The smaller chart covers the disc of radius `1/2`. -/
theorem halved_source : (halved H).endChart.source = H.endChart.symm '' ball 0 (1 / 2) :=
  H.shrunkChart_source (r := 1 / 2) (by norm_num)

/-- Polar coordinates in the smaller chart. -/
theorem halved_polar (t θ : ℝ) :
    (halved H).endChart.symm ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      H.endChart.symm (((t / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  (H.shrunkChart_symm_apply (by norm_num) _).trans (congrArg H.endChart.symm (by push_cast; ring))

/-- The collar is in the closure of the side of the diagram. -/
theorem collar_mem_closure_outer (u : Circle) : collar C H u ∈ closure (outer C H) := by
  have hb := halfCircle_spec H u
  have hn := norm_half u
  have h : Tendsto (fun r : ℝ => right C H (H.endChart.symm ((r : ℂ) * u))) (𝓝[>] (1 / 2))
      (𝓝 (collar C H u)) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * u) (𝓝[>] (1 / 2)) (𝓝 ((u : ℂ) / 2)) :=
      ((show Continuous fun r : ℝ => (r : ℂ) * u by fun_prop).tendsto' _ _ (by
        push_cast; ring)).mono_left nhdsWithin_le_nhds
    have h2 := ((right C H).continuousAt (mem_piece' C H hb.2.2)).tendsto.comp
      (H.endChart.symm.continuousAt (mem_endChart_target H (by rw [hn]; norm_num))).tendsto
    exact h2.comp h1
  refine mem_closure_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
  have hr' : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1])]
  refine ⟨_, ?_, rfl⟩
  rintro ⟨z, hz, he⟩
  rw [mem_closedBall_zero_iff] at hz
  rw [H.endChart.symm.injOn (mem_endChart_target H (by linarith))
    (mem_endChart_target H (by rw [hr']; exact hr.2)) he, hr'] at hz
  linarith [hr.1]

variable {C H}

/-- The collar meets the arcs at their ends. -/
theorem exists_collarEnd_eq {u : Circle} (hu : collar C H u ∈ circleSet (lowerCircle C H)) :
    ∃ q, collarEnd C H q = collar C H u := by
  obtain ⟨hsrc, hval, hb⟩ := halfCircle_spec H u
  have hn := norm_half u
  have h0 : ((u : ℂ) / 2) ≠ 0 := div_ne_zero (Circle.coe_ne_zero u) two_ne_zero
  rcases (right_mem_lower_iff C H hb).1 hu with (h | h) | h
  · exact absurd (hval.symm.trans ((congrArg H.endChart h).trans H.endChart_spec.2.1)) h0
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact absurd (hs ▸ hsrc) (alpha_notMem H i s)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases (H.arc_rays i _ (mem_ball_zero_iff.2 (by rw [hn]; norm_num))).1 hi with h | ⟨q, -, hq⟩
    · exact absurd h h0
    · refine ⟨q, congrArg (collar C H) (Subtype.ext ?_)⟩
      rw [hn] at hq
      rw [Circle.coe_exp]
      push_cast at hq
      linear_combination -2 * hq

/-- Outside its chart at the puncture the diagram is a piece of the capped surface. -/
theorem sideMap_of_notMem {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) {x : H.Surface}
    (hx : x ∉ H.endChart.source) : sideMap C H hρ x = right C H x := by
  rw [sideMap_apply, shift_of_notMem H hρ.1 (notMem_disc H hx (ball_subset_ball hρ.2.le))]

/-- The β-circles go to the upper circles. -/
theorem sideMap_mem_upper_iff {γ : Fin C.genus → Circle → Capped C H} (hγ : IsCapSystem C H γ)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) {x : H.Surface} (hx : x ≠ H.puncture) :
    sideMap C H hρ x ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (betaFamily C H j) ↔ x ∈ H.betaSet := by
  constructor
  · rintro (hu | hu)
    · exact absurd ((sideMap C H hρ).map_source hx) (disjoint_left.1 hγ.disjoint_outer hu)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hu
      have hb := beta_notMem H j t
      exact mem_iUnion.2 ⟨j, t, (sideMap C H hρ).injOn (fun h : H.beta j t = _ =>
        hb (h ▸ H.endChart_spec.1)) hx ((sideMap_of_notMem hρ hb).trans ht)⟩
  · intro hu
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hu
    exact .inr (mem_iUnion.2 ⟨j, t, (sideMap_of_notMem hρ (beta_notMem H j t)).symm⟩)

/-- The crossings of the capped surface are those of the diagram, the ends of the arcs on the
collar and crossings away from the side of the diagram. -/
theorem crossing_cases {γ : Fin C.genus → Circle → Capped C H} (hγ : IsCapSystem C H γ)
    {p : Capped C H} (hL : p ∈ circleSet (lowerCircle C H))
    (hU : p ∈ (⋃ l, range (γ l)) ∪ ⋃ j, range (betaFamily C H j)) :
    (∃ a ∈ H.alphaSet ∩ H.betaSet, right C H a = p) ∨ p ∈ range (collarEnd C H) ∨
      p ∉ closure (outer C H) := by
  rcases hU with hU | hU
  · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hU
    obtain ⟨l₀, hl₀, hl⟩ := hγ.exists_collar
    by_cases h : l = l₀
    · subst h
      rw [hl₀] at hL ⊢
      exact .inr (.inl (exists_collarEnd_eq hL))
    · exact .inr (.inr fun hc => hl l h t (closure_outer_subset C H hc))
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hU
    exact .inl ⟨H.beta j t, ⟨(right_mem_lower_iff C H (notMem_disc H (beta_notMem H j t)
      (ball_subset_ball (by norm_num)))).1 hL, mem_iUnion.2 ⟨j, t, rfl⟩⟩, rfl⟩

/-- The ends of the arcs are different points of the collar. -/
theorem collarEnd_injective : Injective (collarEnd C H) := fun q q' h => by
  refine Strips.Adjunction.injective_exp_angle H ?_
  have h1 := (isSmoothEmbedding_collar C H).isEmbedding.injective h
  simpa [Circle.coe_exp] using congrArg (fun u : Circle => (u : ℂ)) h1

/-- **The capped surface closes the diagram.** -/
theorem isClosing {γ : Fin C.genus → Circle → Capped C (halved H)} {d : ℕ}
    (hγ : IsCapSystem C (halved H) γ) {P : CurvePair (Capped C (halved H)) d}
    (h0 : P.union false = circleSet (lowerCircle C (halved H)))
    (h1 : P.union true = (⋃ l, range (γ l)) ∪ ⋃ j, range (betaFamily C (halved H) j)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    IsClosing H (sideMap C (halved H) hρ) (right C (halved H)) P (collarEnd C (halved H)) := by
  have hdisc : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∉ (halved H).endChart.source :=
    fun x hx h => hx (halved_source H ▸ h)
  have hhalf : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2),
      x ∉ (halved H).endChart.symm '' ball 0 (1 / 2) := fun x hx =>
    notMem_disc (halved H) (hdisc x hx) (ball_subset_ball (by norm_num))
  have hne : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ≠ H.puncture := fun x hx h =>
    hx (h ▸ puncture_mem H (by norm_num))
  have hpiece := isPieceOf_right C (halved H)
  exact
  { piece :=
    { mem_source := fun x hx => mem_piece' C (halved H) (hhalf x hx)
      mem_lower := fun x hx => h0 ▸ right_mem_lower_iff C (halved H) (hhalf x hx)
      mem_upper := fun x hx => by
        have h := sideMap_mem_upper_iff hγ hρ (hne x hx)
        rw [sideMap_of_notMem hρ (hdisc x hx)] at h
        exact h1 ▸ h
      holomorphic := hpiece.holomorphic
      holomorphic_symm := hpiece.holomorphic_symm }
    eq_piece := fun x hx => sideMap_of_notMem hρ (hdisc x hx)
    source_eq := rfl
    mem_lower := fun x hx => h0 ▸ sideMap_mem_lower_iff C (halved H) hρ hx
    mem_upper := fun x hx => h1 ▸ sideMap_mem_upper_iff hγ hρ hx
    closure_target := (closure_outer_subset C (halved H)).trans (union_subset_union_right _
      (h1 ▸ hγ.range_collar_subset.trans subset_union_left))
    injective := collarEnd_injective
    notMem_target := fun q => collar_notMem_outer C (halved H) _
    crossing_cases := fun p hp => crossing_cases hγ (h0 ▸ hp.1) (h1 ▸ hp.2)
    exists_chart := fun q => by
      obtain ⟨Ψ, hΨ, hax, ⟨t, ht, θ, hθ, hs⟩, h2, h3, t', ht', θ', hθ', hs'⟩ :=
        exists_collar_chart hρ hγ q
      refine ⟨Ψ, hΨ, h0 ▸ h1 ▸ hax, ⟨t / 2, ⟨half_pos ht.1, by linarith [ht.2]⟩, θ, hθ, ?_⟩, h2, h3,
        t' / 2, ⟨half_pos ht'.1, by linarith [ht'.2]⟩, θ', hθ', ?_⟩
      · exact halved_polar H t θ ▸ hs
      · exact halved_polar H t' θ' ▸ hs' }

end FurtherProofs.BorderedRigid

end
