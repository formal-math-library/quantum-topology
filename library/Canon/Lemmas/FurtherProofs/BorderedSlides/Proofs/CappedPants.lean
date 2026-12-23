/-
The inside of the pants of a slide of an α-circle on the capped surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.CarriedDisc
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.FurtherProofs.BorderedGlue.RightSystems
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Based
import Canon.Lemmas.FurtherProofs.BorderedSlides.RoundPants

/-!
# Pants on the capped surface

The pants of a slide of an α-circle over another one are read on the capped surface.  Their inside
is off the lower circles, and next to the circles of the two holes it ends only at them.

## Main results

* `FurtherProofs.BorderedSlides.exists_isDisc_right`: the pants on the capped surface.
* `FurtherProofs.BorderedSlides.disjoint_cappedPants`: their inside is off the lower circles.
* `FurtherProofs.BorderedSlides.eventually_frontier_cappedPants`: where it ends.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.HS (PantsShape roundCircle roundForm)
open FloerTheory.BorderedUniqueness.Lower
open FurtherProofs.BorderedGlue FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  {H : AnalyticBorderedDiagram Z} {ψ : ℂ → H.Surface} {O : Set ℂ} {p : PantsShape}

/-- Pants off the closed chart are a disc of the capped surface. -/
theorem exists_isDisc_right (hψ : BP.IsDisc ψ O) (hpO : p.pants ⊆ O)
    (hav : Disjoint (ψ '' p.pants) (closure H.endChart.source)) :
    ∃ O', BP.IsDisc (right C H ∘ ψ) O' ∧ p.pants ⊆ O' ∧ O' ⊆ O ∧
      ∀ z ∈ O', ψ z ∉ closure H.endChart.source := by
  have hψ' : BP.IsDisc ψ (O ∩ ψ ⁻¹' (closure H.endChart.source)ᶜ) :=
    hψ.mono (hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen
      isClosed_closure.isOpen_compl) inter_subset_left
  obtain ⟨he, he'⟩ := mdifferentiableOn_right C H
  exact ⟨_, isDisc_comp hψ' he he' fun z hz => mem_source_of_notMem_closure C H hz.2,
    fun z hz => ⟨hpO hz, Set.disjoint_left.1 hav (mem_image_of_mem ψ hz)⟩, inter_subset_left,
    fun z hz => hz.2⟩

/-- Off the closed chart the diagram is on its side of the capped surface. -/
theorem right_mem_outer {y : H.Surface} (hy : y ∉ closure H.endChart.source) :
    right C H y ∈ outer C H :=
  ⟨y, notMem_disc H (fun h => hy (subset_closure h)) (closedBall_subset_ball (by norm_num)), rfl⟩

/-- The base segment is in the chart. -/
theorem right_ne_segPoint {y : H.Surface} (hy : y ∉ closure H.endChart.source) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) : right C H y ≠ segPoint C H ρ := fun e => by
  have hn : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ.1])]
    exact hρ.2
  exact hy ((right C H).injOn (mem_source_of_notMem_closure C H hy)
    (outside_subset_source C H (symm_real_notMem H hρ)) e ▸
      subset_closure (H.endChart.map_target (mem_endChart_target H hn)))

variable (hψ : BP.IsDisc ψ O) (hpO : p.pants ⊆ O) {i j : Fin H.alphaCount}
  (hold : ψ '' roundCircle p.oldLeft p.oldRight = range (H.alpha i))
  (hkept : ψ '' roundCircle p.keptLeft p.keptRight = range (H.alpha j))
  (hav : Disjoint (ψ '' p.pants) (closure H.endChart.source ∪ ⋃ l, range (H.arc l)))
include hψ hpO hold hkept hav

/-- The inside of the pants is off the lower circles. -/
theorem disjoint_cappedPants
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (ψ '' p.pants) (range (H.alpha l))) :
    Disjoint ((right C H ∘ ψ) '' openPants p) (circleSet (lowerCircle C H)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ h
  have hzp := openPants_subset p hz
  have hcl : ψ z ∉ closure H.endChart.source := fun h =>
    Set.disjoint_left.1 hav (mem_image_of_mem ψ hzp) (.inl h)
  have hrim : ∀ {a b : ℝ} {s : Set H.Surface}, ψ '' roundCircle a b = s →
      roundCircle a b ⊆ p.pants → roundForm a b z ≠ 0 → ψ z ∉ s := by
    rintro a b _ rfl hab hne ⟨w, hw, e⟩
    exact hne (hψ.injOn (hpO (hab hw)) (hpO hzp) e ▸ hw)
  rcases (right_mem_lower_iff C H (notMem_disc H (fun h => hcl (subset_closure h))
    (ball_subset_ball (by norm_num)))).1 h with (h | h) | h
  · exact hcl (subset_closure (mem_singleton_iff.1 h ▸ H.endChart_spec.1))
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    by_cases hai : a = i
    · exact hrim hold (fun w hw => (mem_pants_of_mem_old hw).1) hz.2.1.ne' (hai ▸ ha)
    by_cases haj : a = j
    · exact hrim hkept (fun w hw => (mem_pants_of_mem_kept hw).1) hz.2.2.ne' (haj ▸ ha)
    exact Set.disjoint_left.1 (hdis a hai haj) (mem_image_of_mem ψ hzp) ha
  · exact Set.disjoint_left.1 hav (mem_image_of_mem ψ hzp) (.inr h)

/-- Near a point of the circles of the two holes the inside of the pants ends only at them. -/
theorem eventually_frontier_cappedPants {z : ℂ}
    (hz : z ∈ roundCircle p.oldLeft p.oldRight ∪ roundCircle p.keptLeft p.keptRight) :
    (right C H ∘ ψ) z ∈ closure ((right C H ∘ ψ) '' openPants p) ∧
      ∀ᶠ q in 𝓝 ((right C H ∘ ψ) z), q ∈ frontier ((right C H ∘ ψ) '' openPants p) →
        q ∈ circleSet (lowerCircle C H) := by
  obtain ⟨O', hf, hpO', hO', -⟩ := exists_isDisc_right C hψ hpO
    (hav.mono_right subset_union_left)
  have hzp : z ∈ p.pants ∧ roundForm p.outLeft p.outRight z < 0 :=
    hz.elim mem_pants_of_mem_old mem_pants_of_mem_kept
  have hcont : ContinuousOn (right C H ∘ ψ) O' := hf.contMDiffOn.continuousOn
  refine ⟨(hcont.continuousAt
    (hf.isOpen.mem_nhds (hpO' hzp.1))).continuousWithinAt.mem_closure_image
      (subset_closure_openPants p hz), ?_⟩
  have hc : Continuous (roundForm p.outLeft p.outRight) := by unfold HS.roundForm; fun_prop
  have hQ : IsOpen ((right C H ∘ ψ) '' openPants p) :=
    hf.isOpen_image (isOpen_openPants p) ((openPants_subset p).trans hpO')
  have hK : IsClosed ((right C H ∘ ψ) '' p.pants) :=
    (p.isCompact_pants.image_of_continuousOn (hcont.mono hpO')).isClosed
  filter_upwards [(hf.isOpen_image (hf.isOpen.inter (isOpen_lt hc continuous_const))
    inter_subset_left).mem_nhds ⟨z, ⟨hpO' hzp.1, hzp.2⟩, rfl⟩]
  rintro _ ⟨v, ⟨hvO, hv⟩, rfl⟩ hvf
  rw [hQ.frontier_eq] at hvf
  obtain ⟨v', hv', e⟩ := closure_minimal (image_mono (openPants_subset p)) hK hvf.1
  obtain rfl := hf.injOn (hpO' hv') hvO e
  have hmem : ∀ {a : Fin H.alphaCount}, ψ v' ∈ range (H.alpha a) →
      (right C H ∘ ψ) v' ∈ circleSet (lowerCircle C H) := fun {a} ⟨u, hu⟩ =>
    mem_iUnion.2 ⟨.inl (.inr a), u, congrArg (right C H) hu⟩
  rcases hv'.2.1.eq_or_lt with h₁ | h₁
  · exact hmem (hold.subset ⟨v', h₁.symm, rfl⟩)
  rcases hv'.2.2.eq_or_lt with h₂ | h₂
  · exact hmem (hkept.subset ⟨v', h₂.symm, rfl⟩)
  exact absurd ⟨v', ⟨hv, h₁, h₂⟩, rfl⟩ hvf.2

end FurtherProofs.BorderedSlides

end
