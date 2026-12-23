/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.LargeDegree
import Canon.Lemmas.RiemannSurface.NormalForm

/-!
# Meromorphic functions with given orders

On a compact Riemann surface, connected or not, there is a meromorphic function with a given order
at one point and zeros of high order at finitely many others, which is zero on all other components.

## Main results

* `GromovWitten.exists_meromorphicOn_order_eq_of_pole`: the other poles are at one given point.
* `GromovWitten.exists_meromorphicOn_order_eq`
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold Topology

namespace GromovWitten

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A function that agrees near a point with a meromorphic one is meromorphic there. -/
theorem meromorphicAt_congr {F G : S → ℂ} {x : S} (h : F =ᶠ[𝓝 x] G)
    (hG : RiemannSurface.MeromorphicAt G x) : RiemannSurface.MeromorphicAt F x :=
  _root_.MeromorphicAt.congr hG (nhdsWithin_le_nhds
    (((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)).eventually h.symm))

/-- Functions that agree near a point have the same order there. -/
theorem order_congr_nhds {F G : S → ℂ} {x : S} (h : F =ᶠ[𝓝 x] G) :
    RiemannSurface.order F x = RiemannSurface.order G x :=
  meromorphicOrderAt_congr (nhdsWithin_le_nhds
    (((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)).eventually h))

/-- **Meromorphic functions with given orders and their poles at one point.**  Let `x` and `p` be
points of one component of a compact Riemann surface.  There is a meromorphic function with a given
order at `x` and zeros of high order at finitely many other points, which has no pole but `p` and
perhaps `x`, is holomorphic where it has no pole, and is zero on the other components. -/
theorem exists_meromorphicOn_order_eq_of_pole [CompactSpace S] {T : Set S} (hT : T.Finite) {x p : S}
    (hx : x ∉ T) (hp : p ∈ connectedComponent x) (hpx : p ≠ x) (hpT : p ∉ T) (r : ℤ) (m : ℕ) :
    ∃ F : S → ℂ, RiemannSurface.MeromorphicOn F univ ∧ RiemannSurface.order F x = r ∧
      (∀ y ∈ T, (m : ℤ) ≤ RiemannSurface.order F y) ∧ (∀ y ∉ connectedComponent x, F y = 0) ∧
      (∀ y, 0 ≤ RiemannSurface.order F y → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) ∧
      ∀ y, y ≠ p → y ≠ x → 0 ≤ RiemannSurface.order F y := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ S
  -- a divisor with many poles at `p`
  let E : S →₀ ℤ := Finsupp.single x (-r) - Finsupp.indicator hT.toFinset fun _ _ => (m : ℤ)
  let N : ℤ := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms S) + 1 - componentDegree x E
  let D := E + Finsupp.single p N
  have hD : componentDegree x D = componentDegree x E + N := by
    simp [D, componentDegree, hp]
  have hDx : D x = -r := by simp [D, E, hx, hpx]
  have hDy {y} (hy : y ≠ p) (hyx : y ≠ x) : D y = if y ∈ T then -(m : ℤ) else 0 := by
    by_cases h : y ∈ T <;> simp [D, E, h, hy.symm, hyx.symm]
  obtain ⟨f, hf, hfD, hfx⟩ := hasSharpSeries x D (by rw [hD, add_sub_cancel])
  obtain ⟨F, hFf, hF, hFd⟩ := hf.exists_eventuallyEq
  have hin {y} (hy : y ∈ connectedComponent x) : (connectedComponent x).indicator F =ᶠ[𝓝 y] F := by
    filter_upwards [isOpen_connectedComponent.mem_nhds hy] with z hz using indicator_of_mem hz F
  have hout {y} (hy : y ∉ connectedComponent x) :
      (connectedComponent x).indicator F =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hy] with z hz using
      indicator_of_notMem hz F
  have hord {y} (hy : y ∈ connectedComponent x) :
      RiemannSurface.order ((connectedComponent x).indicator F) y = RiemannSurface.order f y :=
    (order_congr_nhds (hin hy)).trans (RiemannSurface.order_congr hFf y)
  have htop {y} (hy : y ∉ connectedComponent x) :
      RiemannSurface.order ((connectedComponent x).indicator F) y = ⊤ :=
    (order_congr_nhds (hout hy)).trans (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl))
  refine ⟨_, fun y _ => ?_, ?_, fun y hy => ?_, fun y hy => indicator_of_notMem hy F,
    fun y hy => ?_, fun y hyp hyx => ?_⟩
  · by_cases h : y ∈ connectedComponent x
    · exact meromorphicAt_congr (hin h) (hF y trivial)
    · exact meromorphicAt_congr (hout h) (MeromorphicAt.const 0 _)
  · rw [hord mem_connectedComponent, hfx, hDx, neg_neg]
  · by_cases h : y ∈ connectedComponent x
    · have hyp : y ≠ p := fun h => hpT (h ▸ hy)
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simpa [hord h, hDy hyp hyx, hy] using hfD y
    · exact le_top.trans_eq (htop h).symm
  · by_cases h : y ∈ connectedComponent x
    · exact (hFd y (hy.trans_eq (hord h))).congr_of_eventuallyEq (hin h)
    · exact mdifferentiableAt_const.congr_of_eventuallyEq (hout h)
  · by_cases h : y ∈ connectedComponent x
    · rw [hord h]
      refine le_trans ?_ (hfD y)
      rw [hDy hyp hyx]
      split_ifs <;> simp
    · exact le_top.trans_eq (htop h).symm

/-- **Meromorphic functions with given orders.**  A compact Riemann surface has a meromorphic
function with a given order at one point and zeros of high order at finitely many others, which is
zero on the components that do not contain the point, and holomorphic where it has no pole. -/
theorem exists_meromorphicOn_order_eq [CompactSpace S] {T : Set S} (hT : T.Finite) {x : S}
    (hx : x ∉ T) (r : ℤ) (m : ℕ) : ∃ F : S → ℂ, RiemannSurface.MeromorphicOn F univ ∧
      RiemannSurface.order F x = r ∧ (∀ y ∈ T, (m : ℤ) ≤ RiemannSurface.order F y) ∧
      (∀ y ∉ connectedComponent x, F y = 0) ∧
      ∀ y, 0 ≤ RiemannSurface.order F y → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := by
  obtain ⟨p, hpx, hp⟩ := exists_mem_connectedComponent_notMem (hT.insert x) x
  rw [mem_insert_iff, not_or] at hp
  obtain ⟨F, h1, h2, h3, h4, h5, -⟩ :=
    exists_meromorphicOn_order_eq_of_pole hT hx hpx hp.1 hp.2 r m
  exact ⟨F, h1, h2, h3, h4, h5⟩

end GromovWitten
