/-
The axes over a seam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.AxesNumber

/-!
# Three axes vanish at a seam

At a seam the singular set is not a surface, and the points near by at which it is not a surface
form a curve.  So three axes vanish there in each chart.

## Main results

* `FoamBifolds.IsSeamAt.injectsAt_spine`: the points at which the foam is not a surface.
* `FoamBifolds.card_eq_three`: at a seam three axes vanish in each chart.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb SpineWitness GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {z : SpaceTime}

theorem IsSeamAt.mem (h : IsSeamAt S Z z) : z ∈ S := by
  obtain ⟨κ, d, h0, -, -, -, h1⟩ := h
  exact h1.self_of_nhds.1.2 ⟨0, 0, le_rfl, by simp [h0]⟩

/-- At a seam the foam is not a surface. -/
private theorem IsSeamAt.not_isPlanarAt (h : IsSeamAt S Z z) : ¬ IsPlanarAt (⟨z, h.mem⟩ : S) := by
  obtain ⟨κ, d, h0, hd, hd', hκ, h1⟩ := id h
  have h2 : hκ.localInverse 0 = z := by
    rw [← h0, hκ.localInverse_left_inv hκ.localInverse_mem_target]
  have h3 := hκ.localInverse_mem_source
  rw [h0] at h3
  have h4 := hκ.localInverse.open_source.mem_nhds h3
  have h5 := hκ.contmdiffOn_localInverse.continuousOn
  rw [← h2] at h1
  refine not_isPlanarAt_of_rays hd hd' (inter_mem h4 ((h5.continuousAt h4).eventually h1))
    (h5.mono inter_subset_left) ?_ ?_ h2
  · intro q hq q' hq' he
    rw [← hκ.localInverse_right_inv hq.1.1, he, hκ.localInverse_right_inv hq'.1.1]
  · intro q hq hq'
    exact hq.2.1.2 (by rwa [hκ.localInverse_right_inv hq.1])

/-- Off the seam the foam is a surface. -/
private theorem IsSeamAt.eventually_injectsAt (h : IsSeamAt S Z z) :
    ∀ᶠ p in 𝓝 z, p ∈ S → p ∉ Z → InjectsAt (ℝ × ℝ) S p := by
  obtain ⟨κ, d, -, hd, hd', ⟨e, hz, he⟩, h1⟩ := h
  filter_upwards [h1.eventually_nhds, e.open_source.mem_nhds hz] with p h2 hpe hp hpZ
  obtain ⟨i, t, ht, h3⟩ := h2.self_of_nhds.1.1 hp
  have hκ : ContinuousOn κ e.source := e.contMDiffOn.continuousOn.congr he
  have h4 : ∀ᶠ q in 𝓝 p, q ∈ S → ∃ t : ℝ, (κ q).2 = t • d i := by
    have h5 : ∀ᶠ q in 𝓝 p, ∀ j ≠ i, (κ q).2 ∉ (· • d j) '' Ici (0 : ℝ) := by
      refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
      refine (hκ.continuousAt (e.open_source.mem_nhds hpe)).snd.eventually
        (((isClosedEmbedding_smul_left (hd j)).isClosedMap _ isClosed_Ici).isOpen_compl.mem_nhds ?_)
      rintro ⟨s, hs, h5⟩
      refine hpZ (h2.self_of_nhds.2.2 ?_)
      rw [h3, eq_zero_of_smul_eq hd hd' hj.symm ht hs (h3.symm.trans h5.symm), zero_smul]
    filter_upwards [h2, h5] with q hq h5 hqS
    obtain ⟨j, s, hs, h6⟩ := hq.1.1 hqS
    obtain rfl : j = i := by_contra fun hj => h5 j hj ⟨s, hs, h6.symm⟩
    exact ⟨s, h6⟩
  refine ⟨e.source ∩ {q | q ∈ S → ∃ t : ℝ, (κ q).2 = t • d i},
    inter_mem (e.open_source.mem_nhds hpe) h4, fun q => ((κ q).1, ⟪(κ q).2, d i⟫), ?_, ?_⟩
  · have h5 := hκ.mono fun q (hq : q ∈ e.source ∩ {q | q ∈ S → ∃ t : ℝ, (κ q).2 = t • d i} ∩ S) =>
      hq.1.1
    exact h5.fst.prodMk (h5.snd.inner continuousOn_const)
  · intro q hq q' hq' h6
    obtain ⟨s, hs⟩ := hq.1.2 hq.2
    obtain ⟨s', hs'⟩ := hq'.1.2 hq'.2
    simp only [hs, hs', Prod.mk.injEq, inner_smul_left, conj_trivial] at h6
    have h7 := mul_right_cancel₀ (inner_self_eq_zero.not.2 (hd i)) h6.2
    refine e.injOn hq.1.1 hq'.1.1 ?_
    rw [← he hq.1.1, ← he hq'.1.1]
    exact Prod.ext h6.1 (by rw [hs, hs', h7])

/-- At a seam the points at which the foam is not a surface form a curve. -/
theorem IsSeamAt.injectsAt_spine (hz : IsSeamAt S Z z) : InjectsAt ℝ (spine S) z := by
  obtain ⟨κ, d, -, -, -, ⟨e, hze, he⟩, h1⟩ := id hz
  refine ⟨_, inter_mem (e.open_source.mem_nhds hze) (h1.and hz.eventually_injectsAt),
    fun p => (κ p).1, ((e.contMDiffOn.continuousOn.congr he).mono fun p hp => hp.1.1).fst, ?_⟩
  intro p hp q hq h
  have h2 {p} (hp : p ∈ spine S) (h : ((p ∈ S ↔ (κ p).2 ∈ rays d) ∧ (p ∈ Z ↔ (κ p).2 = 0)) ∧
      (p ∈ S → p ∉ Z → InjectsAt (ℝ × ℝ) S p)) : (κ p).2 = 0 :=
    h.1.2.1 (by_contra fun h' => hp.2 (h.2 hp.1 h'))
  refine e.injOn hp.1.1 hq.1.1 ?_
  rw [← he hp.1.1, ← he hq.1.1]
  exact Prod.ext h ((h2 hp.2 hp.1.2).trans (h2 hq.2 hq.1.2).symm)

/-- At a seam three axes vanish in each chart. -/
theorem card_eq_three {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} (hz : IsSeamAt S Z z)
    {i : A.Index} {x : Coord 4} (hx : x ∈ A.domain i) (hxz : A.chart i x = z) :
    {k ∈ A.axes i | x k = 0}.card = 3 := by
  rw [card_axes_eq hx (hxz ▸ hz.mem), hxz, if_neg fun h => hz.not_isPlanarAt h.isPlanarAt,
    if_pos hz.injectsAt_spine]

end FoamBifolds
