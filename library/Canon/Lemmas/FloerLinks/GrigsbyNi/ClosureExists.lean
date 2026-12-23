/-
Closures of upward oriented tangles with matched ends.
-/
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.FloerLinks.GrigsbyNi.ClosedStrands
import Canon.Lemmas.FloerLinks.GrigsbyNi.Straighten
import Canon.Lemmas.Knot.TangleClosure.Closing
import Canon.Lemmas.Knot.TangleClosure.Seam

/-!
# Every balanced tangle with matched ends has a closure diagram

The tangle is made vertical near its ends by an isotopy fixing the boundary; with heights linear
near the ends its arcs then glue smoothly, and with the closed components they form an annular
link, which has a diagram on the annulus.

## Main results

* `FloerLinks.GrigsbyNi.exists_closingData_carrier`: the arcs of the straightened tangle glue.
* `FloerLinks.GrigsbyNi.exists_isClosureDiagram`: the closure diagram.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot

variable {n c : ℕ} {T : BalancedTangle n c}

/-- The points of a tangle at height `0` are the starts of its arcs. -/
theorem exists_arc_zero (hT : T.IsUpwardOriented) {z : ℂ} (hz : (z, (0 : ℝ)) ∈ T.carrier) :
    ∃ i, T.arc i 0 = (z, 0) := by
  rcases hz with h | h
  · obtain ⟨i, s, hs, h⟩ := mem_iUnion.1 h
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact ⟨i, h⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact absurd ((hT i).2.symm.trans (congrArg Prod.snd h)) one_ne_zero
    · exact absurd (congrArg Prod.snd h) (T.arc_mem_openCylinder i s ⟨hs0, hs1⟩).2.1.ne'
  · obtain ⟨j, s, h⟩ := mem_iUnion.1 h
    exact absurd (congrArg Prod.snd h) (T.circle_mem_openCylinder j s).2.1.ne'

/-- An isotopy fixing the boundary keeps matched ends. -/
theorem hasMatchedEnds_of_ends_eq {T' : BalancedTangle n c} (hT : T.IsUpwardOriented)
    (hP : T.HasMatchedEnds) (h : ∀ i, T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1) :
    ∀ i, ∃ j, (T'.arc i 1).1 = (T'.arc j 0).1 := fun i => by
  have hm : ((T.arc i 1).1, (1 : ℝ)) ∈ T.carrier :=
    Or.inl (mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, Prod.ext rfl (hT i).2⟩)
  obtain ⟨j, hj⟩ := exists_arc_zero hT ((hP _).2 hm)
  exact ⟨j, by rw [(h i).2, (h j).1, hj]⟩

/-- Curves on the arcs that start at an end stay over the end when the arcs are vertical there. -/
theorem eventually_over_end {β : ℝ → ℂ × ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hβ : ContinuousWithinAt β (Icc 0 1) x₀)
    (hcov : ∀ x ∈ Icc (0 : ℝ) 1, ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, T.arc j s = β x) {i : Fin n} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (he : T.arc i s₀ = β x₀)
    (hev : ∀ᶠ s in 𝓝 s₀, (T.arc i s).1 = (T.arc i s₀).1) :
    ∀ᶠ x in 𝓝[Icc 0 1] x₀, (β x).1 = (β x₀).1 := by
  have hv : ∀ j, ∀ᶠ v in 𝓝 (β x₀), ∀ s ∈ Icc (0 : ℝ) 1, T.arc j s = v → v.1 = (β x₀).1 := fun j => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun v s => T.arc j s = v → v.1 = (β x₀).1) fun s hs => ?_
    by_cases h : T.arc j s = β x₀
    · obtain ⟨rfl, rfl⟩ := T.arc_injective j i s hs s₀ hs₀ (h.trans he.symm)
      filter_upwards [continuous_snd.continuousAt.eventually (p := fun x => (T.arc j x).1 = _) hev]
        with q hq hqv
      rw [← hqv, hq, he]
    · exact ((isOpen_ne_fun ((T.arc_contDiff j).continuous.comp continuous_snd)
        continuous_fst).eventually_mem (show ((β x₀, s) : (ℂ × ℝ) × ℝ) ∈ _ from h)).mono
        fun q hq hqv => absurd hqv hq
  filter_upwards [hβ.eventually (eventually_all.2 hv), self_mem_nhdsWithin] with x hx hxI
  obtain ⟨j, s, hs, hjs⟩ := hcov x hxI
  exact hx j s hs hjs

/-- **The arcs glue.**  For an upward oriented tangle with vertical ends lying over one another,
some closing data has exactly its arcs at time `0`. -/
theorem exists_closingData_carrier (hT : T.IsUpwardOriented)
    (hvert : ∀ i, (∀ᶠ s in 𝓝 (0 : ℝ), (T.arc i s).1 = (T.arc i 0).1) ∧
      ∀ᶠ s in 𝓝 (1 : ℝ), (T.arc i s).1 = (T.arc i 1).1)
    (hfeet : ∀ i, ∃ j, (T.arc i 1).1 = (T.arc j 0).1) :
    ∃ D : ClosingData n, D.family.carrier 0 = ⋃ i, T.arc i '' Icc (0 : ℝ) 1 := by
  obtain ⟨β, k, η, hlin, hcar, -⟩ := (constFamily T hT).exists_hasLinearEnds
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcar0 : β.carrier 0 = ⋃ i, T.arc i '' Icc (0 : ℝ) 1 := hcar 0
  have hcov : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, T.arc j s = β.arc 0 i x :=
    fun i x hx => mem_iUnion.1 (hcar0 ▸ (mem_iUnion.2 ⟨i, x, hx, rfl⟩ :
      β.arc 0 i x ∈ β.carrier 0) : β.arc 0 i x ∈ ⋃ j, T.arc j '' Icc (0 : ℝ) 1)
  -- ends go to ends
  have hfoot : ∀ i, ∃ j, T.arc j 0 = β.arc 0 i 0 := fun i => by
    obtain ⟨j, s, hs, hjs⟩ := hcov i 0 h0
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact ⟨j, hjs⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact absurd ((hT j).2.symm.trans ((congrArg Prod.snd hjs).trans (β.height_zero 0 i)))
        one_ne_zero
    · exact absurd ((congrArg Prod.snd hjs).trans (β.height_zero 0 i))
        (T.arc_mem_openCylinder j s ⟨hs0, hs1⟩).2.1.ne'
  have hhead : ∀ i, ∃ j, T.arc j 1 = β.arc 0 i 1 := fun i => by
    obtain ⟨j, s, hs, hjs⟩ := hcov i 1 h1
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact ⟨j, hjs⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact absurd ((hT j).1.symm.trans ((congrArg Prod.snd hjs).trans (β.height_one 0 i)))
        zero_ne_one
    · exact absurd ((congrArg Prod.snd hjs).trans (β.height_one 0 i))
        (T.arc_mem_openCylinder j s ⟨hs0, hs1⟩).2.2.ne
  choose foot hfoot using hfoot
  choose head hhead using hhead
  have hinj : Function.Injective foot := fun a b h =>
    β.eq_of_fst_zero_eq (u := 0) (congrArg Prod.fst ((hfoot a).symm.trans (h ▸ hfoot b)))
  have hnext : ∀ i, ∃ l, (β.arc 0 i 1).1 = (β.arc 0 l 0).1 := fun i => by
    obtain ⟨j, hj⟩ := hfeet (head i)
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) j
    exact ⟨l, by rw [← hfoot l, ← hhead i, hj]⟩
  choose next hnext using hnext
  have hbij : Function.Bijective next := Finite.injective_iff_bijective.1 fun a b h =>
    β.eq_of_fst_one_eq (u := 0) ((hnext a).trans (h ▸ (hnext b).symm))
  obtain ⟨ε, ζ, μ, ν, hmar⟩ := β.exists_margins hlin.zone_pos
  refine ⟨⟨β, k, η, ε, ζ, μ, ν, hlin, hmar, Equiv.ofBijective next hbij, hnext, fun i => ?_⟩,
    hcar0⟩
  have hc : ∀ l x, x ∈ Icc (0 : ℝ) 1 → ContinuousWithinAt (β.arc 0 l) (Icc 0 1) x :=
    fun l x hx => (β.isArcMotion.contDiffOn_arc 0 l).continuousOn x hx
  have hbot := eventually_over_end h0 (hc (next i) 0 h0) (hcov (next i)) h0 (hfoot (next i))
    (hvert (foot (next i))).1
  have htop := eventually_over_end h1 (hc i 1 h1) (hcov i) h1 (hhead i) (hvert (head i)).2
  obtain ⟨a, ha, hbot⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hbot)
  obtain ⟨b, hb, htop⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 htop)
  refine (contDiffAt_const (c := (β.arc 0 i 1).1)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (lt_min ha hb) zero_lt_one)] with x hx
  rw [mem_ball, Real.dist_eq, sub_zero, lt_min_iff, lt_min_iff, abs_lt] at hx
  obtain ⟨⟨⟨hxa, hxa'⟩, hxb⟩, hx1⟩ := hx
  rw [abs_lt] at hxb hx1
  simp only [seamCurve, Equiv.ofBijective_apply]
  split_ifs with hx0
  · rw [hbot (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hxa') ⟨hx0, hx1.2.le⟩,
      hnext i]
  · exact htop (by rw [Real.dist_eq, show 1 + x - 1 = x by ring, abs_of_neg (not_le.1 hx0)]
                   linarith [hxb.1])
      ⟨by linarith [hx1.1], by linarith [not_le.1 hx0]⟩

/-- **Every upward oriented tangle with matched ends has a closure with a diagram on the
annulus.** -/
theorem exists_isClosureDiagram (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    ∃ A : Diagram.AnnularPD, T.IsClosureDiagram A := by
  obtain ⟨T', hrel, hT', hfix, hvert⟩ := exists_straight_ends T hT
  obtain ⟨D, hD⟩ :=
    exists_closingData_carrier hT' hvert (hasMatchedEnds_of_ends_eq hT hP hfix)
  have hdisj : ∀ j t, closureMap (T'.circle j t) ∉ closureMap '' D.strandFamily.carrier 0 := by
    intro j t h
    rw [D.image_carrier_zero, hD] at h
    obtain ⟨p, hp, hpe⟩ := h
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    have hc := T'.circle_mem_openCylinder j t
    obtain ⟨hz, k, hk⟩ :=
      (closureMap_eq_iff (T'.norm_arc_lt i hs) (mem_ball_zero_iff.1 hc.1)).1 hpe
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have h1 : (k : ℝ) < 0 := by linarith [(hT' i).1, hc.2.1]
      have h2 : (-1 : ℝ) < k := by linarith [(hT' i).1, hc.2.2]
      have a : k < 0 := by exact_mod_cast h1
      have b : -1 < k := by exact_mod_cast h2
      omega
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have h1 : (k : ℝ) < 1 := by linarith [(hT' i).2, hc.2.1]
      have h2 : (0 : ℝ) < k := by linarith [(hT' i).2, hc.2.2]
      have a : k < 1 := by exact_mod_cast h1
      have b : 0 < k := by exact_mod_cast h2
      omega
    · have hi := (T'.arc_mem_openCylinder i s ⟨hs0, hs1⟩).2
      have h1 : (k : ℝ) < 1 := by linarith [hi.2, hc.2.1]
      have h2 : (-1 : ℝ) < k := by linarith [hi.1, hc.2.2]
      have a : k < 1 := by exact_mod_cast h1
      have b : -1 < k := by exact_mod_cast h2
      obtain rfl : k = 0 := by omega
      exact T'.arc_ne_circle i j s hs t (Prod.ext hz (by simpa using hk))
  obtain ⟨m, L, hL, hLc⟩ := exists_link_strands_circles D.strandFamily T'.circle
    T'.circle_contDiff T'.circle_periodic T'.circle_deriv_ne_zero T'.circle_mem_openCylinder
    T'.circle_injective hdisj
  obtain ⟨A, o, hA⟩ := Diagram.AnnularPD.exists_isDiagramOf L hL
  refine ⟨A, m, L, o, ⟨T', hrel, ?_⟩, hA⟩
  rw [hLc, D.image_carrier_zero, hD, ← image_union]
  rfl

end GrigsbyNi

end FloerLinks
