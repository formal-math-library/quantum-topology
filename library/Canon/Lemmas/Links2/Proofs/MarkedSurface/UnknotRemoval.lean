/-
Removing an unknot from a link on a marked surface, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Reductions
import Canon.Published2.MarkedSurface.UnknotRemoval

/-!
# Removing an unknot

For all links on a marked surface, one is obtained from another by removing an unknot in the sense
of the proofs exactly if this holds for their official links.

## Main results

* `Published2.Links.MarkedSurface.isUnknotRemoval_iff`.
-/

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold
open Canon.MarkedSurface (CurveDiagram Link paramDomain innerDomain endParam)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {L L' : Link S}

/-- **Removing an unknot.**  The link `L'` is `L` without an unknot in the sense of the proofs
exactly if this holds for the official links. -/
theorem isUnknotRemoval_iff : L.IsUnknotRemoval L' ↔
    Published2.MarkedSurface.IsUnknotRemoval (toMulticurveLink L) (toMulticurveLink L') := by
  rw [Published2.MarkedSurface.IsUnknotRemoval, carrier_toMulticurveLink, carrier_toMulticurveLink,
    ← isLoopRemoval_image_iff, and_comm (b := CurveDiagram.IsLoopRemoval 0 _ _)]
  refine and_congr_right fun ⟨f, hf, hCD, hC, hdisj, hcard, hD'⟩ => ?_
  obtain ⟨hCc, -⟩ := isClosed_isPreconnected_circle hf
  have hne : (f '' {z | ‖(z : ℂ)‖ = 1}).Nonempty :=
    ⟨_, ⟨1, Metric.mem_closedBall.2 (by simp)⟩, by simp, rfl⟩
  have hpre := (isClosed_isPreconnected_circle hf).2
  have hB : MarkedSurface.IsDisk (range f) (f '' {z | ‖(z : ℂ)‖ = 1}) := ⟨f, hf, rfl, rfl⟩
  have hdisc : range f = f '' {z | ‖(z : ℂ)‖ = 1} ∪ f '' {z | ‖(z : ℂ)‖ < 1} :=
    Canon.MarkedSurface.image_univ_eq_circle_union f
  set C := f '' {z | ‖(z : ℂ)‖ = 1}
  have hCM : C \ S.marked = C := sdiff_eq_left.2 (disjoint_left.2 fun x hx => (hC x hx).2)
  -- the circle is a loop without crossings
  obtain ⟨i, hi, hcross⟩ := exists_curve_of_isDisk hB hCc L'.isClosed_image
    (hD' ▸ (sdiff_union_of_subset hCD).symm) (fun x hx => ((hD'.subset hx.2).2 hx.1).elim)
    (hCM.symm ▸ hpre) (hCM.symm ▸ hne)
  rw [hCM] at hi hcross
  have hia : L.isArc i = false := by
    by_contra hia
    rw [Bool.not_eq_false] at hia
    have hc := L.isTransverse.continuousOn i
    rw [hia] at hc hi
    refine (hC _ (hCc.closure_subset ((mapsTo_iff_image_subset.2 hi.subset).closure_of_continuousOn
      ?_ ?_))).2 (L.isTransverse.end_mem_marked hia false)
    all_goals rw [innerDomain, cond_true, closure_Ioo zero_ne_one]
    exacts [hc, Canon.MarkedSurface.endParam_mem_paramDomain false]
  have hCi : L.component i = C := by rw [← hi, CurveDiagram.component, hia]; rfl
  -- off the circle both links have the same strands, on the circle no strand is over another
  have hdir : ∀ p ∉ C, L.directions p = L'.directions p := fun p hp => Subset.antisymm
    (CurveDiagram.directions_subset_of_inter_subset hCc.isOpen_compl hp fun x hx =>
      hD'.superset hx)
    (CurveDiagram.directions_subset_of_inter_subset isOpen_univ (mem_univ p) fun x hx =>
      (hD'.subset hx.1).1)
  have hin : ∀ {j t}, t ∈ paramDomain (L.isArc j) → L.curve j t ∈ C →
      t ∈ innerDomain (L.isArc j) := fun ht h =>
    (Canon.MarkedSurface.mem_innerDomain_or_eq_endParam ht).resolve_right fun h' =>
      (hC _ h).2 ((L.isTransverse.mem_marked_iff ht).2 h')
  have hsimple : ∀ {j k s t}, s ∈ paramDomain (L.isArc j) → t ∈ paramDomain (L.isArc k) →
      L.curve j s ∈ C → L.curve j s = L.curve k t → j = k ∧ ∃ m : ℤ, t = s + m :=
    fun {j k s t} hs ht hC' e => by_contra fun hne =>
      hcross _ hC' ⟨j, k, s, hin hs hC', t, hin ht (e ▸ hC'), rfl, e.symm, hne⟩
  have hover : ∀ p ∈ C, ∀ v w, ¬L.IsOver p v w ∧ ¬L'.IsOver p v w := by
    refine fun p hp v w => ⟨?_, ?_⟩
    · rintro ⟨j, s, hs, k, t, ht, rfl, e, hlt, -⟩
      obtain ⟨rfl, m, rfl⟩ := hsimple hs ht hp e.symm
      refine hlt.ne ?_
      cases hj : L.isArc j
      · have h := (L.periodic_height j hj).int_mul m s
        rwa [mul_one] at h
      · have h1 := hin hs hp
        have h2 := hin ht (e ▸ hp)
        rw [hj] at h1 h2
        have h3 : (-1 : ℝ) < m := by linarith [h1.2, h2.1]
        have h4 : (m : ℝ) < 1 := by linarith [h1.1, h2.2]
        obtain rfl : m = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h4))
          (Int.lt_iff_add_one_le.1 (by exact_mod_cast h3))
        rw [Int.cast_zero, add_zero]
    · rintro ⟨j, s, hs, -, -, -, rfl, -⟩
      exact (hD'.subset (L'.apply_mem_image j hs)).2 hp
  constructor
  · intro hO
    refine ⟨_, Multiset.mem_map_of_mem (toMarkedCurve L.toCurveDiagram) (Finset.mem_univ_val i),
      ⟨by show (!L.isArc i) = true; rw [hia]; rfl, fun s hs t ht e => ?_, f, hf,
        by rw [range_toMarkedCurve, hCi], fun z hz => ?_⟩, fun d hd hne => ?_, ?_, ?_, ?_⟩
    · have hp : ∀ t, t ∈ paramDomain (L.isArc i) := fun t => by rw [hia]; trivial
      have hcurve : ∀ t, (toMarkedCurve L.toCurveDiagram i).toFun t = L.curve i t := fun t =>
        eqOn_officialCurve _ _ (hp t)
      rw [hcurve, hcurve] at e
      obtain ⟨-, m, h⟩ := hsimple (hp s) (hp t) (hCi ▸ mem_image_of_mem _ (hp s)) e
      exact (eq_of_eq_add_intCast (l := true) (l' := true) hs hs.2.ne ht ht.2.ne h).symm
    · rcases hdisc.subset (mem_range_self z) with h | h
      · exact (hC _ h).2 hz
      · exact ((ncard_eq_zero (S.marked.finite_toSet.inter_of_right _)).1 hcard).subset ⟨h, hz⟩
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1
        (show d ∈ Finset.univ.val.map (toMarkedCurve L.toCurveDiagram) from hd)
      rw [range_toMarkedCurve, range_toMarkedCurve, disjoint_left]
      intro x hxj hxi
      exact hcross x (hCi ▸ hxi) (mem_crossingPoints hxi hxj (fun h => hne (h ▸ rfl))
        (hC x (hCi ▸ hxi)).2)
    · rw [carrier_toMulticurveLink, carrier_toMulticurveLink, range_toMarkedCurve, hCi, hD']
    · rw [carrier_toMulticurveLink, carrier_toMulticurveLink, range_toMarkedCurve, hCi, hD',
        sdiff_idem]
    · intro p hp v w
      rw [range_toMarkedCurve, hCi] at hp
      rw [above_toMulticurveLink_iff, above_toMulticurveLink_iff, hdir p hp, hO]
  · rintro ⟨c, hc, -, -, hcar, -, hag⟩
    rw [carrier_toMulticurveLink, carrier_toMulticurveLink] at hcar
    have hcL : range c.toFun ⊆ L.image := by
      rw [← carrier_toMulticurveLink]
      exact subset_iUnion₂_of_subset c hc subset_rfl
    have hcC : range c.toFun = C := by
      rw [← sdiff_sdiff_cancel_left hcL, ← hcar, hD', sdiff_sdiff_cancel_left hCD]
    funext p v w
    by_cases hp : p ∈ C
    · exact propext (iff_of_false (hover p hp v w).2 (hover p hp v w).1)
    · rw [isOver_iff, isOver_iff, hag p (hcC ▸ hp), hag p (hcC ▸ hp)]

end Published2.Links.MarkedSurface
