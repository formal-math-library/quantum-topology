/-
The three kinds of circles of a winding frame in the strips over its bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingFrame

/-!
# The edges in the strips of a winding frame

Over a band the lower circles are radii at isolated angles, the cores are the line `t = 0`, the
translate is the graph of its height and the winding curve consists of the periods of the graph
`s = winding level of t`.  So along a connected piece of the edge of a disc lifted to the strip
the angle, respectively the difference from the winding level, is constant.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.fst_eq_of_lower`: an edge on the lower circles.
* `FloerAnalysis.Surgery.WindingFrame.snd_eq_zero_of_core`: an edge on the cores.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (IsBand mem_bandStrip)

/-- A continuous function on a connected set with values in a countable set is constant. -/
theorem eq_of_mem_countable {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℝ} (hf : ContinuousOn f s) {C : Set ℝ} (hC : C.Countable) (hfC : MapsTo f s C)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  by_contra hne
  wlog hlt : f x < f y generalizing x y
  · exact this hy hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have := ((hs.image f hf).Icc_subset (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
    hfC.image_subset
  exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlt)
    ((hC.mono this).mono Ioo_subset_Icc_self)

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The angles of the radii of a band are countable. -/
theorem countable_levels (j : Fin d) : (⋃ i, F.level j i).Countable := by
  refine countable_iUnion fun i => ?_
  have : DiscreteTopology (F.level j i) := discreteTopology_subtype_iff'.2 fun x hx => by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((F.isRadial j).discrete i x hx)
    exact ⟨U, hUo, Subset.antisymm (fun y hy => hU y hy.1 hy.2) (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
  exact countable_coe_iff.1
    (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

variable {X : Type*} [TopologicalSpace X] {s : Set X} {w : X → ℝ × ℝ}

/-- **An edge on the lower circles** keeps its angle. -/
theorem fst_eq_of_lower (j : Fin d) (hs : IsPreconnected s) (hw : ContinuousOn w s)
    (hws : MapsTo w s bandStrip) (he : ∀ z ∈ s, F.band j (w z) ∈ circleSet F.lower)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : (w x).1 = (w y).1 :=
  eq_of_mem_countable hs (continuous_fst.comp_continuousOn hw) (F.countable_levels j)
    (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (he z hz)
      exact mem_iUnion.2 ⟨i, ((F.isRadial j).mem_iff i (w z)
        (mem_bandStrip.1 (hws hz))).1 hi⟩) hx hy

/-- **An edge on the cores** is at height zero. -/
theorem snd_eq_zero_of_core (j : Fin d) {p : ℝ × ℝ} (hp : p ∈ bandStrip)
    (he : F.band j p ∈ circleSet F.core) : p.2 = 0 := by
  rw [mem_bandStrip] at hp
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 he
  obtain ⟨r, -, hr⟩ := F.exists_core_eq i u
  rw [hr] at hu
  obtain rfl := F.band_disjoint i j _ _ (by simp) hp hu
  exact ((F.isBand i).injective (r, 0) p (by simp) hp hu).1.symm

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
