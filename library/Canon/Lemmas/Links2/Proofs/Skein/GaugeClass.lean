/-
The classes of sheared tangles of the bigon are values of an official induced map.
-/
import Canon.Lemmas.Links2.StatedSkein.BigonInHalfPlane
import Canon.Lemmas.Skein.BigonGaugeShear
import Canon.Published2.StatedSkein.OrderedEmbedding

/-!
# The gauge class of a stated tangle of the bigon

An embedding of the bigon into a surface may carry both edges of the bigon into one boundary edge.
The proofs carry a stated tangle along by a shear that lifts its ends over the left edge above its
ends over the right edge, and call the class of the image the gauge class of the tangle.  This is
the value of the official linear map of stated skein modules which the embedding induces, when the
left edge is the higher one.

## Main results

* `Published2.Links.GaugeClass.gaugeClass_eq_orderedMap`: the gauge class is the value of the
  official map.
-/

open Set Skein Published2.StatedSkein
open scoped Manifold ContDiff

namespace Published2.Links.GaugeClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {P : Set (Icc (0 : ℝ) 1 × ℝ)} {P' : Set S} {j : Icc (0 : ℝ) 1 × ℝ → S}

/-- Every embedding of the bigon is an official ordered embedding, with the left edge above the
right edge. -/
theorem isOrderedEmbedding (hj : IsMarkedEmbedding Bigon.orientation o P P' j) :
    IsOrderedEmbedding Bigon.orientation o (fun z => -(z.1 : ℝ)) j :=
  ⟨hj.contMDiff, hj.isOpenEmbedding.isEmbedding, hj.preserves, hj.boundary,
    Bigon.isEdgewiseConst_comp_fst Neg.neg, fun x hx y hy _ h => by
      rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy,
        neg_injective h]⟩

/-- **The gauge class** of a stated tangle of the bigon, for every embedding of the bigon into an
oriented surface, is the value of the official linear map induced by the embedding, with the left
edge above the right edge, on the class of the tangle. -/
theorem gaugeClass_eq_orderedMap (R : Type*) [CommRing R] (r : Rˣ)
    (hj : IsMarkedEmbedding Bigon.orientation o P P' j)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    Bigon.gaugeClass R r hj T =
      orderedMap (isOrderedEmbedding hj) R r (Skein.StatedSkein.mk Bigon.orientation R r T) := by
  obtain ⟨g, c, hg, hs⟩ := Bigon.exists_isLeftGauge_isLeftAbove T
  rw [Bigon.gaugeClass_eq R r hj hg hs]
  refine ((existsUnique_orderedMap (isOrderedEmbedding hj) R r).choose_spec.1 T _ ⟨g, hg.contMDiff,
    fun x hx y hy h => hg.eq_of_fst_eq hx ?_, fun p hp q hq hpb hqb _ h => ?_, rfl,
    fun l => rfl⟩).symm
  · rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy] at h
    exact (h.subset rfl).symm
  · replace h : (q.1.1 : ℝ) < p.1.1 := neg_lt_neg_iff.1 h
    rcases (mem_boundary_strip_iff _).1 hpb with hp0 | hp1
    · exact absurd h (by rw [hp0]; exact not_lt.2 q.1.1.2.1)
    · rcases (mem_boundary_strip_iff _).1 hqb with hq0 | hq1
      · rw [hg.left _ hq0, hg.right _ hp1, add_zero]
        exact hs q hq p hp hq0 hp1
      · exact absurd h (by rw [hp1, hq1]; exact lt_irrefl _)

end Published2.Links.GaugeClass
