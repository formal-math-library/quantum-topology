/-
The relative skein module of the region with a dent, from the complements of the cocores.
-/
import Canon.Lemmas.FurtherNotions.Column.GenericPairs
import Canon.Lemmas.FurtherNotions.Column.Relations
import Canon.Lemmas.FurtherNotions.Column.Slide.Slides
import Canon.Lemmas.Skein.Relative.IsoLinks

/-!
# The relative skein module of the region with a dent

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  The region
`FurtherNotions.Column.dented Φ` is the region `FurtherNotions.Column.outer Φ` with a 2-handle attached
along the boundary circle of the disc at the height `7/8`
(`FurtherNotions.Column.IsColumn.isTwoHandleAttachment`).  This file assembles Theorem 3.10 (b) of
Przytycki for this handle from the complements of the cocores, the vertical segments over the points
`w` of the open unit disc at the heights `[3/4, 1]`:

* every relative framed link of the region with a dent can be moved off a cocore
  (`FurtherNotions.Column.IsColumn.exists_relBandIsotopic_disjoint_cocore`);
* the complement of a cocore has the relative skein module of the outer region
  (`FurtherNotions.Column.IsColumn.exists_linearEquiv_diff_cocore`);
* isotopies between links which miss cocores are chains of isotopies which miss a cocore each
  (`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink`, with the junctions of
  `Skein.hasJunctions`);
* the isomorphisms of two cocore complements give, on the class of a link of both, values
  which differ by an element of the arc-slide ideal
  (`FurtherNotions.Column.IsColumn.sub_mem_arcSlideIdeal_of_linearEquiv`);
* the pictures of the two relations of the region with a dent are pictures of the complement of a
  cocore, up to isotopy of their links
  (`FurtherNotions.Column.IsColumn.exists_isRelSkeinTriple_diff_cocore`,
  `FurtherNotions.Column.IsColumn.exists_isRelTrivialUnion_diff_cocore`).

## Main results

* `FurtherNotions.Column.IsColumn.exists_linearEquiv_slideQuotient`: the isomorphism for the dent.
-/

open Set Function Skein
open scoped Manifold ContDiff

namespace FurtherNotions.Column

/-- **Theorem 3.10 (b) for the dent.**  Let the framed points lie on the boundary circle of the disc
below the height `5/8`.  Then the quotient of the relative skein module of the outer region by the
arc-slide ideal of the handle, attached along the circle at the height `7/8`, is isomorphic to the
relative skein module of the region with a dent, by the map which sends the class of every relative
framed link of the outer region to its class in the region with a dent. -/
theorem IsColumn.exists_linearEquiv_slideQuotient {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W]
    {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} (hΦ : IsColumn I Φ)
    (o : Manifold.Orientation I W) {k : ℕ} {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : (Directed.RelSkeinModule o (outer Φ) ξ R A ⧸
          Directed.arcSlideIdeal o (outer Φ) (handle Φ) (attachingCircle Φ) ξ R A) ≃ₗ[R]
        Directed.RelSkeinModule o (dented Φ) ξ R A,
      ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
        f (Submodule.Quotient.mk (Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)) =
          Directed.RelSkeinModule.mk o (dented Φ) ξ R A L := by
  have hinj : Injective Φ := hΦ.injective
  have hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) < 3 / 4 := fun i t ht => by
    linarith [height_lt_of_mem_lowCircle hinj (hc i t ht)]
  have hmiss : ∀ w, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ cocore Φ w := fun w i t ht =>
    disjoint_left.1 (disjoint_lowCircle_cocore hinj w) (hc i t ht)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.mem_ball_self one_pos
  have : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨⟨0, h0⟩⟩
  choose e he using fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    hΦ.exists_linearEquiv_diff_cocore o w.2 hξ hc R A
  refine Directed.RelSkeinModule.exists_linearEquiv_slideQuotient_of_regions
    (U := fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => dented Φ \ cocore Φ w)
    (hΦ.isFramedPoints_dented hξ hc) (fun w => hΦ.isFramedPoints_diff_cocore w hξ hc)
    (fun w => subset_sdiff.2 ⟨subset_union_left, disjoint_outer_cocore (mem_ball_zero_iff.1 w.2)⟩)
    (fun w => sdiff_subset) e he
    (fun w w' X hX hX' => hΦ.sub_mem_arcSlideIdeal_of_linearEquiv o R A hξ hc w.2 w'.2
      (e w) (he w) (e w') (he w') hX hX')
    (fun Z hZ => ?_) (fun X Y hX hY hXY => ?_) (fun Lp L0 Li ht => ?_) (fun L L' hu => ?_)
  · obtain ⟨L', hiso, hL'⟩ := hΦ.exists_relBandIsotopic_disjoint_cocore h0 hlow hZ
    exact ⟨⟨0, h0⟩, L', hL', Relation.EqvGen.rel _ _ hiso⟩
  · exact Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink
      (κ := fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => cocore Φ w)
      (fun w => hΦ.isClosed_cocore w) (fun w i t ht => hmiss w i t ht)
      (hΦ.hasGenericPairs (dented Φ) ξ) (hasJunctions _ _ _) hXY hX hY
  · obtain ⟨w, hw, Xp, X0, Xi, h⟩ := hΦ.exists_isRelSkeinTriple_diff_cocore hmiss ht
    exact ⟨⟨w, hw⟩, Xp, X0, Xi, h⟩
  · obtain ⟨w, hw, X, X', h⟩ := hΦ.exists_isRelTrivialUnion_diff_cocore hmiss hu
    exact ⟨⟨w, hw⟩, X, X', h⟩

end FurtherNotions.Column
