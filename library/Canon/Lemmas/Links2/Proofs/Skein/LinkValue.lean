/-
The value of a placed link in the skein of a plane region is the official class of the framed link.
-/
import Canon.Homfly.FramedSkeinMap
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge

/-!
# Values of placed links

Let `j` be a placement of an oriented 3-manifold over a region `F` of the plane.  The proofs assign
to a framed oriented link of the manifold, given by bands, an element `linkValue` of the framed
Homfly skein of `F`.  It is the official class `Homfly.ClosedSkein.mk` of the image of the link: the
centre lines of the placed bands, framed by the direction across the bands.  So it factors through
the official maps `Homfly.FramedSkein.map` of framed skeins that embeddings induce.

## Main results

* `Published2.Links.Skein.linkValue_eq_mk`
* `Published2.Links.Skein.exists_linkValue_comp_eq_map`
-/

open Set Function Homfly Skein SkeinStructure.BandBridge
open scoped ContDiff Manifold

namespace Published2.Links.Skein

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z δ : R}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → EuclideanSpace ℝ (Fin 3)}

/-- The framed link in the thickened region that a placed family of bands gives: the centre lines of
the bands, each with the field across its band. -/
noncomputable def placedLink (hj : IsPlacement F o j) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) : ClosedLink F :=
  ⟨⟨0, n, fun i => i.elim0, fun i => (fun s => j (b i (s, 0)),
      fun s => fderiv ℝ (fun p => j (b i p)) (s, 0) (0, 1))⟩,
    ((hj.isBandsIn hb).isCurvesIn_level abs_zero_le_one).isSurfaceTangle⟩

/-- The value of the class of a link in the sense of the proofs is the official class of the placed
link in the framed Homfly skein of the region, for all placements and all links. -/
theorem linkValue_eq_mk (hj : IsPlacement F o j) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) :
    linkValue hj v z (OrientedLinkClass.mk b hb) = ClosedSkein.mk 1 v z (placedLink hj b hb) :=
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N] {o' : Manifold.Orientation I' N}
  {k : N → EuclideanSpace ℝ (Fin 3)}

/-- For the usual value of the circle the values of links under a placement factor through the
official maps of framed skeins: if a manifold is embedded into a placed manifold, the value of a
link is determined by its image under the map of framed skeins that the embedding induces, by one
linear map for all embeddings. -/
theorem exists_linkValue_comp_eq_map (hk : IsPlacement F o' k) (hz : IsUnit z)
    (hδ : δ * z = (↑v⁻¹ : R) - v) :
    ∃ L : FramedSkein o' (↑v⁻¹ : R) z δ →ₗ[R] ClosedSkein F 1 v z,
      ∀ {i : M → N} (hi : ContMDiff I I' ∞ i) (hinj : Injective i) (ho : o.Preserves o' i)
        (hki : IsPlacement F o (k ∘ i)) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        linkValue hki v z (OrientedLinkClass.mk b hb) =
          L (FramedSkein.map _ z δ hi hinj ho (FramedSkein.mk o _ z δ b hb)) := by
  obtain ⟨L, hL⟩ := exists_planeMap hk hz hδ
  refine ⟨L, fun hi hinj ho hki n b hb => ?_⟩
  rw [FramedSkein.map_mk, hL]
  rfl

end Published2.Links.Skein
