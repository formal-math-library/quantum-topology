/-
Cylindrical ends as open pieces that meet the singular set in a product.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CollarEmbedding
import Canon.Lemmas.TopologicalTheories.Excision.WinkLink
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Exists

/-!
# The collar of a cylindrical end and the singular set

The product charts of a cylindrical end force its collar, an open embedding of the half cylinder, to
carry the half line times the singular set onto the part of the singular set that lies in the end.
Every link in a compact three-manifold gives a bifold whose product with the line has two such ends
with a compact part between, among them a pair of circles in the three-torus.

## Main results

* `GaugeAnalysis.Excision.collar_mem_singular_iff`, `inter_singular_eq_image`: the collar carries the
  half line times the singular set onto the singular set of the end.
* `GaugeAnalysis.Excision.exists_ends_over_link`, `exists_compact_singular_ends`: ends over a compact
  bifold with a link.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision
open GaugeAnalysis.WebProductCylinder (isFree_map joinTime_spaceProj spaceProj_joinTime)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
  {collar : ℝ × M → W} {T : Set ℝ}

/-- **A point of the end is singular exactly when its place is.** -/
theorem collar_mem_singular_iff (e : CylindricalEnd g g₃ collar T) {t : ℝ} (ht : t ∈ T) (y : M) :
    collar (t, y) ∈ S₄ ↔ y ∈ S := by
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart y
  have hz : timeCons t x ∈ A.domain (e.index i) := by
    rw [e.domain_index]
    exact ⟨ht, (show spacePart (timeCons t x) = x from coord_ext fun _ => rfl) ▸ hx⟩
  rw [← e.chart_index i t ht x hx, A.chart_mem_iff _ _ hz, A₃.chart_mem_iff _ _ hx, e.axes_index,
    isFree_map, show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]

/-- **The end meets the singular set in the half line times the singular set of the slice.** -/
theorem inter_singular_eq_image (e : CylindricalEnd g g₃ collar T) :
    collar '' (T ×ˢ univ) ∩ S₄ = collar '' (T ×ˢ S) := by
  ext w
  constructor
  · rintro ⟨⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩, hw⟩
    exact ⟨(t, y), ⟨ht, (collar_mem_singular_iff e ht y).1 hw⟩, rfl⟩
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact ⟨⟨(t, y), ⟨ht, mem_univ _⟩, rfl⟩, (collar_mem_singular_iff e ht y).2 hy⟩

/-- **Ends over the bifold of a link** in a compact three-manifold: on the product with the line
the times before `-1` and after `1` are ends with a compact part between, and the line times the
link is the singular set. -/
theorem exists_ends_over_link (X : TwistedLink) :
    ∃ (A₃ : BifoldAtlas 3 (𝓡 3) X.Y X.link) (g₃ : BifoldMetric A₃) (W : Type)
      (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (collar : ℝ × X.Y → W) (A : BifoldAtlas 4 (𝓡 4) W (collar '' (univ ×ˢ X.link)))
      (g : BifoldMetric A),
      Nonempty (CylindricalEnd g g₃ collar (Iio (-1))) ∧
        Nonempty (CylindricalEnd g g₃ collar (Ioi 1)) ∧
          CobordismData.IsEndPair collar collar := by
  obtain ⟨P, -, ⟨g₃⟩⟩ := TwistedLinkAtlas.exists_positiveAtlas X
  obtain ⟨W, hW, hT, hC, hM, ⟨e⟩⟩ := exists_diffeomorph_euclidean
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (m := 4) (by simp) (ℝ × X.Y)
  exact ⟨P.atlas, g₃, W, hW, hT, hC, e, ExcisionCylinderDatum.timedAtlas P.atlas e,
    ExcisionCylinderDatum.timedMetric g₃ e, ⟨ExcisionCylinderDatum.timedEnd g₃ e false⟩,
    ⟨ExcisionCylinderDatum.timedEnd g₃ e true⟩, ExcisionCylinderDatum.disjoint_ends e,
    ExcisionCylinderDatum.isCompact_between e,
    fun _ _ => ExcisionCylinderDatum.isClosed_far e isClosed_Iic,
    fun _ _ => ExcisionCylinderDatum.isClosed_far e isClosed_Ici⟩

/-- **A closed example with a link**: a compact three-manifold with a non-empty link is the slice of
two cylindrical ends with a compact part between, and the singular set meets both ends. -/
theorem exists_compact_singular_ends :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (S : Set M) (_ : S.Nonempty)
      (A₃ : BifoldAtlas 3 (𝓡 3) M S) (g₃ : BifoldMetric A₃) (W : Type) (_ : TopologicalSpace W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (S₄ : Set W) (collar : ℝ × M → W)
      (A : BifoldAtlas 4 (𝓡 4) W S₄) (g : BifoldMetric A),
      Nonempty (CylindricalEnd g g₃ collar (Iio (-1))) ∧
        Nonempty (CylindricalEnd g g₃ collar (Ioi 1)) ∧ CobordismData.IsEndPair collar collar ∧
        (collar '' (Iio (-1) ×ˢ univ) ∩ S₄).Nonempty ∧
        (collar '' (Ioi 1 ×ˢ univ) ∩ S₄).Nonempty := by
  obtain ⟨A₃, g₃, W, hW, hT, hC, collar, A, g, hl, hr, hp⟩ :=
    exists_ends_over_link FarTopology.Excision.WinkModel.winkLink
  obtain ⟨q, hq⟩ : FarTopology.Excision.WinkModel.winkLink.link.Nonempty :=
    ⟨_, (FarTopology.Excision.WinkModel.curve_inter_link.ge (mem_insert _ _)).2⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, _, ⟨q, hq⟩, A₃, g₃, W,
    hW, hC, _, collar, A, g, hl, hr, hp, ?_, ?_⟩
  · exact ⟨_, ⟨(-2, q), ⟨show (-2 : ℝ) < -1 by norm_num, mem_univ _⟩, rfl⟩,
      (-2, q), ⟨mem_univ _, hq⟩, rfl⟩
  · exact ⟨_, ⟨(2, q), ⟨show (1 : ℝ) < 2 by norm_num, mem_univ _⟩, rfl⟩,
      (2, q), ⟨mem_univ _, hq⟩, rfl⟩

end GaugeAnalysis.Excision
