import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartModel
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneGroup

/-!
# Open subsets of families of super Euclidean surfaces

The projection of a family of super Euclidean surfaces is an open map, and an open subset of the
total space is again a family.

## Main definitions

* `FurtherTheory.EuclideanFamily.sub Y U`: the open subset `U` of the family `Y`, with its inclusion
  `subIncl`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {M N S : CSManifold.{u}}

/-- The projection to the parameters maps open sets in the domain of a chart to open sets. -/
theorem PlaneChart.IsOpenEmbedding.isOpen_image {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {W : Opens M.space} (hW : W ≤ c.domain) : IsOpen (p '' W) := by
  have h : p '' W = Prod.fst '' (c.position p '' {y | y.1 ∈ W}) := by
    rw [image_image]
    ext s
    exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, hW hy⟩, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y.1, hy, e⟩⟩
  rw [h]
  exact isOpenMap_fst _
    (hc.isOpenEmbedding_position.isOpenMap _ (W.2.preimage continuous_subtype_val))

/-- A morphism to the parameters and a point of the plane, whose values are those of points of the
open set `U`, come from exactly one morphism to the domain of the chart; its values lie in `U`. -/
theorem PlaneChart.IsOpenEmbedding.existsUnique_hom {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {U : Opens M.space} {T : CSManifold.{u}} {f : Hom T S}
    {m : PlanePoint T ⊤} (h : ∀ t, ∃ y ∈ U, y ∈ c.domain ∧ p y = f t ∧
      ∃ w, M.HasValue c.coords.z y w ∧ T.HasValue m.z t w) :
    ∃ g : Hom T M, (∀ t, g t ∈ U) ∧ ((∀ t, g t ∈ c.domain) ∧ p.comp g = f ∧
      c.coords.pullback g = m.restrict le_top) ∧ ∀ g' : Hom T M, (∀ t, g' t ∈ c.domain) →
        p.comp g' = f → c.coords.pullback g' = m.restrict le_top → g' = g := by
  have he := hc.isOpenEmbedding_position
  obtain ⟨O, hO, hcO, huniv⟩ := hc
  obtain ⟨g, ⟨hg, hgp, hgm⟩, hu⟩ := huniv T f m fun t => by
    obtain ⟨y, -, hyc, hp, w, hw, hmw⟩ := h t
    obtain ⟨w', hw', hwO⟩ := hcO y hyc
    exact ⟨w, hmw, by rwa [← hp, hw.unique hyc hw']⟩
  refine ⟨g, fun t => ?_, ⟨hg, hgp, hgm⟩, fun g' h₁ h₂ h₃ => hu g' ⟨h₁, h₂, h₃⟩⟩
  obtain ⟨y, hy, hyc, hp, w, hw, hmw⟩ := h t
  obtain ⟨w', hw'⟩ := exists_hasValue (hg t) c.coords.z
  have e := hw'.pullback g
  have ht : t ∈ Opens.comap g.toContinuousMap c.domain := hg t
  rw [show g.pullback c.domain c.coords.z = _ from congrArg PlanePoint.z hgm] at e
  obtain rfl := e.unique ht (hmw.restrict le_top ht)
  have e' : p (g t) = f t := congrArg (fun k : Hom T S => k t) hgp
  have hy' : (⟨y, hyc⟩ : c.domain) = ⟨g t, hg t⟩ := he.injective (by
    rw [c.position_eq (p := p) ⟨y, hyc⟩ hw, c.position_eq (p := p) ⟨g t, hg t⟩ hw', e', hp])
  have hy'' : y = g t := congrArg Subtype.val hy'
  exact hy'' ▸ hy

/-- Charts that are open embeddings remain so on open subsets. -/
theorem PlaneChart.IsOpenEmbedding.pullback {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {g : Hom N M} {U : Opens M.space} (hg : g.IsIsoOnto U) :
    (c.pullback g).IsOpenEmbedding (p.comp g) := by
  refine ⟨c.position p '' {y | y.1 ∈ U},
    hc.isOpenEmbedding_position.isOpenMap _ (U.2.preimage continuous_subtype_val),
    fun x hx => ?_, fun T f m h => ?_⟩
  · obtain ⟨w, hw⟩ := exists_hasValue (show g x ∈ c.domain from hx) c.coords.z
    exact ⟨w, hw.pullback g, ⟨g x, hx⟩, hg.1 x, c.position_eq _ hw⟩
  · obtain ⟨k, hkU, hk, hu⟩ := hc.existsUnique_hom (U := U) (f := f) (m := m) fun t => by
      obtain ⟨w, hw, y, hy, hyw⟩ := h t
      obtain ⟨w', hw'⟩ := exists_hasValue y.2 c.coords.z
      rw [c.position_eq y hw', Prod.mk.injEq] at hyw
      exact ⟨y.1, hy, y.2, hyw.1, w, hyw.2 ▸ hw', hw⟩
    obtain ⟨j, rfl, hj⟩ := hg.2 T k hkU
    exact ⟨j, hk, fun j' h' => hj j' (hu _ h'.1 h'.2.1 h'.2.2)⟩

namespace EuclideanFamily

/-- The projection of a family is an open map. -/
theorem isOpenMap_proj (Y : EuclideanFamily S) : IsOpenMap Y.proj := fun U hU => by
  have h : Y.proj '' U = ⋃ c ∈ Y.atlas, Y.proj '' (⟨U, hU⟩ ⊓ c.domain : Opens Y.total.space) := by
    rw [← image_iUnion₂]
    refine congrArg _ (subset_antisymm (fun y hy => ?_) (iUnion₂_subset fun c _ x hx => hx.1))
    obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
    exact mem_biUnion hc ⟨hy, hyc⟩
  rw [h]
  exact isOpen_biUnion fun c hc => (Y.isOpenEmbedding c hc).isOpen_image inf_le_right

/-- An open subset of a family. -/
def sub (Y : EuclideanFamily S) (U : Opens Y.total.space) : EuclideanFamily S where
  total := Y.total.sub U
  proj := Y.proj.comp (Y.total.incl U)
  atlas := (fun c => c.pullback (Y.total.incl U)) '' Y.atlas
  isOpenEmbedding := by
    rintro _ ⟨c, hc, rfl⟩
    exact (Y.isOpenEmbedding c hc).pullback (isIsoOnto_incl _ U)
  exists_chart y := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y.1
    exact ⟨_, ⟨c, hc, rfl⟩, hy⟩
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy hy'
    exact (Y.isometricAt c hc c' hc' y.1 hy hy').pullback (p := Y.proj) (f := .id S)
      (φ := Y.total.incl U) rfl

/-- The inclusion of an open subset of a family. -/
def subIncl (Y : EuclideanFamily S) (U : Opens Y.total.space) : Isometry (.id S) (Y.sub U) Y where
  map := Y.total.incl U
  proj_comp := rfl
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ c' hc' y hy hy'
    exact (Y.isometricAt c hc c' hc' y.1 hy hy').pullback (p := Y.proj) (f := .id S)
      (φ := Y.total.incl U) rfl

/-- An isometry with values in an open subset, as an isometry to this subset. -/
def Isometry.lift {S' : CSManifold.{u}} {f : Hom S' S} {Y' : EuclideanFamily S'}
    {Y : EuclideanFamily S} (φ : Isometry f Y' Y) {X : Opens Y.total.space}
    (h : ∀ y, φ.map y ∈ X) : Isometry f Y' (Y.sub X) where
  map := φ.map.lift h
  proj_comp := (congrArg Y.proj.comp (incl_comp_lift φ.map h)).trans φ.proj_comp
  isometricAt := by
    rintro c' hc' _ ⟨c, hc, rfl⟩ y hy hy'
    exact (congrArg (fun k : Hom Y'.total Y.total =>
      PlaneChart.IsometricAt Y'.proj c' (c.pullback k) y) (incl_comp_lift φ.map h)).mpr
        (φ.isometricAt c' hc' c hc y hy hy')

end EuclideanFamily

end FurtherTheory

end
