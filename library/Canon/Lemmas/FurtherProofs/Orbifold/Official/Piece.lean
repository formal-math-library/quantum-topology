/-
Products of open sets of times with bifolds of dimension three, in bifolds of dimension four.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Space

/-!
# Product pieces of a bifold

The ends of a bifold cobordism are products of half lines with bifolds of dimension three.  The
charts of the product are some of those of the cobordism, and the metric is a product there.

## Main definitions

* `FurtherProofs.Orbifold.Official.IsPiece`: product pieces.
* `FurtherProofs.Orbifold.Official.IsPiece.map`: the piece as a part of the cobordism.
* `FurtherProofs.Orbifold.Official.IsPullBack`: bundles which are products on a piece.

## Main results

* `InstantonWeb.ProductEnd.isPiece`, `FarTopology.Excision.CylindricalEnd.isPiece`: ends of
  cobordisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S}

/-- The map `c` embeds the product of the times in `T` with a bifold of dimension three.  The charts
`k i` are products with the charts of the latter, and the metric is the product metric. -/
structure IsPiece (g : BifoldMetric A) (g' : BifoldMetric A') (T : Set ℝ) (c : ℝ × M → W)
    (k : A'.Index → A.Index) : Prop where
  isOpen : IsOpen T
  injOn : InjOn c (T ×ˢ univ)
  axes_eq (i : A'.Index) : A.axes (k i) = (A'.axes i).map (Fin.succEmb 3)
  domain_eq (i : A'.Index) : A.domain (k i) = {z | z 0 ∈ T ∧ spacePart z ∈ A'.domain i}
  chart_timeCons (i : A'.Index) {t : ℝ} {x : Coord 3} : t ∈ T → x ∈ A'.domain i →
    A.chart (k i) (timeCons t x) = c (t, A'.chart i x)
  gram_timeCons (i : A'.Index) {t : ℝ} {x : Coord 3} : t ∈ T → x ∈ A'.domain i →
    g.gram (k i) (timeCons t x) = productGram (g'.gram i x)

/-- Times and points of space make up four-dimensional space. -/
def timeEquiv : (ℝ × Coord 3) ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun q := timeCons q.1 q.2
      invFun z := (z 0, spacePart z)
      map_add' q r := by
        ext k
        cases k using Fin.cases <;> rfl
      map_smul' a q := by
        ext k
        cases k using Fin.cases <;> rfl
      left_inv _ := rfl
      right_inv z := by
        ext k
        cases k using Fin.cases <;> rfl }

@[simp]
theorem timeEquiv_apply (q : ℝ × Coord 3) : timeEquiv q = timeCons q.1 q.2 := rfl

/-- The neighbourhoods of a point are the images of those in a chart. -/
theorem nhds_chart {n : ℕ} (B : BifoldAtlas n I W R) (i : B.Index) {x : Coord n}
    (hx : x ∈ B.domain i) : 𝓝 (B.chart i x) = map (B.chart i) (𝓝 x) := by
  refine le_antisymm ?_ ((B.continuousOn_chart i).continuousAt ((B.isOpen_domain i).mem_nhds hx))
  have h := (isOpenMap_chart B i).nhds_le ⟨x, hx⟩
  rw [← map_nhds_subtype_coe_eq_nhds hx ((B.isOpen_domain i).mem_nhds hx), map_map]
  exact h

theorem nhds_timeCons (t : ℝ) (x : Coord 3) :
    𝓝 (timeCons t x) = map (fun q : ℝ × Coord 3 => timeCons q.1 q.2) (𝓝 t ×ˢ 𝓝 x) := by
  rw [← nhds_prod_eq]
  exact (timeEquiv.toHomeomorph.map_nhds_eq (t, x)).symm

namespace IsPiece

variable {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} (h : IsPiece g g' T c k)
include h

theorem timeCons_mem {i : A'.Index} {t : ℝ} {x : Coord 3} (ht : t ∈ T)
    (hx : x ∈ A'.domain i) : timeCons t x ∈ A.domain (k i) := by
  rw [h.domain_eq]
  exact ⟨ht, hx⟩

/-- The piece is open, with the topology of the product. -/
theorem nhds_eq {t : ℝ} (ht : t ∈ T) (m : M) : 𝓝 (c (t, m)) = map c (𝓝 (t, m)) := by
  obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
  have h1 : 𝓝 (t, A'.chart i x) = map (fun q => (q.1, A'.chart i q.2)) (𝓝 t ×ˢ 𝓝 x) := by
    rw [nhds_prod_eq, nhds_chart A' i hx, Filter.prod_map_right]
    rfl
  rw [← h.chart_timeCons i ht hx, nhds_chart A (k i) (h.timeCons_mem ht hx), nhds_timeCons, map_map,
    h1, map_map]
  refine map_congr ?_
  have h1 : ∀ᶠ s in 𝓝 t, s ∈ T := h.isOpen.mem_nhds ht
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ A'.domain i := (A'.isOpen_domain i).mem_nhds hx
  filter_upwards [h1.prod_mk h2] with q hq
  exact h.chart_timeCons i hq.1 hq.2

variable [Nonempty M]

/-- The piece as a part of the bifold. -/
def map : OpenPartialHomeomorph (ℝ × Bifold A') (Bifold A) :=
  have h1 : IsOpen (T ×ˢ (univ : Set M)) := h.isOpen.prod isOpen_univ
  OpenPartialHomeomorph.ofContinuousOpenRestrict (X := ℝ × M) (Y := W)
    (h.injOn.toPartialEquiv c (T ×ˢ univ))
    (fun q hq => (show Tendsto c (𝓝 q) (𝓝 (c q)) from (h.nhds_eq hq.1 q.2).ge).mono_left
      nhdsWithin_le_nhds)
    (IsOpenMap.of_nhds_le fun q => ((h.nhds_eq q.2.1 q.1.2).trans ((congrArg (Filter.map c)
      (map_nhds_subtype_coe_eq_nhds q.2 (h1.mem_nhds q.2)).symm).trans Filter.map_map)).le) h1

theorem coe_map : (h.map : ℝ × M → W) = c := rfl

theorem source_map : h.map.source = T ×ˢ univ := rfl

end IsPiece

/-- On the product of the times in `T` with a bifold of dimension three the bundle `P` is the
pull-back of the bundle `Q`. -/
def IsPullBack (P : BifoldBundle A) (Q : BifoldBundle A') (T : Set ℝ) (k : A'.Index → A.Index) :
    Prop :=
  ∀ i j x y, A'.IsRegularPoint i x → A'.IsRegularPoint j y → A'.chart i x = A'.chart j y →
    ∀ t ∈ T, P.transition (k i) (k j) (timeCons t x) (timeCons t y) = Q.transition i j x y

end FurtherProofs.Orbifold.Official

open FurtherProofs.Orbifold.Official

/-- The ends of a cobordism between webs are product pieces. -/
theorem InstantonWeb.ProductEnd.isPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
    {S : Set M} {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ}
    (e : ProductEnd g g₃ T) (hT : IsOpen T) : IsPiece g g₃ T id e.index where
  isOpen := hT
  injOn := injOn_id _
  axes_eq := e.axes_index
  domain_eq := e.domain_index
  chart_timeCons i _ _ ht hx := e.chart_index i _ ht _ hx
  gram_timeCons i _ _ ht hx := e.gram_index i _ ht _ hx

/-- The ends of a bifold cobordism are product pieces. -/
theorem FarTopology.Excision.CylindricalEnd.isPiece {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {c : ℝ × M → W}
    {T : Set ℝ} (e : FarTopology.Excision.CylindricalEnd g g₃ c T) : IsPiece g g₃ T c e.index where
  isOpen := by
    obtain ⟨r, rfl | rfl⟩ := e.isHalfLine
    · exact isOpen_Iio
    · exact isOpen_Ioi
  injOn := e.injOn
  axes_eq := e.axes_index
  domain_eq := e.domain_index
  chart_timeCons i _ _ ht hx := e.chart_index i _ ht _ hx
  gram_timeCons i _ _ ht hx := e.gram_index i _ ht _ hx
