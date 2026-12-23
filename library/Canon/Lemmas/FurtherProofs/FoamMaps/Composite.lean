/-
Cobordisms which consist of two others.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece

/-!
# Composites of cobordisms of bifolds

A cobordism of bifolds may consist of two others: the later end of the first and the earlier end of
the second are the two sides of a neck.

## Main definitions

* `FurtherProofs.FoamMaps.IsPart`: a bifold which is a part of another one.
* `FurtherProofs.FoamMaps.IsStacked`: sets in the composite.
* `FurtherProofs.FoamMaps.Composite`: a cobordism which consists of two others.
-/

open scoped Manifold ContDiff
open Set Function InstantonWeb
open FurtherProofs.Orbifold.Official (IsPiece)

noncomputable section

namespace FurtherProofs.FoamMaps

section Parts

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] {S' : Set W'}

/-- The bifold `A'` is a part of the bifold `A`: the map `j` carries its charts to the charts
`k i`. -/
structure IsPart (A' : BifoldAtlas n I' W' S') (A : BifoldAtlas n I W S) (j : W' → W)
    (k : A'.Index → A.Index) : Prop where
  injective : Injective j
  axes_eq (i : A'.Index) : A.axes (k i) = A'.axes i
  domain_eq (i : A'.Index) : A.domain (k i) = A'.domain i
  chart_eq (i : A'.Index) {x : Coord n} : x ∈ A'.domain i → A.chart (k i) x = j (A'.chart i x)

end Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The set `R` consists of the set `R₁` before the time `τ` and of the set `R₂` after it, in the
times given by `l` and `r`; at the time `τ` it is `R'`. -/
def IsStacked (l r : ℝ → ℝ) (τ : ℝ) (R₁ : Set (ℝ × M)) (R' : Set M) (R₂ R : Set (ℝ × M)) : Prop :=
  Prod.map l id ⁻¹' R = R₁ ∧ Prod.map r id ⁻¹' R = R₂ ∧ {y | (τ, y) ∈ R} = R'

variable {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}

/-- The cobordism `Z` consists of the cobordisms `X` and `Y`, with a neck between them on which the
metric is a product.  In the times of the neck the end of `X` runs from `-1` to `0` and that of `Y`
from `0` to `1`. -/
structure Composite (X : CylinderCobordism g π g' π' S₁ U₁ w₁)
    (Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂) (Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃)
    where
  /-- The times of the first part. -/
  early : ℝ → ℝ
  /-- The times of the second part. -/
  late : ℝ → ℝ
  /-- The times of the neck. -/
  middle : ℝ → ℝ
  /-- The charts are those of the two parts and of the neck. -/
  index : X.atlas.Index ⊕ Y.atlas.Index ⊕ A'.Index ≃ Z.atlas.Index
  isPart_early : IsPart X.atlas Z.atlas (Prod.map early id) fun i => index (.inl i)
  isPart_late : IsPart Y.atlas Z.atlas (Prod.map late id) fun i => index (.inr (.inl i))
  isPiece_middle : IsPiece Z.metric g' (Ioo (-1) 1) (Prod.map middle id) fun i =>
    index (.inr (.inr i))
  index_left (i : A.Index) : Z.left.index i = index (.inl (X.left.index i))
  index_right (i : A''.Index) : Z.right.index i = index (.inr (.inl (Y.right.index i)))
  range_early : range early = Iio (middle 0)
  range_late : range late = Ioi (middle 0)
  early_eq {t : ℝ} : 2 < t → early t = middle (-(t - 1)⁻¹)
  late_eq {t : ℝ} : t < -1 → late t = middle (-t⁻¹)
  isStacked_marking : IsStacked early late (middle 0) U₁ U' U₂ U₃
  isStacked_dual : IsStacked early late (middle 0) w₁ w' w₂ w₃

end FurtherProofs.FoamMaps
