/-
Marked bundles over a cobordism which consists of two others.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts

/-!
# Marked bundles over a composite

A marked bundle over a composite of two cobordisms may consist of marked bundles over these and of
the pull-back of a marked bundle on the neck.

## Main definitions

* `InstantonWeb.MarkedConnection.SameBundle`: marked connections on one marked bundle.
* `FurtherProofs.FoamMaps.IsMarkedPullBack`: marked bundles which are products on a piece.
* `FurtherProofs.FoamMaps.Composite.IsJoined`: marked bundles over a composite which consist of
  others.
-/

open scoped Manifold ContDiff
open Set Function InstantonWeb
open FurtherProofs.Orbifold.Official (IsPullBack IsLiftPullBack)

noncomputable section

/-- The marked connections have isomorphic marked bundles. -/
def InstantonWeb.MarkedConnection.SameBundle {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}
    (c c' : MarkedConnection A U w) : Prop :=
  ∃ τ, c.bundle.IsBundleIso c'.bundle τ ∧ c.spin.IsCompatible c'.spin (U \ (S ∪ w)) τ

namespace FurtherProofs.FoamMaps

section Parts

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S U w : Set W} {A : BifoldAtlas n I W S} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] {S' U' w' : Set W'}
  {A' : BifoldAtlas n I' W' S'}

/-- In the charts `k i` the marked bundle of `c` is that of `c'`. -/
structure IsMarkedPart (c' : MarkedConnection A' U' w') (c : MarkedConnection A U w)
    (k : A'.Index → A.Index) : Prop where
  transition_eq (i j : A'.Index) {x y : Coord n} : A'.IsRegularPoint i x →
    A'.IsRegularPoint j y → A'.chart i x = A'.chart j y →
      c.bundle.transition (k i) (k j) x y = c'.bundle.transition i j x y
  mem_pieces {p : A'.Index × Set (Coord n)} : p ∈ c'.spin.pieces → (k p.1, p.2) ∈ c.spin.pieces
  lift_eq {p q : A'.Index × Set (Coord n)} : p ∈ c'.spin.pieces → q ∈ c'.spin.pieces →
    ∀ x ∈ p.2, ∀ y ∈ q.2, A'.chart p.1 x = A'.chart q.1 y →
      c.spin.lift (k p.1, p.2) (k q.1, q.2) x y = c'.spin.lift p q x y

end Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section PullBack

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {S₄ U₄ w₄ : Set W} {A₄ : BifoldAtlas 4 I' W S₄}

/-- On the product with the times in `T` the marked bundle of `c` is the pull-back of that of
`α`. -/
def IsMarkedPullBack (c : MarkedConnection A₄ U₄ w₄) (α : MarkedConnection A U w) (T : Set ℝ)
    (k : A.Index → A₄.Index) : Prop :=
  IsPullBack c.bundle α.bundle T k ∧ IsLiftPullBack c.spin α.spin T k

end PullBack

variable {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃}

/-- The marked bundle of `c` over the composite `Z` consists of those of `c₁` over `X` and `c₂` over
`Y`, and on the neck it is the pull-back of that of `β`.  The frames on the neck are those on the
ends of `X` and `Y`. -/
structure Composite.IsJoined (h : Composite X Y Z) (c₁ : MarkedConnection X.atlas U₁ w₁)
    (β : MarkedConnection A' U' w') (c₂ : MarkedConnection Y.atlas U₂ w₂)
    (c : MarkedConnection Z.atlas U₃ w₃) : Prop where
  isMarkedPart_early : IsMarkedPart c₁ c fun i => h.index (.inl i)
  isMarkedPart_late : IsMarkedPart c₂ c fun i => h.index (.inr (.inl i))
  isMarkedPullBack : IsMarkedPullBack c β (Ioo (-1) 1) fun i => h.index (.inr (.inr i))
  transition_early (i : A'.Index) {s : ℝ} {x : Coord 3} : s ∈ Ioo (-1) 0 → A'.IsRegularPoint i x →
    c.bundle.transition (h.index (.inr (.inr i))) (h.index (.inl (X.right.index i))) (timeCons s x)
      (timeCons (1 - s⁻¹) x) = 1
  transition_late (i : A'.Index) {s : ℝ} {x : Coord 3} : s ∈ Ioo 0 1 → A'.IsRegularPoint i x →
    c.bundle.transition (h.index (.inr (.inr i))) (h.index (.inr (.inl (Y.left.index i))))
      (timeCons s x) (timeCons (-s⁻¹) x) = 1

end FurtherProofs.FoamMaps
