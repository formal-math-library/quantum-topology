/-
Closed surfaces with coloured marked points.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Graph

/-!
# Coloured surfaces

The objects of the category on which a graph HQFT is defined are closed surfaces with marked points,
in which coloured `G`-graphs end.  A marked point has a sign and a tangent direction, which are
given here by a tile in the surface, as the strata of a ribbon graph are given by boxes.

## Main definitions

* `FurtherTheorems.GraphHQFT.TiledSurface`: closed surfaces with marked points and a map to `X`.
* `FurtherTheorems.GraphHQFT.TiledSurface.degree`: the element of `G` of a track of a marked point.
* `FurtherTheorems.GraphHQFT.LabelledSurface`: marked surfaces with coloured marked points.
* `FurtherTheorems.GraphHQFT.LabelledSurface.DisjointUnion`: disjoint unions of coloured surfaces.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The unit tile `[0, 1] × [-1, 1]`. -/
def unitTile : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-1) 1

/-- The standard orientation of the plane. -/
def planeOrientation : Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))) :=
  ((Module.Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- The map `f` embeds the unit tile into the surface `M`: near the tile it is a smooth embedding.
It reverses the orientation if `ε` is `true` and preserves it otherwise. -/
def IsTile (M : PointedClosedManifold.{0} 2) (ε : Bool) (f : ℝ × ℝ → M.M) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ unitTile ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U ∧ InjOn f U ∧
    ∀ q ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      (bif ε then -M.orientation.toOrientation else M.orientation.toOrientation) f q

/-- A **marked surface** over the pointed space `(X, x)`: a closed oriented surface with one base
point in each component, finitely many marked points away from the base points, each with a sign and
a tangent direction, and a map to `X`, off the marked points, that sends the base points to `x`.

A marked point is the middle `(1/2, 0)` of a tile `[0, 1] × [-1, 1]` in the surface, its tangent
direction is the second coordinate, and the tile has the orientation of the surface if the sign is
`-`, the opposite one if it is `+`.  The tiles are disjoint. -/
structure TiledSurface (X : Type v') [TopologicalSpace X] (x : X) extends
    PointedClosedManifold.{0} 2 where
  /-- The number of marked points. -/
  marks : ℕ
  /-- The signs of the marked points. -/
  sign : Fin marks → Bool
  /-- The tile around a marked point. -/
  tile : Fin marks → ℝ × ℝ → M
  isTile : ∀ a, IsTile toPointedClosedManifold (sign a) (tile a)
  tile_disjoint : ∀ a b, a ≠ b → Disjoint (tile a '' unitTile) (tile b '' unitTile)
  mark_notMem : ∀ a, tile a (1 / 2, 0) ∉ basepoints
  /-- The map to `X` off the marked points, which sends the base points to `x`. -/
  charMap : BasedMap X x ↥{m | ∀ a, tile a (1 / 2, 0) ≠ m} (Subtype.val ⁻¹' basepoints)

namespace TiledSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} (M : TiledSurface X x)

/-- The surface without its marked points. -/
abbrev Off : Type :=
  ↥{m : M.M | ∀ a, M.tile a (1 / 2, 0) ≠ m}

/-- The base points. -/
abbrev Point : Type :=
  {p : M.Off // (p : M.M) ∈ M.basepoints}

theorem injOn_tile (a : Fin M.marks) : InjOn (M.tile a) unitTile := by
  obtain ⟨U, -, hU, -, hi, -⟩ := M.isTile a
  exact hi.mono hU

theorem continuousOn_tile (a : Fin M.marks) : ContinuousOn (M.tile a) unitTile := by
  obtain ⟨U, -, hU, hs, -⟩ := M.isTile a
  exact hs.continuousOn.mono hU

/-- A tile contains no marked point but its middle. -/
theorem tile_ne (a : Fin M.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) (h : q ≠ (1 / 2, 0))
    (b : Fin M.marks) : M.tile b (1 / 2, 0) ≠ M.tile a q := by
  have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  by_cases hb : b = a
  · subst hb
    exact fun e => h (M.injOn_tile b hc hq e).symm
  · exact (M.tile_disjoint b a hb).ne_of_mem (mem_image_of_mem _ hc) (mem_image_of_mem _ hq)

/-- The marked point `a` pushed along its tangent direction. -/
def pushed (a : Fin M.marks) : M.Off :=
  ⟨M.tile a (1 / 2, 1), M.tile_ne a ⟨by norm_num, by norm_num⟩ (by simp)⟩

/-- The loop around a marked point that starts at the pushed point and goes first to the left, like
`RibbonGraph.meridian`.  It follows the orientation around a point of sign `-`, and runs against it
around one of sign `+`. -/
def loop (a : Fin M.marks) : Path (M.pushed a) (M.pushed a) where
  toFun s := ⟨M.tile a (1 / 2 - Real.sin (2 * Real.pi * s) / 2, Real.cos (2 * Real.pi * s)),
    M.tile_ne a ⟨(FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s).1,
      (FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s).2.2⟩ fun h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : Real.sin (2 * Real.pi * s) = 0 := by simpa using h₁
      have h₂ : Real.cos (2 * Real.pi * s) = 0 := h₂
      simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)⟩
  continuous_toFun := ((M.continuousOn_tile a).comp_continuous
    (f := fun s : I => (1 / 2 - Real.sin (2 * Real.pi * s) / 2, Real.cos (2 * Real.pi * s)))
      (by fun_prop) fun s => ⟨(FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s).1,
      (FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s).2.2⟩).subtype_mk _
  source' := by simp [pushed]
  target' := by simp [pushed]

/-- A track of a marked point: a homotopy class of paths off the marked points from a base point to
the pushed point. -/
abbrev Track (p : M.Point) (a : Fin M.marks) : Type :=
  Path.Homotopic.Quotient p.1 (M.pushed a)

variable {M} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element `μ_γ` of `G` of a track `γ` of a marked point: the image in `X` of the track, the
loop around the marked point, and the track back. -/
def degree {p : M.Point} {a : Fin M.marks} (γ : M.Track p a) : G :=
  φ (.op (FundamentalGroup.fromPath ((((γ.trans (.mk (M.loop a))).trans γ.symm).map
    M.charMap.1).cast (M.charMap.2 p.1 p.2).symm (M.charMap.2 p.1 p.2).symm)))

/-- The surface alone, as a manifold over a point. -/
def bare (M : TiledSurface X x) : XManifold.{0} PUnit.{1} PUnit.unit 2 where
  toPointedClosedManifold := M.toPointedClosedManifold
  charMap := ContinuousMap.const _ PUnit.unit
  charMap_basepoint _ _ := rfl

end TiledSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A **coloured surface**: a marked surface with a colouring of its marked points by the crossed
category `S`.  The colouring is given by one track `γ_a` of every marked point `a` and an object of
the degree `μ_{γ_a}`, the colour of this track. -/
structure LabelledSurface (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) extends
    TiledSurface X x where
  /-- The chosen track of a marked point, with its base point. -/
  track : ∀ a, (p : toTiledSurface.Point) × toTiledSurface.Track p a
  /-- The colour of this track. -/
  colour : Fin marks → C
  colour_mem : ∀ a, S.grading.component (TiledSurface.degree φ (track a).2) (colour a)

/-- The map `j` carries the class `γ` of paths to the class `γ'`. -/
def Carries {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {A : Set V} {B : Set W}
    (j : V → W) {a b : A} {a' b' : B} (γ : Path.Homotopic.Quotient a b)
    (γ' : Path.Homotopic.Quotient a' b') : Prop :=
  ∃ (δ : Path a b) (δ' : Path a' b'), .mk δ = γ ∧ .mk δ' = γ' ∧ ∀ s, (δ' s : W) = j (δ s)

namespace LabelledSurface

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The inclusion `i` carries the map to `X`, the marked points with their tiles, the tracks and the
colours of the coloured surface `M` to those of the coloured surface `L`. -/
def IsPart (M L : LabelledSurface S φ) (i : M.M → L.M) : Prop :=
  (∀ (m : M.Off) h, L.charMap.1 ⟨i m.1, h⟩ = M.charMap.1 m) ∧
  (∀ b, L.tile b (1 / 2, 0) ∈ range i → ∃ a, L.tile b (1 / 2, 0) = i (M.tile a (1 / 2, 0))) ∧
  ∀ a, ∃ b, EqOn (L.tile b) (i ∘ M.tile a) unitTile ∧ Carries i (M.track a).2 (L.track b).2 ∧
    L.colour b = M.colour a

/-- The coloured surface `L` is the **disjoint union** of the coloured surfaces `M` and `N`. -/
structure DisjointUnion (M N L : LabelledSurface S φ) extends
    toManifoldUnion : M.bare.DisjointUnion N.bare L.bare where
  isPart_i : M.IsPart L i
  isPart_j : N.IsPart L j

end LabelledSurface

end FurtherTheorems.GraphHQFT
