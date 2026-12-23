/-
The data from which the first stage of the algorithm for nice diagrams is built.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.CornerProfile
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.EndCollarsDouble
import Canon.Lemmas.Sutured.Decomposition.DoubledRegion

/-!
# Straight ends, doubled collars and rows of corners

Near the ends of the surface the edges of a region are straightened to lines of constant angle.
The surface is doubled along its collars, and each edge continues to a closed curve of the double.
Over the angles at which the region reaches the end it is bounded by rows of short closed curves
of the two kinds, which cross each other and the lines of the other kind only.

## Main definitions

* `FarFloer.Sutured.StraightEnds`: collars in which the edges are lines.
* `FarFloer.Sutured.DoubledCollars`, `FarFloer.Sutured.DoubledCollars.completed`: the double and
  the completed edges.
* `FarFloer.Sutured.CornerLayout`: the short curves over one end.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

/-- The edges of one kind: `A` for `true`, `B` for `false`. -/
def edgeOf {S : Type} [TopologicalSpace S] (C : _root_.Sutured.SurfaceCut S) (c : Bool) : Set S :=
  bif c then C.edgeA else C.edgeB

/-- Two points of a band at the same depth with angles that differ by turns. -/
def SamePoint (z w : ℂ) : Prop := z.re = w.re ∧ Circle.exp z.im = Circle.exp w.im

/-- The band of depths between `-1` and `1`. -/
def bandStrip : Set ℂ := {z | |z.re| < 1}

theorem isOpen_bandStrip : IsOpen bandStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

theorem collarStrip_subset_bandStrip : Surface.collarStrip ⊆ bandStrip := fun _ hz =>
  abs_lt.2 ⟨by linarith [hz.1], hz.2⟩

/-- Collars of the ends in which the edges of a cut are lines of constant angle, with the angles
at which the region reaches each end. -/
structure StraightEnds {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (C : _root_.Sutured.SurfaceCut S) (ι : Type) where
  /-- The collars. -/
  collars : Surface.EndCollars S ι
  /-- The angles of the lines of each kind. -/
  line : Bool → ι → Finset ℝ
  /-- Different lines have different points of the circle. -/
  injOn : ∀ i, InjOn Circle.exp (↑(line false i) ∪ ↑(line true i) : Set ℝ)
  /-- The two kinds have different angles. -/
  disjoint_line : ∀ i, Disjoint (line false i) (line true i)
  /-- The angles inside the region. -/
  inside : ι → Set ℝ
  /-- They form an open set. -/
  isOpen_inside : ∀ i, IsOpen (inside i)
  /-- It is periodic. -/
  periodic_inside : ∀ i θ, θ + 2 * Real.pi ∈ inside i ↔ θ ∈ inside i
  /-- It is bounded by the lines. -/
  frontier_inside : ∀ i θ, θ ∈ frontier (inside i) ↔
    ∃ c, ∃ a ∈ line c i, Circle.exp θ = Circle.exp a
  /-- Each line has the inside on one side only. -/
  interior_closure_inside : ∀ i, interior (closure (inside i)) = inside i
  /-- In the collars the edges are the lines. -/
  mem_edge : ∀ c i, ∀ z ∈ Surface.collarStrip,
    collars.map i z ∈ edgeOf C c ↔ ∃ a ∈ line c i, Circle.exp z.im = Circle.exp a
  /-- In the collars the region consists of the angles inside and the lines. -/
  mem_region : ∀ i, ∀ z ∈ Surface.collarStrip,
    collars.map i z ∈ C.region ↔ z.im ∈ closure (inside i)
  /-- The edges are regular zero sets, with the region on the non-negative side. -/
  regular : ∀ c, ∀ p ∈ edgeOf C c, ∃ (V : Set S) (g : S → ℝ), IsOpen V ∧ p ∈ V ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g V ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g p ≠ 0 ∧
    ∀ q ∈ V, (q ∈ edgeOf C c ↔ g q = 0) ∧ (q ∈ C.region ↔ 0 ≤ g q)
  /-- Every component of the edges reaches an end. -/
  meets_below : ∀ c, ∀ p ∈ edgeOf C c, ∀ a ∈ Ioc (0 : ℝ) 1,
    (connectedComponentIn (edgeOf C c) p ∩ collars.below a).Nonempty

/-- A surface glued to a copy of itself along its collars: the copy `j`, the exchange `τ` and the
bands in which the collars continue to negative depths. -/
structure DoubledCollars {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
    (K : Surface.EndCollars S ι) (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  /-- The copy of the surface. -/
  j : S → Y
  /-- The exchange of the two copies. -/
  τ : Y → Y
  /-- The bands. -/
  band : ι → ℂ → Y
  /-- The copy is open. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- It is smooth. -/
  contMDiff_j : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j
  /-- It preserves orientation. -/
  det_j_pos : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j p : ℂ →L[ℝ] ℂ).det
  /-- The exchange is an involution. -/
  involutive : Involutive τ
  /-- It is smooth. -/
  contMDiff_τ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ τ
  /-- At positive depths a band is the collar. -/
  band_eq : ∀ i, ∀ z ∈ Surface.collarStrip, band i z = j (K.map i z)
  /-- The bands are smooth. -/
  contMDiffOn_band : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (band i) bandStrip
  /-- They preserve orientation. -/
  det_band_pos : ∀ i, ∀ z ∈ bandStrip,
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (band i) z : ℂ →L[ℝ] ℂ).det
  /-- The exchange reflects the bands. -/
  τ_band : ∀ i, ∀ z ∈ bandStrip, τ (band i z) = band i (-conj z)
  /-- The bands are disjoint and injective up to turns. -/
  band_eq_iff : ∀ i i', ∀ z ∈ bandStrip, ∀ w ∈ bandStrip,
    band i z = band i' w ↔ i = i' ∧ SamePoint z w
  /-- The two copies are disjoint. -/
  notMem_range : ∀ p, τ (j p) ∉ range j
  /-- The copies and the middle lines of the bands cover everything. -/
  cover : ∀ y, y ∈ range j ∨ τ y ∈ range j ∨ ∃ i, ∃ θ : ℝ, band i (θ * Complex.I) = y

/-- Every surface with collars has such a double, which is compact. -/
theorem exists_doubledCollars {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [SecondCountableTopology S] {ι : Type} [Finite ι] (K : Surface.EndCollars S ι) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y), Nonempty (DoubledCollars K Y) := by
  obtain ⟨Y, hT, hC, hR, hK, j, τ, band, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_endCollarsDouble K
  exact ⟨Y, hT, hC, hR, hK, ⟨j, τ, band, h1, h2, h3, h4, h5, h6, h7, fun i z hz => h8 i z hz,
    fun i z hz => h9 i z hz, fun i i' z hz w hw => h10 i i' z w hz hw, h11, h12⟩⟩

/-- The completion of edges with straight ends: both copies and the points between them. -/
def DoubledCollars.completed {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
    {K : Surface.EndCollars S ι} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (d : DoubledCollars K Y) (e : ι → Finset ℝ) (E : Set S) : Set Y :=
  d.j '' E ∪ d.τ '' (d.j '' E) ∪ {y | ∃ i, ∃ a ∈ e i, d.band i (a * Complex.I) = y}

/-- Short closed curves of the two kinds over one end, with the dip above them: they cross only
each other and lines of the other kind, and follow the dip over the angles inside. -/
structure CornerLayout (line : Bool → Finset ℝ) (inside : Set ℝ) where
  /-- The dip. -/
  dip : ℝ → ℝ → ℝ
  /-- It is a dip. -/
  isDip : IsDip dip
  /-- It vanishes at the lines. -/
  dip_line : ∀ c, ∀ a ∈ line c, dip 0 a = 0
  /-- The number of curves of each kind. -/
  num : ℕ
  /-- The curves in the coordinates of a band. -/
  curve : Bool → Fin num → ℝ → ℂ
  /-- They are closed. -/
  periodic : ∀ c j, Periodic (curve c j) (2 * Real.pi)
  /-- They are smooth. -/
  contDiff : ∀ c j, ContDiff ℝ ∞ (curve c j)
  /-- They are immersed. -/
  deriv_ne_zero : ∀ c j s, deriv (curve c j) s ≠ 0
  /-- They stay below the dip and above the depth `-3/8`. -/
  re_mem : ∀ c j s, -(3 / 8) < (curve c j s).re ∧
    (curve c j s).re ≤ dip 0 (curve c j s).im / 8
  /-- Each kind is embedded and disjoint. -/
  injective : ∀ c j j' s t, SamePoint (curve c j s) (curve c j' t) →
    j = j' ∧ Circle.exp s = Circle.exp t
  /-- The two kinds are transverse. -/
  crosses : ∀ j j' s t, SamePoint (curve false j s) (curve true j' t) →
    (conj (deriv (curve false j) s) * deriv (curve true j') t).im ≠ 0
  /-- A curve crosses lines of the other kind only, transversally. -/
  line_cross : ∀ c c' j s, ∀ a ∈ line c', Circle.exp (curve c j s).im = Circle.exp a →
    c' = !c ∧ (deriv (curve c j) s).im ≠ 0
  /-- Curves of equal number meet. -/
  meet : ∀ j, ∃ s t, SamePoint (curve false j s) (curve true j t)
  /-- Over the closure of the inside the dip is covered by the curves. -/
  cover : ∀ θ ∈ closure inside, ∃ c j s,
    (curve c j s).re = dip 0 θ / 8 ∧ Circle.exp (curve c j s).im = Circle.exp θ

end FarFloer.Sutured

end
