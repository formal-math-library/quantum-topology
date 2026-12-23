/-
Tubes between components of a link, and links over curves in a plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Surfaces

/-!
# Tubes between components of a link

Two strands of a link are joined by a band and separated again: the surface of this motion has a
tube.  Let the link consist of curves in a plane and of a link which passes over the plane.  Tubes
from the marked points of the curves to one circle of the other link act on the groups.

## Main definitions

* `FurtherProofs.SingularCube.tubeSurface β L`: the surface of a tube.
* `FurtherProofs.SingularCube.LinkGroups.IsGrading`: degrees of the elements of the groups.
* `FurtherProofs.SingularCube.LinkGroups.IsTubeAction`: the maps of one tube for many links.
* `FurtherProofs.SingularCube.LinkGroups.HasTubes`: tubes to one circle act.
* `FurtherProofs.SingularCube.IsColumn`: a place for a tube.
* `FurtherProofs.SingularCube.PlaneTubes`: tubes from the marked points of curves in a plane.
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- Two lines for `c = 0`.  For `c = 1` a band joins them. -/
def bandEquation (c : ℝ) (z : ℂ) : ℝ :=
  4 * z.re * (z.re - 1) * (1 + z.im ^ 2) +
    2 * c * (Real.smoothTransition (2 - (2 * z.re - 1) ^ 2 * (1 + z.im ^ 2)) *
      Real.smoothTransition (9 - z.im ^ 2))

/-- The rectangle in which a band lies. -/
def bandRegion : Set ℂ := Ioo (-1 / 2) (3 / 2) ×ℂ Ioo (-4) 4

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Two strands of the link `L` are joined by a band in the chart `β` and separated again. -/
def tubeSurface (β : ℂ × ℝ → Y) (L : Set Y) : Set (ℝ × Y) :=
  {p | p.2 ∈ L \ β '' (bandRegion ×ˢ {0}) ∨ ∃ z ∈ bandRegion, β (z, 0) = p.2 ∧
    bandEquation (Real.smoothTransition (4 - p.1 ^ 2)) z = 0}

/-- The chart `β` shows two strands of the link `L`. -/
structure IsBand (U L : Set Y) (β : ℂ × ℝ → Y) : Prop extends IsChartOff U β where
  mem_iff {p : ℂ × ℝ} : p.1 ∈ bandRegion → |p.2| < 1 / 2 →
    (β p ∈ L ↔ (p.1.re = 0 ∨ p.1.re = 1) ∧ p.2 = 0)

/-- The set `L` is a link which is `L₀` on `U`. -/
structure IsLink (U L₀ L : Set Y) : Prop where
  isSubmanifoldAt (y : Y) : IsSubmanifoldAt (𝓡 3) L y
  mem_iff {y : Y} : y ∈ U → (y ∈ L ↔ y ∈ L₀)

variable {U L₀ : Set Y}

/-- The parts `part L i` of the groups consist of the elements of the degree `i`, and the maps of
surfaces have degrees. -/
structure LinkGroups.IsGrading (T : LinkGroups U L₀)
    (part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)) : Prop where
  disjoint {L : Set Y} {i j : ZMod 4} : i ≠ j → Disjoint (part L i) (part L j)
  iSup_eq_top (L : Set Y) : ⨆ i, part L i = ⊤
  exists_apply_mem {D : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} {m : T.Group L →+ T.Group L'} :
    T.IsMap D a b L L' m → ∃ k, ∀ i, ∀ x ∈ part L i, m x ∈ part L' (i + k)

/-- The maps `θ` are those of a tube in the chart `β` for all links which are `M` on the set `O`.
They commute with the maps of all surfaces which stand still there.  They have the degree `2`, or
they are multiples of the identity. -/
structure LinkGroups.IsTubeAction (T : LinkGroups U L₀)
    (part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)) (β : ℂ × ℝ → Y) (O M : Set Y)
    (θ : ∀ L, T.Group L →+ T.Group L) : Prop where
  exists_isMap {L : Set Y} : IsLink U L₀ L → (∀ y ∈ O, y ∈ L ↔ y ∈ M) →
    ∃ m, T.IsMap (tubeSurface β L) (-3) 3 L L m ∧ ∃ s : ℤˣ, ∀ x, θ L x = s • m x
  map_apply {D : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} {m : T.Group L →+ T.Group L'} :
    T.IsMap D a b L L' m → (∀ t ∈ Icc a b, ∀ y ∈ O, (t, y) ∈ D ↔ y ∈ M) →
      ∀ x, m (θ L x) = θ L' (m x)
  apply_mem_or : (∀ L, IsLink U L₀ L → (∀ y ∈ O, y ∈ L ↔ y ∈ M) → ∀ i, ∀ x ∈ part L i,
      θ L x ∈ part L (i + 2)) ∨
    ∃ k : ℤ, ∀ L, IsLink U L₀ L → (∀ y ∈ O, y ∈ L ↔ y ∈ M) → ∀ x, θ L x = k • x

/-- **Tubes to the circle `c` act** on the groups, if the group of one of the links has elements
which are not multiples of any number but `1` and `-1`. -/
def LinkGroups.HasTubes (T : LinkGroups U L₀) (part : ∀ L, ZMod 4 → AddSubgroup (T.Group L))
    (c : Set Y) : Prop :=
  ∀ (M O : Set Y) (β : ℂ × ℝ → Y), IsLink U L₀ M →
    (∀ k : ℤ, (∀ x : T.Group M, ∃ y, k • y = x) → IsUnit k) → c ⊆ M → IsOpen O → c ⊆ O →
    β '' (closure bandRegion ×ˢ Icc (-1 / 2) (1 / 2)) ⊆ O → IsBand U M β →
      (∀ z ∈ bandRegion, β (z, 0) ∈ c ↔ z.re = 1) → ∃ θ, T.IsTubeAction part β O M θ

/-- The chart of the band in the column `l`. -/
def columnBand (l : ℂ × ℝ → Y) (p : ℂ × ℝ) : Y := l (p.1, p.1.re + p.2)

/-- The column `l` stands on the part `V` of the plane of the chart `κ`, and the link `K` passes
over it.  The points of `S` lie on a line. -/
structure IsColumn (U K : Set Y) (κ : ℂ × ℝ → Y) (V S : Set ℂ) (l : ℂ × ℝ → Y) : Prop
    extends IsChartOff U l where
  mem_iff (p : ℂ × ℝ) : l p ∈ K ↔ p.1.re = 1 ∧ p.2 = 1
  exists_eq : ∃ e : ℂ → ℂ, range e = V ∧ e '' {z | z.re = 0} = S ∧ ∀ z, l (z, 0) = κ (e z, 0)
  eq_zero {p : ℂ × ℝ} {z : ℂ} : l p = κ (z, 0) → p.2 = 0

/-- The curve `Z` in the plane of the chart `κ`, with the link `K`. -/
def planeLink (κ : ℂ × ℝ → Y) (K : Set Y) (Z : Set ℂ) : Set Y := K ∪ (fun z => κ (z, 0)) '' Z

/-- **Tubes from marked points of curves in a plane** to the circle `c` of the link `K`, which
passes over the plane.  The groups of these links are known. -/
structure PlaneTubes (T : LinkGroups U L₀) (part : ∀ L, ZMod 4 → AddSubgroup (T.Group L))
    (K : Set Y) (κ : ℂ × ℝ → Y) {X : Type*} (V S : X → Set ℂ) where
  isChartOff : IsChartOff U κ
  isLink : IsLink U L₀ K
  disjoint : Disjoint K (range κ)
  /-- Disjoint columns over the marked points. -/
  column : X → ℂ × ℝ → Y
  isColumn (x : X) : IsColumn U K κ (V x) (S x) (column x)
  disjoint_column : Pairwise fun x y => Disjoint (range (column x)) (range (column y))
  /-- Neighbourhoods of the bands, which do not reach far under the plane. -/
  place : X → Set Y
  mem_place {x : X} {z : ℂ} {h : ℝ} : κ (z, h) ∈ place x → h ≤ 0 → -1 < h ∧
    ∃ w ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5, column x (w, 0) = κ (z, 0)
  /-- The maps of the tubes. -/
  tube (x : X) (L : Set Y) : T.Group L →+ T.Group L
  isTubeAction (x : X) : T.IsTubeAction part (columnBand (column x)) (place x)
    (planeLink κ K (S x)) (tube x)
  /-- The groups of unlinks. -/
  nonempty_equiv {o f : ℂ → ℝ} : (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f →
    Nonempty (T.Group (planeLink κ K (f ⁻¹' {0})) ≃+
      (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))

end FurtherProofs.SingularCube
