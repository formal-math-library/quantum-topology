/-
Groups of links in a 3-manifold, with maps of the surfaces between them.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Groups
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Groups of links with maps of surfaces

Links in a 3-manifold `Y` have groups, and a surface in the product of the line with `Y` has a map
between the groups of its ends, which is unique up to sign.  Near a given set all links are the same
and all surfaces stand still.

## Main definitions

* `FurtherProofs.SingularCube.IsSubmanifoldAt`: submanifolds of codimension two.
* `FurtherProofs.SingularCube.IsSurface`: surfaces between two links.
* `FurtherProofs.SingularCube.LinkGroups`: the groups and the maps.
* `FurtherProofs.SingularCube.IsChange`: two links which differ over a plane in a chart.
* `FurtherProofs.SingularCube.LinkGroups.IsGrowth`: the maps of regions which grow or shrink.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- Near the point `x` the set `Z` is closed and a submanifold of codimension two. -/
def IsSubmanifoldAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (Z : Set M) (x : M) : Prop :=
  ∃ g : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y ∧ (y ∈ Z ↔ g y = 0)) ∧
    (x ∈ Z → Surjective (mfderiv I 𝓘(ℝ, ℂ) g x))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The surface `D` in the product of the line with `Y` leads from the link `L` at the time `a` to
the link `L'` at the time `b`.  Over the set `U` it is the product with `L₀`.  It has no closed
components. -/
structure IsSurface (U L₀ : Set Y) (D : Set (ℝ × Y)) (a b : ℝ) (L L' : Set Y) : Prop where
  lt : a < b
  isSubmanifoldAt {p : ℝ × Y} : p.1 ∈ Icc a b → IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) D p
  mem_iff {p : ℝ × Y} : p.1 ∈ Icc a b → p.2 ∈ U → (p ∈ D ↔ p.2 ∈ L₀)
  eventually_left : ∀ᶠ t in 𝓝 a, ∀ y, (t, y) ∈ D ↔ y ∈ L
  eventually_right : ∀ᶠ t in 𝓝 b, ∀ y, (t, y) ∈ D ↔ y ∈ L'
  eq_empty {A : Set (ℝ × Y)} : IsClosed A → IsClosed ((D ∩ Icc a b ×ˢ univ) \ A) →
    A ⊆ D ∩ Ioo a b ×ˢ univ → A = ∅

/-- Groups of the links in `Y` which are `L₀` on the set `U`, with the maps of the surfaces between
them. -/
structure LinkGroups (U L₀ : Set Y) where
  /-- The group of a link. -/
  Group : Set Y → Type
  [addCommGroup (L : Set Y) : AddCommGroup (Group L)]
  /-- The maps of a surface between two times. -/
  IsMap (D : Set (ℝ × Y)) (a b : ℝ) (L L' : Set Y) : (Group L →+ Group L') → Prop
  isSurface {D : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} {m : Group L →+ Group L'} :
    IsMap D a b L L' m → IsSurface U L₀ D a b L L'
  exists_isMap {D : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} : IsSurface U L₀ D a b L L' →
    ∃ m, IsMap D a b L L' m
  /-- Isotopies. -/
  exists_eq_of_diffeomorph {D D' : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y}
    {m m' : Group L →+ Group L'}
    (j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y)) :
    IsMap D a b L L' m → IsMap D' a b L L' m' → (∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ U → j p = p) →
      (∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D')) → ∃ s : ℤˣ, ∀ x, m' x = s • m x
  /-- Changes of the time. -/
  exists_eq_of_time {D D' : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} {m m' : Group L →+ Group L'}
    {τ : ℝ → ℝ} : ContDiff ℝ ∞ τ → (∀ t, 0 < deriv τ t) → IsMap D a b L L' m →
      IsMap D' (τ a) (τ b) L L' m' → (∀ t ∈ Icc a b, ∀ y, (t, y) ∈ D ↔ (τ t, y) ∈ D') →
        ∃ s : ℤˣ, ∀ x, m' x = s • m x
  /-- Products. -/
  exists_eq_smul {D : Set (ℝ × Y)} {a b : ℝ} {L : Set Y} {m : Group L →+ Group L} :
    IsMap D a b L L m → (∀ t ∈ Icc a b, ∀ y, (t, y) ∈ D ↔ y ∈ L) → ∃ s : ℤˣ, ∀ x, m x = s • x
  /-- Composites. -/
  exists_apply_eq {D : Set (ℝ × Y)} {a b c : ℝ} {L L' L'' : Set Y} {m : Group L →+ Group L'}
    {m' : Group L' →+ Group L''} {m'' : Group L →+ Group L''} : IsMap D a b L L' m →
      IsMap D b c L' L'' m' → IsMap D a c L L'' m'' → ∃ s : ℤˣ, ∀ x, m' (m x) = s • m'' x

/-- A chart of `Y` off the set `U`. -/
structure IsChartOff (U : Set Y) (κ : ℂ × ℝ → Y) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ
  injective : Injective κ
  disjoint : Disjoint (range κ) U

/-- The links `L` and `L'` are the same off the chart `κ`.  In the chart they lie over the zeros of
`f` and `f'`, which are simple, and these functions are the same far away. -/
structure IsChange (κ : ℂ × ℝ → Y) (f f' : ℂ → ℝ) (L L' : Set Y) : Prop where
  contDiff : ContDiff ℝ ∞ f
  contDiff' : ContDiff ℝ ∞ f'
  fderiv_ne_zero {z : ℂ} : f z = 0 → fderiv ℝ f z ≠ 0
  fderiv_ne_zero' {z : ℂ} : f' z = 0 → fderiv ℝ f' z ≠ 0
  eventuallyEq : f' =ᶠ[cocompact ℂ] f
  mem_iff (p : ℂ × ℝ) : κ p ∈ L ↔ f p.1 = 0 ∧ p.2 = 0
  mem_iff' (p : ℂ × ℝ) : κ p ∈ L' ↔ f' p.1 = 0 ∧ p.2 = 0
  mem_iff_mem {y : Y} : y ∉ range κ → (y ∈ L ↔ y ∈ L')

/-- The surface of a change.  Its function goes from `f` to `f'` between the times zero and one. -/
def changeSurface (κ : ℂ × ℝ → Y) (f f' : ℂ → ℝ) (L : Set Y) : Set (ℝ × Y) :=
  {p | p.2 ∈ L \ range κ ∨ ∃ z, κ (z, 0) = p.2 ∧
    expNegInvGlue (1 - p.1) * f z + expNegInvGlue p.1 * f' z = 0}

variable {U L₀ : Set Y} (T : LinkGroups U L₀)

instance (L : Set Y) : AddCommGroup (T.Group L) := T.addCommGroup L

/-- The map `m` is that of a change in the chart `κ`, where a function increases or decreases. -/
def LinkGroups.IsGrowth (κ : ℂ × ℝ → Y) (L L' : Set Y) (m : T.Group L →+ T.Group L') : Prop :=
  ∃ f f', IsChange κ f f' L L' ∧ (f ≤ f' ∨ f' ≤ f) ∧
    T.IsMap (changeSurface κ f f' L) (-1) 2 L L' m

end FurtherProofs.SingularCube
