/-
Bands that cross a level of embedded tubes.
-/
import Canon.Skein.CableCentre
import Canon.Skein.FramedLink
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Tubes and crossings

A tube is an embedded product `D × (-B, B)` of a plane region and an interval.  Bands cross a level
`c` of finitely many tubes where their cores do.

## Main definitions

* `FurtherNotions.FlatCrossing.annulus`: the open unit disc without its centre.
* `FurtherNotions.FlatCrossing.IsTubes I O e`: disjoint tubes.
* `FurtherNotions.FlatCrossing.IsTransverse D e c b`: the cores of the bands cross the level `c` of the
  tubes transversally.
* `FurtherNotions.FlatCrossing.crossings D e c b i`: the crossings in a tube.
* `FurtherNotions.FlatCrossing.IsCrossing D e c b tube band s κ`: a list of the crossings.
* `FurtherNotions.FlatCrossing.IsFlat D e a m r N L`: between the heights `-a` and `a` the framed link
  `L` consists of flat strips, at the places of cables.
-/

open Set Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

/-- The open unit disc without its centre. -/
def annulus : Set ℂ := {v | 0 < ‖v‖ ∧ ‖v‖ < 1}

/-- The open unit disc without its centre is open. -/
theorem isOpen_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The maps `e i` embed the set `O` onto pairwise disjoint parts of the manifold. -/
structure IsTubes (I : ModelWithCorners ℝ E H) (O : Set (ℂ × ℝ)) (e : ι → ℂ × ℝ → M) : Prop where
  /-- The maps are local diffeomorphisms. -/
  isLocalDiffeomorphAt : ∀ i, ∀ q ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) I ∞ (e i) q
  /-- They are injective, also together. -/
  eq_of_eq : ∀ i j, ∀ q ∈ O, ∀ q' ∈ O, e i q = e j q' → i = j ∧ q = q'

/-- The cores of the bands `b` cross the level `c` of the tubes `e i` transversally: read in a tube,
their heights have derivatives different from zero there. -/
def IsTransverse (D : Set ℂ) (e : ι → ℂ × ℝ → M) (c : ℝ) {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop :=
  ∀ i, ∀ v ∈ D, ∀ j τ (g : ℝ → ℂ × ℝ) (g' : ℂ × ℝ), b j (τ, 0) = e i (v, c) → g τ = (v, c) →
    (∀ᶠ τ' in 𝓝 τ, b j (τ', 0) = e i (g τ')) → HasDerivAt g g' τ → g'.2 ≠ 0

/-- The points of one period at which the cores of the bands `b` cross the level `c` of the
tube `e i`. -/
def crossings (D : Set ℂ) (e : ι → ℂ × ℝ → M) (c : ℝ) {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : ι) :
    Set (Fin n × ℝ) :=
  {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ ∃ v ∈ D, b p.1 (p.2, 0) = e i (v, c)}

/-- The lengthwise variable of a band that passes the level `c` at the time `s k` with the inverse
speed `κ k`, at the height `z`. -/
def time {K : Type*} (c : ℝ) (s κ : K → ℝ) (k : K) (z : ℝ) : ℝ := s k + κ k * (z - c)

/-- The cores of the bands `b` meet the level `c` of the tubes `e i` only at the crossings `k`: at
the time `s k` of the band `band k`, in the tube `tube k`. -/
structure IsCrossing (D : Set ℂ) (e : ι → ℂ × ℝ → M) (c : ℝ) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    {K : Type*} (tube : K → ι) (band : K → Fin n) (s κ : K → ℝ) : Prop where
  /-- The inverse speeds are not zero. -/
  speed_ne_zero : ∀ k, κ k ≠ 0
  /-- Different crossings have different times, up to the period. -/
  eq_of_eq : ∀ k l, band k = band l → ∀ m : ℤ, s k = s l + m → k = l
  /-- There are no other crossings. -/
  exists_eq : ∀ i, ∀ v ∈ D, ∀ j τ, b j (τ, 0) = e i (v, c) →
    ∃ k, ∃ m : ℤ, tube k = i ∧ band k = j ∧ τ = s k + m

/-- The framed link `L` is flat in the tubes `e i`: between the heights `-a` and `a` it consists of
`N i` flat strips, which are vertical over the places of a cable in the segment `[m - r, m + r]`,
and every strip is a lengthwise piece of a band with its face up. -/
structure IsFlat {I : ModelWithCorners ℝ E H} (D : Set ℂ) (e : ι → ℂ × ℝ → M) (a m r : ℝ)
    (N : ι → ℕ) (L : FramedLink I M) : Prop where
  /-- There is nothing but the strips. -/
  mem_iff : ∀ i, ∀ v ∈ D, ∀ z ∈ Icc (-a) a, e i (v, z) ∈ (L : Set M) ↔
    ∃ k, ∃ t ∈ Icc (-1 : ℝ) 1, v = (m + r * cableStrand (N i) k t : ℝ)
  /-- The strips are pieces of bands of one family. -/
  exists_bands : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    ∀ i k, ∃ j τ κ σ, 0 < κ * σ ∧ |σ| = 1 ∧ ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      b j (τ + κ * z, σ * t) = e i ((m + r * cableStrand (N i) k t : ℝ), z)

end FurtherNotions.FlatCrossing
