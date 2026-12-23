/-
Drawings of tangles in standard form.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.PlanarAlgebra.Shaded.Tangle
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card

/-!
# Drawings of tangles in standard form

A picture in standard form is drawn in the plane. The tangle of the planar operad which the picture
stands for is cut out of such a drawing. Drawings are compared by diffeomorphisms of the plane.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsRegularAt`, `FurtherNotions.PlanarIsotopy.IsMinAt`,
  `FurtherNotions.PlanarIsotopy.IsMaxAt`, `FurtherNotions.PlanarIsotopy.IsVertexAt`: the four kinds of
  points.
* `FurtherNotions.PlanarIsotopy.IsDrawing`: a drawing of a list of slices.
* `FurtherNotions.PlanarIsotopy.IsCarried`: a diffeomorphism with support in a box carries one drawing
  onto another.
* `FurtherNotions.PlanarIsotopy.HasRoundDiscs`: discs about the vertices of a set of strings.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing`: a drawing of a picture with discs about its vertices.
* `FurtherNotions.PlanarIsotopy.IsShadedAt`: the shading of a picture.
* `FurtherNotions.PlanarIsotopy.IsDiagramCutOut`: discs, strings and a shading are cut out of a drawing.
* `FurtherNotions.PlanarIsotopy.IsCutOut`, `FurtherNotions.PlanarIsotopy.IsTangleOf`: a tangle of the planar
  operad is cut out of a drawing.
* `FurtherNotions.PlanarIsotopy.IsPictureMap`: a homeomorphism of the plane carries one drawing with
  discs onto another one.
* `FurtherNotions.PlanarIsotopy.IsCurveAt`: a set is a smooth curve near a point.
* `FurtherNotions.PlanarIsotopy.IsSketch`: sketches.

## Main results

* `FurtherNotions.PlanarIsotopy.HasRoundDiscs.exists_of_isCarried`: discs about the vertices are carried
  along.
-/

open Set Metric Filter Topology ShadedPlanar PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Drawings of tangles in standard form

A drawing is a closed subset `S` of the plane `ℂ`, the union of the strings and of one point, a
*vertex*, for every input disc. Near a vertex it consists of the rays to the marked points of the
disc, which all point upwards; a round disc about the vertex cuts the rays in the marked points.
Scanned by height, `S` is made of strands, which are graphs over the height, and of finitely many
events at different heights: a nondegenerate minimum, a nondegenerate maximum or a vertex. The
drawing reads the list of its events, each with the number of strands on its left. -/

section Drawing

variable {ι : Type}

/-- Near `z` the set `S` is the graph of a smooth function of the height. -/
def IsRegularAt (S : Set ℂ) (z : ℂ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.re = g w.im

/-- Near `z` the set `S` is the graph of a smooth function of the real part which has a
nondegenerate minimum at `z`. -/
def IsMinAt (S : Set ℂ) (z : ℂ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g z.re = 0 ∧ 0 < deriv (deriv g) z.re ∧
    ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re

/-- Near `z` the set `S` is the graph of a smooth function of the real part which has a
nondegenerate maximum at `z`. -/
def IsMaxAt (S : Set ℂ) (z : ℂ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g z.re = 0 ∧ deriv (deriv g) z.re < 0 ∧
    ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re

/-- The direction of the marked point number `j` of a disc with `n` marked points. The directions
point upwards, between the angles `3 π / 4` and `π / 4`, and are numbered clockwise. -/
def markDir (n j : ℕ) : ℂ :=
  Complex.exp ((3 * Real.pi / 4 - (j + 1) / (n + 1) * (Real.pi / 2) : ℝ) * Complex.I)

/-- The rays from the origin to the marked points of a disc with `n` marked points, and the
origin. -/
def cone (n : ℕ) : Set ℂ :=
  {w | w = 0 ∨ ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧ w = t * markDir n j}

/-- Near `z` the set `S` consists of `z` and the `n` rays from `z` to the marked points. -/
def IsVertexAt (n : ℕ) (S : Set ℂ) (z : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, w ∈ S ↔ w - z ∈ cone n

/-- The number of points of `S` on the left of `z` at the same height. -/
def leftCount (S : Set ℂ) (z : ℂ) : ℕ :=
  {w ∈ S | w.im = z.im ∧ w.re < z.re}.ncard

/-- The slice `g` is what one meets at the point `z` of `S` when `S` is scanned upwards, the disc
`i` having the vertex `v i`. -/
def IsEvent (X : ι → Colour) (v : ι → ℂ) (S : Set ℂ) (g : Slice ι) (z : ℂ) : Prop :=
  z ∈ S ∧ leftCount S z = g.pos ∧
    match g with
    | .min _ => IsMinAt S z
    | .max _ => IsMaxAt S z
    | .disc _ i => v i = z ∧ IsVertexAt (2 * (X i).2) S z

/-- `IsDrawing X v s t r A w B S`: the set `S`, with vertices `v`, is a drawing of the slices `w`
between the heights `s` and `t`. It consists of vertical half lines over the points of `A` below
the height `s` and over those of `B` above the height `t`, it lies in the strip `|re| < r`, and
its points are regular except for the events, which are the slices of `w` in the order of their
heights. -/
structure IsDrawing (X : ι → Colour) (v : ι → ℂ) (s t r : ℝ) (A : Set ℝ) (w : List (Slice ι))
    (B : Set ℝ) (S : Set ℂ) : Prop where
  isClosed : IsClosed S
  abs_re_lt : ∀ z ∈ S, |z.re| < r
  below : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A)
  above : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B)
  events : ∃ e : List ℂ, e.Pairwise (fun a b => a.im < b.im) ∧ List.Forall₂ (IsEvent X v S) w e ∧
    ∀ z ∈ S, z ∈ e ∨ IsRegularAt S z

/-- An orientation-preserving diffeomorphism of the plane, which moves only points of the open box
`|re| < r`, `s < im < t` and is a translation near the vertices of the discs in `I`, carries the
set `S` with vertices `v` onto the set `S'` with vertices `v'`. -/
def IsCarried (s t r : ℝ) (I : Set ι) (v : ι → ℂ) (S : Set ℂ) (v' : ι → ℂ) (S' : Set ℂ) : Prop :=
  ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧
    (∀ z, φ z ≠ z → |z.re| < r ∧ s < z.im ∧ z.im < t) ∧ φ '' S = S' ∧
    ∀ i ∈ I, ∀ᶠ z in 𝓝 (v i), φ z = z + (v' i - v i)

end Drawing

/-! ### The tangle of a picture

A picture is drawn in the box `|re| < 1 / 2`, `|im| ≤ 1 / 2`; from the top of the box its strings go
straight up to the unit circle. Round discs about the vertices are cut out. What is left of the unit
disc is a tangle of the planar operad, whose strings are the rest of the drawing. A region is shaded
as the picture says, by the number of strings on its left. The star of a disc is on the left of all
its marked points, if the region there is white, and else between the first two of them. -/

section Realise

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ}

/-- The places of `n` strings that leave the unit disc. -/
def ends (n : ℕ) : Set ℝ :=
  {x | ∃ j < n, x = ((j : ℝ) + 1) / (n + 1) - 1 / 2}

/-- There are finitely many ends. -/
theorem finite_ends (n : ℕ) : (ends n).Finite :=
  ((finite_lt_nat n).image fun j : ℕ => ((j : ℝ) + 1) / (n + 1) - 1 / 2).subset
    fun _ ⟨j, hj, hx⟩ => ⟨j, hj, hx.symm⟩

/-- The part of the set `S` in the disc of radius `2 ρ i` about the vertex `v i` consists of the
rays to the marked points. These discs are disjoint and lie in the open unit disc. -/
structure HasRoundDiscs (X : ι → Colour) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) : Prop where
  pos : ∀ i, 0 < ρ i
  mem_iff : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)
  subset_ball : ∀ i, closedBall (v i) (2 * ρ i) ⊆ ball 0 1
  disjoint : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j))

/-- The set `S` is a drawing of the picture `T` with vertices `v`, and with discs about them. -/
structure IsRoundDrawing (T : Picture X Y) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) : Prop extends
    HasRoundDiscs X v ρ S where
  isDrawing : IsDrawing X v (-1 / 2) (1 / 2) (1 / 2) ∅ T.word (ends (2 * Y.2)) S

/-- The closed unit disc without the open discs about the vertices. -/
def holed (v : ι → ℂ) (ρ : ι → ℝ) : Set ℂ :=
  closedBall 0 1 \ ⋃ i, ball (v i) (ρ i)

/-- The picture with drawing `S` and far-left shading `b` is shaded at `z`, as the number of strings
on the left says. They are counted right above `z`, where no minimum, maximum or vertex is met. -/
def IsShadedAt (b : Bool) (S : Set ℂ) (z : ℂ) : Prop :=
  ∀ᶠ y in 𝓝[>] z.im, shade b (leftCount S ⟨z.re, y⟩) = true

/-- The discs and strings `D` and the shaded set `B` are cut out of the drawing `S` of the picture
`T`, the disc `i` being the disc number `e i`. The discs are the round discs about the vertices, the
strings are the rest of the drawing, and a region is shaded if the picture says so. -/
structure IsDiagramCutOut (T : Picture X Y) (e : ι ≃ Fin n) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ)
    (D : PlanarDiagram) (B : Set ℂ) : Prop extends IsRoundDrawing T v ρ S where
  card_eq : D.n = n
  support_eq : D.curves.support = S ∩ holed v ρ
  mem_black : ∀ z ∈ D.complement, z ∈ B ↔ IsShadedAt Y.1 S z
  disc_eq : ∀ (i : ι) (j : Fin (D.n + 1)), (j : ℕ) = e i + 1 → D.disc j = closedBall (v i) (ρ i)

/-- The tangle `R` of the planar operad is cut out of the drawing `S` of the picture `T`, the disc
`i` being the disc number `e i`. The star of a disc is on the left of all its marked points or, if
the picture has a shaded region there, after the first one. -/
structure IsCutOut (T : Picture X Y) (e : ι ≃ Fin n) (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ)
    (R : PlanarTangle) : Prop extends IsDiagramCutOut T e v ρ S R.diagram R.black where
  star : ∀ (i : ι) (j : Fin (R.diagram.n + 1)), (j : ℕ) = e i + 1 → (X i).2 ≠ 0 →
    ∃ z ∈ R.star j, (v i).im < z.im ∧
      {a ∈ R.diagram.marks j | a.re < z.re}.card = (X i).1.toNat
  outer_star : Y.2 ≠ 0 →
    ∃ z ∈ R.star 0, 0 < z.im ∧ {a ∈ R.diagram.marks 0 | a.re < z.re}.card = Y.1.toNat

/-- The tangle `R` of the planar operad is the tangle of the picture `T`, the disc `i` being the
disc number `e i`. -/
def IsTangleOf (T : Picture X Y) (e : ι ≃ Fin n) (R : PlanarTangle) : Prop :=
  ∃ v ρ S, IsCutOut T e v ρ S R

/-- The homeomorphism `φ` of the plane carries a drawing with discs onto another one: the discs,
their marked points and the intervals between these onto the corresponding ones, and the strings
onto the strings. -/
structure IsPictureMap (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) (v' : ι → ℂ) (ρ' : ι → ℝ) (S' : Set ℂ)
    (φ : ℂ ≃ₜ ℂ) : Prop where
  image_closedBall : φ '' closedBall 0 1 = closedBall 0 1
  image_disc : ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i)
  mem_iff : ∀ z ∈ holed v ρ, z ∈ S ↔ φ z ∈ S'
  outer_mark : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ S → φ z = z
  outer_gap : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ S → φ z ∈ connectedComponentIn (sphere 0 1 \ S') z
  mark : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, v i + ρ i * z ∈ S → φ (v i + ρ i * z) = v' i + ρ' i * z
  gap : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, v i + ρ i * z ∉ S →
    φ (v i + ρ i * z) ∈ connectedComponentIn (sphere (v' i) (ρ' i) \ S') (v' i + ρ' i * z)

end Realise

/-! ### Sketches of planar tangles

A sketch is a set of strings in the plane that looks like a drawing near its vertices and its upper
ends. Elsewhere it is any smooth curve: nothing is said about the extrema of its height. -/

section Sketch

variable {ι : Type}

/-- Near `z` the set `S` is a smooth curve. -/
def IsCurveAt (S : Set ℂ) (z : ℂ) : Prop :=
  ∃ (c : ℝ → ℂ) (u : ℝ), ContDiff ℝ ∞ c ∧ deriv c u ≠ 0 ∧ c u = z ∧ map c (𝓝 u) = 𝓝[S] z

/-- The set `S` with vertices `v` is a sketch of a tangle with `n` ends. It lies in the box
`|re| < 1 / 2`, `|im| < 1 / 2` but for vertical half lines at the ends, it consists of rays near the
vertices and is a smooth curve near all other points. -/
structure IsSketch (X : ι → Colour) (v : ι → ℂ) (n : ℕ) (S : Set ℂ) : Prop where
  isClosed : IsClosed S
  abs_re_lt : ∀ z ∈ S, |z.re| < 1 / 2
  below : ∀ z : ℂ, z.im ≤ -1 / 2 → z ∉ S
  above : ∀ z : ℂ, 1 / 2 ≤ z.im → (z ∈ S ↔ z.re ∈ ends n)
  injective : v.Injective
  vertex : ∀ i, IsVertexAt (2 * (X i).2) S (v i)
  curve : ∀ z ∈ S, (∃ i, v i = z) ∨ IsCurveAt S z

end Sketch

/-! ### Carrying drawings onto each other

The relation `FurtherNotions.PlanarIsotopy.IsCarried` is an equivalence relation, it may be read in a
larger box, and it is kept by the similarities `z ↦ l z + c` with `l > 0`. -/

section Carried

variable {ι : Type} {s t r : ℝ} {I : Set ι} {v v' v'' : ι → ℂ} {S S' S'' : Set ℂ}

/-- The two forms of an orientation-preserving diffeomorphism of the plane agree. -/
theorem isOrientedDiffeo_iff {φ : ℂ ≃ₜ ℂ} :
    PlanarAlgebra.IsOrientedDiffeo φ ↔ PlaneDiffeo.IsOrientedDiffeo φ :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

namespace IsCarried

/-- If one set is carried onto another, the other one is carried onto the first. -/
theorem symm (h : IsCarried s t r I v S v' S') : IsCarried s t r I v' S' v S := by
  obtain ⟨φ, hφ, hbox, rfl, hv⟩ := h
  refine ⟨φ.symm, isOrientedDiffeo_iff.2 (isOrientedDiffeo_iff.1 hφ).symm, fun z hz => ?_,
    ?_, fun i hi => ?_⟩
  · exact hbox z fun h => hz (by rw [φ.symm_apply_eq, h])
  · rw [← image_comp, φ.symm_comp_self, image_id]
  · have h : Tendsto (fun z => z + (v i - v' i)) (𝓝 (v' i)) (𝓝 (v i)) := by
      have h := (continuous_add_const (v i - v' i)).tendsto (v' i)
      rwa [add_sub_cancel] at h
    filter_upwards [h.eventually (hv i hi)] with z hz
    rw [φ.symm_apply_eq, hz]
    ring

/-- Carrying a set onto a second one and this one onto a third one carries the first one onto the
third one. -/
theorem trans (h : IsCarried s t r I v S v' S') (h' : IsCarried s t r I v' S' v'' S'') :
    IsCarried s t r I v S v'' S'' := by
  obtain ⟨φ, hφ, hbox, rfl, hv⟩ := h
  obtain ⟨ψ, hψ, hbox', rfl, hv'⟩ := h'
  refine ⟨φ.trans ψ, isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hφ).trans
    (isOrientedDiffeo_iff.1 hψ)), fun z hz => ?_, image_comp ψ φ S, fun i hi => ?_⟩
  · by_cases h : φ z = z
    · exact hbox' z fun h' => hz (by rw [Homeomorph.trans_apply, h, h'])
    · exact hbox z h
  · have h : Tendsto φ (𝓝 (v i)) (𝓝 (v' i)) := by
      have h := φ.continuous.tendsto (v i)
      rwa [(hv i hi).self_of_nhds, add_sub_cancel] at h
    filter_upwards [hv i hi, h.eventually (hv' i hi)] with z hz hz'
    rw [Homeomorph.trans_apply, hz', hz]
    ring

/-- The diffeomorphism may be read in a larger box and with fewer vertices. -/
theorem mono {s' t' r' : ℝ} {J : Set ι} (h : IsCarried s t r I v S v' S') (hs : s' ≤ s)
    (ht : t ≤ t') (hr : r ≤ r') (hJ : J ⊆ I) : IsCarried s' t' r' J v S v' S' := by
  obtain ⟨φ, hφ, hbox, hS, hv⟩ := h
  refine ⟨φ, hφ, fun z hz => ?_, hS, fun i hi => hv i (hJ hi)⟩
  obtain ⟨h₁, h₂, h₃⟩ := hbox z hz
  exact ⟨h₁.trans_le hr, hs.trans_lt h₂, h₃.trans_le ht⟩

/-- The vertices may be changed where the relation does not see them. -/
theorem congr_vertex {u u' : ι → ℂ} (h : IsCarried s t r I v S v' S') (hu : ∀ i ∈ I, u i = v i)
    (hu' : ∀ i ∈ I, u' i = v' i) : IsCarried s t r I u S u' S' := by
  obtain ⟨φ, hφ, hbox, hS, hv⟩ := h
  exact ⟨φ, hφ, hbox, hS, fun i hi => by rw [hu i hi, hu' i hi]; exact hv i hi⟩

/-- Vertices below and above the box may be added, when they are the same on both sides. -/
theorem union_vertex {J : Set ι} (h : IsCarried s t r I v S v' S')
    (hJ : ∀ i ∈ J, v' i = v i ∧ ((v i).im < s ∨ t < (v i).im)) :
    IsCarried s t r (I ∪ J) v S v' S' := by
  obtain ⟨φ, hφ, hbox, hS, hv⟩ := h
  refine ⟨φ, hφ, hbox, hS, fun i hi => hi.elim (hv i) fun hi => ?_⟩
  obtain ⟨he, hs⟩ := hJ i hi
  have h : ∀ᶠ z in 𝓝 (v i), z.im < s ∨ t < z.im := by
    rcases hs with hs | hs
    · exact (Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hs).mono
        fun _ => Or.inl
    · exact (continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hs).mono
        fun _ => Or.inr
  filter_upwards [h] with z hz
  rw [he, sub_self, add_zero]
  by_contra hne
  obtain ⟨-, h₁, h₂⟩ := hbox z hne
  exact hz.elim h₁.not_gt h₂.not_gt

/-- The sets may be replaced by sets which agree with them in the box and with each other outside
the box. -/
theorem congr_set {T T' : Set ℂ} (h : IsCarried s t r I v S v' S')
    (hT : ∀ z : ℂ, |z.re| < r → s < z.im → z.im < t → (z ∈ T ↔ z ∈ S))
    (hT' : ∀ z : ℂ, |z.re| < r → s < z.im → z.im < t → (z ∈ T' ↔ z ∈ S'))
    (hout : ∀ z : ℂ, ¬(|z.re| < r ∧ s < z.im ∧ z.im < t) → (z ∈ T ↔ z ∈ T')) :
    IsCarried s t r I v T v' T' := by
  obtain ⟨φ, hφ, hbox, rfl, hv⟩ := h
  refine ⟨φ, hφ, hbox, ?_, hv⟩
  refine (φ.surjective.forall (p := fun w => w ∈ φ '' T ↔ w ∈ T')).2 (fun z => ?_) |> Set.ext
  rw [φ.injective.mem_set_image]
  by_cases hz : |z.re| < r ∧ s < z.im ∧ z.im < t
  · have hz' : |(φ z).re| < r ∧ s < (φ z).im ∧ (φ z).im < t := by
      by_cases h : φ z = z
      · rwa [h]
      · exact hbox _ fun h' => h (φ.injective h')
    rw [hT z hz.1 hz.2.1 hz.2.2, hT' _ hz'.1 hz'.2.1 hz'.2.2, φ.injective.mem_set_image]
  · rw [not_imp_comm.1 (hbox z) hz]
    exact hout z hz

/-- The image of two sets, one carried onto the other, under a similarity `z ↦ b + l z`. -/
theorem affine (h : IsCarried s t r I v S v' S') (b : ℂ) {l : ℝ} (hl : 0 < l) :
    IsCarried (b.im + l * s) (b.im + l * t) (|b.re| + l * r) I (fun i => b + l * v i)
      ((fun z => b + l * z) '' S) (fun i => b + l * v' i) ((fun z => b + l * z) '' S') := by
  obtain ⟨φ, hφ, hbox, rfl, hv⟩ := h
  set a := PlaneDiffeo.affineHomeomorph (0 : ℂ) b l hl.ne' with ha
  have haz (z : ℂ) : a z = b + l * z := by
    rw [ha, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
  have hao := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) b hl
  simp_rw [← haz]
  refine ⟨(a.symm.trans φ).trans a, isOrientedDiffeo_iff.2
    ((hao.symm.trans (isOrientedDiffeo_iff.1 hφ)).trans hao), fun z hz => ?_, ?_, fun i hi => ?_⟩
  · obtain ⟨z, rfl⟩ := a.surjective z
    have hne : φ z ≠ z := fun h => hz (by
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, h])
    obtain ⟨h₁, h₂, h₃⟩ := hbox z hne
    have h₄ := mul_lt_mul_of_pos_left h₁ hl
    have h₅ := abs_add_le b.re (l * z.re)
    rw [abs_mul, abs_of_pos hl] at h₅
    rw [haz]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨by linarith, by gcongr, by gcongr⟩
  · rw [← image_comp, ← image_comp]
    exact image_congr fun z _ => by
      simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  · have h : Tendsto a.symm (𝓝 (a (v i))) (𝓝 (v i)) := by
      have h := a.symm.continuous.tendsto (a (v i))
      rwa [a.symm_apply_apply] at h
    filter_upwards [h.eventually (hv i hi)] with z hz
    obtain ⟨z, rfl⟩ := a.surjective z
    rw [a.symm_apply_apply] at hz
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, a.symm_apply_apply, hz]
    simp only [haz]
    ring

end IsCarried

end Carried

/-! ### Discs about the vertices under diffeomorphisms

A diffeomorphism which is a translation near the vertices carries small discs about them onto discs
about the new vertices. -/

section CarriedDiscs

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {ρ : ι → ℝ} {S S' : Set ℂ}

/-- A set with round discs about its vertices is carried onto one. -/
theorem HasRoundDiscs.exists_of_isCarried [Finite ι] (h : HasRoundDiscs X v ρ S)
    (hc : IsCarried (-1 / 2) (1 / 2) (1 / 2) univ v S v' S') : ∃ ρ', HasRoundDiscs X v' ρ' S' := by
  obtain ⟨φ, -, hbox, rfl, hφ⟩ := hc
  have hv : ∀ i, φ (v i) = v' i := fun i => by
    rw [(hφ i (mem_univ i)).self_of_nhds, add_sub_cancel]
  have hcen : ∀ i, v i ∈ closedBall (v i) (2 * ρ i) := fun i =>
    mem_closedBall_self (by linarith [h.pos i])
  have hball : ∀ i, v' i ∈ ball (0 : ℂ) 1 := fun i => by
    by_cases hi : φ (v i) = v i
    · rw [← hv, hi]
      exact h.subset_ball i (hcen i)
    · obtain ⟨h1, h2, h3⟩ := hbox (φ (v i)) fun h => hi (φ.injective h)
      rw [hv] at h1 h2 h3
      rw [mem_ball_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h4 : |(v' i).im| < 1 / 2 := abs_lt.2 ⟨by linarith, h3⟩
      linarith
  have hcone : ∀ i, ∀ᶠ z in 𝓝 (v' i), z ∈ φ '' S ↔ z - v' i ∈ cone (2 * (X i).2) := fun i => by
    have hs := φ.symm.continuous.tendsto (v' i)
    rw [← hv, φ.symm_apply_apply, hv] at hs
    filter_upwards [hs.eventually (hφ i (mem_univ i)), hs.eventually
      (closedBall_mem_nhds (v i) (by linarith [h.pos i] : 0 < 2 * ρ i))] with z hz hz'
    obtain ⟨z, rfl⟩ := φ.surjective z
    rw [φ.symm_apply_apply] at hz hz'
    rw [φ.injective.mem_set_image, h.mem_iff i z hz', hz, add_sub_assoc, sub_sub_cancel_left,
      ← sub_eq_add_neg]
  have hsmall : ∀ i, ∀ U ∈ 𝓝 (v' i), ∀ᶠ r : ℝ in 𝓝[>] 0, closedBall (v' i) (2 * r) ⊆ U :=
    fun i U hU => by
      have h1 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul 2).tendsto' _ _ (mul_zero 2)).mono_left nhdsWithin_le_nhds
      exact ((tendsto_closedBall_smallSets (v' i)).comp h1).eventually
        (eventually_smallSets_subset.2 hU)
  have hinj : Pairwise fun i j => v' i ≠ v' j := fun i j hij h1 => by
    rw [← hv, ← hv, φ.injective.eq_iff] at h1
    exact disjoint_left.1 (h.disjoint hij) (hcen i) (h1 ▸ hcen j)
  have hsep : ∀ i j, i ≠ j → ∀ᶠ r : ℝ in 𝓝[>] 0,
      Disjoint (closedBall (v' i) (2 * r)) (closedBall (v' j) (2 * r)) := fun i j hij => by
    obtain ⟨U, V, hU, hV, hi, hj, hUV⟩ := t2_separation (hinj hij)
    filter_upwards [hsmall i U (hU.mem_nhds hi), hsmall j V (hV.mem_nhds hj)] with r h1 h2
    exact hUV.mono h1 h2
  have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ (∀ i, closedBall (v' i) (2 * r) ⊆
      {z | z ∈ φ '' S ↔ z - v' i ∈ cone (2 * (X i).2)} ∩ ball 0 1) ∧ ∀ i j, i ≠ j →
      Disjoint (closedBall (v' i) (2 * r)) (closedBall (v' j) (2 * r)) :=
    (eventually_mem_nhdsWithin (s := Ioi 0)).and ((eventually_all.2 fun i => hsmall i _
      (inter_mem (hcone i) (isOpen_ball.mem_nhds (hball i)))).and (eventually_all.2 fun i =>
      eventually_all.2 fun j => eventually_imp_distrib_left.2 (hsep i j)))
  obtain ⟨r, hr, h1, h2⟩ := hall.exists
  exact ⟨fun _ => r, fun _ => hr, fun i z hz => (h1 i hz).1, fun i z hz => (h1 i hz).2,
    fun i j hij => h2 i j hij⟩

end CarriedDiscs

end FurtherNotions.PlanarIsotopy
