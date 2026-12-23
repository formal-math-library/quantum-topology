/-
The picture behind Seifert's algorithm: Seifert circles in the plane and windows at the crossings.
-/
import Canon.Knot.Seifert
import Canon.Diagram.Projection
import Canon.Lemmas.Surface.MarkedPiece

/-!
# The picture behind Seifert's algorithm

Seifert's algorithm builds a spanning surface of a knot from one of its diagrams: the crossings
are smoothed along the orientation, the resulting circles of the plane are capped by disjoint
discs, and a half-twisted band is put back at every crossing.  This file fixes the two pieces of
data on which the construction rests.  It contains auxiliary definitions and lemmas only.

* `Knot.SeifertAlgorithm.BandModel`: the model of the surface near a crossing, in the coordinates
  of a window: the two strands are the diagonals of the square, both directed upwards, the two
  arcs of the smoothing are the curves `|x| = ρ y`, and the band `X` lies above the plane `z = 0`
  between the two arcs.
* `Knot.SeifertAlgorithm.SeifertPicture`: the Seifert circles, each as a closed chain of arcs of
  the plane, and an affine window at every crossing.
* `Knot.SeifertAlgorithm.SeifertPicture.IsValid`: the conditions on a picture.
* `Knot.SeifertAlgorithm.SeifertPicture.edge`: the knot of a picture: the circles at height `0`
  off the windows, and the two strands of the model in every window.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean `3`-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of `ℝ³` at the height `z` over the point `p` of the plane. -/
def lift (p : E2) (z : ℝ) : E3 := !₂[p 0, p 1, z]

/-- The projection of the point at height `z` over `p` is `p`. -/
theorem vertProj_lift (p : E2) (z : ℝ) : Diagram.vertProj (lift p z) = p := by
  ext i
  fin_cases i <;> rfl

/-- The height of the point at height `z` over `p` is `z`. -/
theorem lift_apply_two (p : E2) (z : ℝ) : lift p z 2 = z := rfl

/-- A point of `ℝ³` is the point at its own height over its projection. -/
theorem lift_vertProj (q : E3) : lift (Diagram.vertProj q) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

/-- The parameter of the model arcs: the height `y` runs from `-3/4` to `3/4`. -/
def yParam (s : unitInterval) : ℝ := -(3 / 4) + 3 / 2 * (s : ℝ)

/-- The parameter of the model arcs stays in `[-3/4, 3/4]`. -/
theorem abs_yParam_le (s : unitInterval) : |yParam s| ≤ 3 / 4 := by
  have h0 := s.2.1
  have h1 := s.2.2
  unfold yParam
  rw [abs_le]
  constructor <;> linarith

/-- The parameter of the model arcs takes every value of `[-3/4, 3/4]`. -/
theorem exists_yParam_eq {y : ℝ} (hy : |y| ≤ 3 / 4) : ∃ s : unitInterval, yParam s = y := by
  rw [abs_le] at hy
  refine ⟨⟨(y + 3 / 4) / (3 / 2), ?_, ?_⟩, ?_⟩
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by norm_num)]
    linarith
  · unfold yParam
    simp only
    ring

/-- The closed square `[-1, 1]²` of the plane, the window in its own coordinates. -/
def square : Set E2 := {p | |p 0| ≤ 1 ∧ |p 1| ≤ 1}

/-- The part `|y| < 3/4` of the window square: over it the knot leaves the Seifert circles. -/
def zone : Set E2 := {p | |p 0| ≤ 1 ∧ |p 1| < 3 / 4}

/-- The two arcs `|x| = ρ y` of the smoothing of the standard crossing. -/
def arcs (ρ : ℝ → ℝ) : Set E2 := {p | |p 0| = ρ (p 1)}

/-- The two strands of the standard crossing over `|y| ≤ 3/4`: the over strand `(y, y, ζo y)` and
the under strand `(-y, y, ζu y)`. -/
def strands (ζo ζu : ℝ → ℝ) : Set E3 :=
  {q | ∃ y : ℝ, |y| ≤ 3 / 4 ∧ (q = !₂[y, y, ζo y] ∨ q = !₂[-y, y, ζu y])}

/-- The left arc `s ↦ (-ρ y, y)` of the smoothing, directed upwards. -/
def leftArc (ρ : ℝ → ℝ) (hρ : Continuous ρ) : C(unitInterval, E2) where
  toFun s := !₂[-ρ (yParam s), yParam s]
  continuous_toFun := by unfold yParam; fun_prop

/-- The right arc `s ↦ (ρ y, y)` of the smoothing, directed upwards. -/
def rightArc (ρ : ℝ → ℝ) (hρ : Continuous ρ) : C(unitInterval, E2) where
  toFun s := !₂[ρ (yParam s), yParam s]
  continuous_toFun := by unfold yParam; fun_prop

/-- An arc of the plane, put at height `0` in `ℝ³`. -/
def liftArc (a : C(unitInterval, E2)) : C(unitInterval, E3) where
  toFun s := lift (a s) 0
  continuous_toFun := by unfold lift; fun_prop

/-- The over strand `s ↦ (y, y, ζo y)` of the standard crossing. -/
def overArc (ζo : ℝ → ℝ) (hζ : Continuous ζo) : C(unitInterval, E3) where
  toFun s := !₂[yParam s, yParam s, ζo (yParam s)]
  continuous_toFun := by unfold yParam; fun_prop

/-- The under strand `s ↦ (-y, y, ζu y)` of the standard crossing. -/
def underArc (ζu : ℝ → ℝ) (hζ : Continuous ζu) : C(unitInterval, E3) where
  toFun s := !₂[-yParam s, yParam s, ζu (yParam s)]
  continuous_toFun := by unfold yParam; fun_prop

/-- **The model of Seifert's surface near a crossing.**  In the coordinates of a window the two
strands of a positive crossing are the diagonals of the square `[-1, 1]²`, both directed
upwards: the over strand `(y, y, ζo y)` and the under strand `(-y, y, ζu y)`.  The smoothing
along the orientation replaces them by the two arcs `x = ∓ ρ y`, which are disjoint and agree
with the diagonals for `|y| ≥ 1/2`.  The strands lie at height `0` for `|y| ≥ 3/4` and above the
plane between, the over strand higher at the crossing.  The band `X` lies over the region
between the two arcs, above the plane `z = 0`; below the height `ε₀` it consists of the vertical
walls over the two arcs, cut off by the strands where these are lower; it is a smooth surface
whose edge above the plane consists of the two strands; and it is a disc whose boundary circle
runs down the left arc, along the over strand, down the right arc and along the under strand. -/
structure BandModel where
  /-- The profile of the two arcs of the smoothing: they are the curves `|x| = ρ y`. -/
  ρ : ℝ → ℝ
  /-- The height of the over strand `(y, y, ζo y)`. -/
  ζo : ℝ → ℝ
  /-- The height of the under strand `(-y, y, ζu y)`. -/
  ζu : ℝ → ℝ
  /-- Below this height the band consists of vertical walls. -/
  ε₀ : ℝ
  /-- The band. -/
  X : Set E3
  contDiff_ρ : ContDiff ℝ ∞ ρ
  ρ_eq : ∀ y, 1 / 2 ≤ |y| → ρ y = |y|
  ρ_pos : ∀ y, 0 < ρ y
  ρ_le : ∀ y, |y| ≤ 3 / 4 → ρ y ≤ 3 / 4
  contDiff_ζo : ContDiff ℝ ∞ ζo
  contDiff_ζu : ContDiff ℝ ∞ ζu
  ζo_eq_zero : ∀ y, 3 / 4 ≤ |y| → ζo y = 0
  ζu_eq_zero : ∀ y, 3 / 4 ≤ |y| → ζu y = 0
  ζo_pos : ∀ y, |y| < 3 / 4 → 0 < ζo y
  ζu_pos : ∀ y, |y| < 3 / 4 → 0 < ζu y
  ζu_lt_ζo : ζu 0 < ζo 0
  ζo_eq_ζu : ∀ y, 1 / 2 ≤ |y| → ζo y = ζu y
  ε₀_pos : 0 < ε₀
  subset : ∀ q ∈ X, |q 1| ≤ 3 / 4 ∧ |q 0| ≤ ρ (q 1) ∧ 0 ≤ q 2 ∧ q 2 ≤ 1
  /-- Below the height `ε₀` the band consists of the vertical walls over the two arcs, up to the
  strands. -/
  low : ∀ q : E3, q 2 ≤ ε₀ →
    (q ∈ X ↔ |q 1| ≤ 3 / 4 ∧ |q 0| = ρ (q 1) ∧ 0 ≤ q 2 ∧ q 2 ≤ ζo (q 1))
  strands_subset : strands ζo ζu ⊆ X
  /-- Above the plane and off the strands the band is a smooth surface. -/
  isSurfaceAt : ∀ q ∈ X, 0 < q 2 → q ∉ strands ζo ζu → Knot.IsSurfaceAt X q
  /-- Above the plane the strands are the edge of the band. -/
  isSurfaceWithEdgeAt : ∀ q ∈ strands ζo ζu, 0 < q 2 →
    Knot.IsSurfaceWithEdgeAt X (strands ζo ζu) q
  /-- The band is a disc; its boundary circle runs down the left arc, along the over strand,
  down the right arc and along the under strand. -/
  isMarked : Surface.IsMarked X
    [Surface.reverseArc (liftArc (leftArc ρ contDiff_ρ.continuous)),
      overArc ζo contDiff_ζo.continuous,
      Surface.reverseArc (liftArc (rightArc ρ contDiff_ρ.continuous)),
      underArc ζu contDiff_ζu.continuous] 0 0

/-- Near the point `p` the subset `C` of the plane is a smooth regular curve: on some open set
that contains `p` it is the zero set of a smooth real function whose differential at `p` is not
zero. -/
def IsPlaneCurveAt (C : Set E2) (p : E2) : Prop :=
  ∃ (U : Set E2) (f : E2 → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f p ≠ 0 ∧
    C ∩ U = {z | f z = 0} ∩ U

/-- **The picture of Seifert's algorithm**, with Seifert circles indexed by `ι` and crossings by
`κ`: for every crossing an affine window `p ↦ center c + frame c p` of the plane, and for every
Seifert circle a list of arcs of the plane. -/
structure SeifertPicture (ι κ : Type*) where
  /-- The centre of the window of a crossing: the crossing point. -/
  center : κ → E2
  /-- The linear part of the window of a crossing. -/
  frame : κ → E2 ≃L[ℝ] E2
  /-- The arcs of a Seifert circle, in their order along the circle. -/
  chain : ι → List C(unitInterval, E2)

namespace SeifertPicture

variable {ι κ : Type*} (S : SeifertPicture ι κ)

/-- The window of the crossing `c`: the affine map of the plane which carries the coordinates of
the model to the plane of the picture. -/
def win (c : κ) (p : E2) : E2 := S.center c + S.frame c p

/-- The window of the crossing `c`, extended to `ℝ³` by the identity on heights. -/
def win3 (c : κ) (q : E3) : E3 := lift (S.win c (Diagram.vertProj q)) (q 2)

/-- An arc of the model, carried to the plane of the picture by the window of `c`. -/
def winArc (c : κ) (a : C(unitInterval, E2)) : C(unitInterval, E2) where
  toFun s := S.win c (a s)
  continuous_toFun := by unfold win; fun_prop

/-- The Seifert circle `j`: the union of its arcs. -/
def circle (j : ι) : Set E2 := ⋃ a ∈ S.chain j, range a

/-- **The knot of a picture**: the Seifert circles at height `0`, off the parts `|y| < 3/4` of
the windows, and the two strands of the model in every window. -/
def edge (M : BandModel) : Set E3 :=
  {q | q 2 = 0 ∧ Diagram.vertProj q ∈ (⋃ j, S.circle j) \ ⋃ c, S.win c '' zone} ∪
    ⋃ c, S.win3 c '' strands M.ζo M.ζu

/-- **The conditions on a picture**, for a model `M`: every Seifert circle is a closed chain of
arcs and a smooth curve; the circles are pairwise disjoint; so are the window squares; inside a
window the circles are the two arcs of the smoothing; these two arcs, directed upwards, are arcs
of the chains; and every circle has a point off the parts `|y| < 3/4` of the windows. -/
structure IsValid (M : BandModel) : Prop where
  isClosedChain : ∀ j, Surface.IsClosedChain (S.chain j)
  isPlaneCurveAt : ∀ j, ∀ p ∈ S.circle j, IsPlaneCurveAt (S.circle j) p
  disjoint : Pairwise fun j j' => Disjoint (S.circle j) (S.circle j')
  win_disjoint : Pairwise fun c c' => Disjoint (S.win c '' square) (S.win c' '' square)
  inter_win : ∀ c, (⋃ j, S.circle j) ∩ S.win c '' square = S.win c '' (arcs M.ρ ∩ square)
  left_mem : ∀ c, ∃ j, S.winArc c (leftArc M.ρ M.contDiff_ρ.continuous) ∈ S.chain j
  right_mem : ∀ c, ∃ j, S.winArc c (rightArc M.ρ M.contDiff_ρ.continuous) ∈ S.chain j
  exists_free : ∀ j, ∃ p ∈ S.circle j, p ∉ ⋃ c, S.win c '' zone

end SeifertPicture

end Knot.SeifertAlgorithm
