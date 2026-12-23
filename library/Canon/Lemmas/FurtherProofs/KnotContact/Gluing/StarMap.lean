/-
Maps and curves near buildings of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Necks
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star

/-!
# Maps and curves near buildings

The discs of a building are glued to maps that depend on the length of the necks.  Near these maps
there are holomorphic curves, after motions of the domain which move the punctures of the upper disc
and, at their own scales, those of the lower discs.

## Main definitions

* `KnotContact.Gluing.starPiece D E p δ lam T u`: a map near a building as a piece.
* `KnotContact.Gluing.StarMap`: maps near a building for all lengths of the necks.
* `KnotContact.Gluing.Piece.IsNearCurve`: holomorphic curves near the map of a piece.
* `KnotContact.Gluing.starPlace`, `KnotContact.Gluing.starUnit`, `KnotContact.Gluing.starPuncture`:
  where the motions carry the punctures, and the scales of the lower discs after them.
-/

open MeasureTheory Set Filter Topology Bornology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsCurve relDist)
open ScaledHalfPlane (area)

/-- After the motion with the parameters `q` the curve `g` is the map of the piece `P`, displaced by
the vectors `v`, on which the added equations are zero.  The vectors and the motion have size at
most `ε`, and `g` has the limits of the map at the punctures and at infinity. -/
structure Piece.IsNearCurve {U Q : Type*} (L : Set Phase) (N : Phase → Phase) (ε : ℝ)
    (P : Piece U Q) (v : ℂ → Vec) (q : U → ℝ) (g : ℂ → Phase) : Prop where
  norm_le : ∀ z ∈ upperHalf \ P.marks, ‖v z‖ ≤ ε
  norm_part_le : ∀ z, ‖P.motion.part z q‖ ≤ ε
  form_eq_zero : ∀ i, ((P.form i).sum fun z ℓ => ℓ (v z)) = 0
  map_eq : ∀ z ∈ upperHalf \ P.marks,
    g (P.motion.map q z) = nearby N P.target.acs (P.map z) (v z)
  isCurve : IsCurve P.target.acs L upperHalf
    {z | ∀ a : ℝ, (a : ℂ) ∈ P.marks → z ≠ P.motion.map q a} g
  tendsto : ∀ a : ℝ, (a : ℂ) ∈ P.marks → Tendsto
    (fun z => relDist (g (P.motion.map q z)) (P.map z)) (𝓝[upperHalf \ P.marks] (a : ℂ)) (𝓝 0)
  tendsto_top : Tendsto (fun z => relDist (g (P.motion.map q z)) (P.map z))
    (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)

variable {ι ν : Type*} {k n : ℕ} {k' n' : ι → ℕ}

/-- The parameters of motions near a building. -/
abbrev StarParameter (k : ℕ) (k' : ι → ℕ) : Type _ :=
  (Fin k × Fin 2 ⊕ Unit) ⊕ Σ i, Fin (k' i) × Fin 2

/-- A map near a building of framed discs as a piece, if the disc `E i` is seen at the scale
`lam i`. -/
def starPiece [Fintype ι] [DecidableEq ι] (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p : ι → Fin k) (δ : ℝ) (lam : ι → ℝ) (T : Target) (u : ℂ → Phase) :
    Piece (StarParameter k k') (Fin n ⊕ Σ i, Fin (n' i)) :=
  D.closedPiece.glue (fun i => (E i).openPiece) (fun i => D.point (p i)) lam δ T u

/-- The places of the punctures of the upper disc after a motion. -/
def starPlace (D : MarkedDisc k n) (q : StarParameter k k' → ℝ) (j : Fin k) : ℝ :=
  D.point j + D.radius * q (.inl (.inl (j, 0)))

/-- The scales of the lower discs after a motion. -/
def starUnit (p : ι → Fin k) (lam : ι → ℝ) (q : StarParameter k k' → ℝ) (j : Fin k) : ℝ :=
  (1 + q (.inl (.inl (j, 1)))) * Function.extend p lam 1 j

/-- The punctures of a map near a building after a motion. -/
def starPuncture (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k) (δ : ℝ)
    (lam : ι → ℝ) (q : StarParameter k k' → ℝ) : StarIndex p k' → ℝ :=
  Sum.elim (fun j => starPlace D q j) fun x => starPlace D q (p x.1) + starUnit p lam q (p x.1) *
    ((E x.1).point x.2 + (E x.1).radius * (lam x.1 ^ δ * q (.inr ⟨x.1, (x.2, 0)⟩)))

/-- Maps `map s` near a building of framed discs for the targets `T s`, which have necks of the
length `s`.  Their linearised equations have bounds that do not depend on `s`. -/
structure StarMap [Fintype ι] [DecidableEq ι] (𝒯 : Set Target) (L : Set Phase) (N : Phase → Phase)
    (V : Cylinders ν) (δ ε : ℝ) (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p : ι → Fin k) (e : Fin k → ν) (T : ℝ → Target) where
  /-- The radius of the half discs into which the lower discs are put. -/
  radius : ℝ
  /-- The radius of the half disc in which the lower discs live, and a bound for all discs. -/
  size : ℝ
  /-- The logarithm of the width of the necks. -/
  margin : ℝ
  /-- The exponents of the cylinders on the necks. -/
  exponent : ι → ℝ
  /-- The translations of these cylinders at the upper disc. -/
  upper : ι → ℝ
  /-- Their translations at the lower discs. -/
  lower : ι → ℝ
  /-- The scales of the lower discs. -/
  scale : ℝ → ι → ℝ
  /-- The maps. -/
  map : ℝ → ℂ → Phase
  radius_pos : 0 < radius ∧ 4 * radius ≤ D.radius
  one_lt_margin : 1 < margin
  isNest : IsNest D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) radius size
  isConicMap : ∀ i, 0 < exponent i ∧ IsConicMap L (V.map (e (p i))) (exponent i)
  hasNecks : HasNecks D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i))
    (fun i => V.map (e (p i))) upper lower radius size ε
  scale_pos : ∀ s i, 0 < scale s i
  tendsto_scale : ∀ i, Tendsto (fun s => scale s i) atTop (𝓝 0)
  exp_neg : ∀ s i, Real.exp (-s) = upper i / lower i * scale s i ^ exponent i
  isGluedMap : ∀ η > 0, ∀ᶠ s in atTop,
    IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) (scale s)
      (fun _ => Real.exp (-s)) radius size margin η δ (T s) (map s)
  defect_le : ∀ η > 0, ∀ᶠ s in atTop,
    eLpNorm (defect N (T s).acs (starPiece D E p δ (scale s) (T s) (map s)).marks (map s)) 4
      (area (starPiece D E p δ (scale s) (T s) (map s)).marks
        (endWeight (starPiece D E p δ (scale s) (T s) (map s)).marks δ δ)) ≤ ENNReal.ofReal η
  exists_isFramed : ∃ (m : ℕ) (C M : ℝ), ∀ᶠ s in atTop,
    (starPiece D E p δ (scale s) (T s) (map s)).IsFramed 𝒯 L N m C M
      (endWeight (starPiece D E p δ (scale s) (T s) (map s)).marks δ δ)

end KnotContact.Gluing

end
