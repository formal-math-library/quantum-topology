/-
Maps near buildings in which a disc hangs at the last puncture of a disc that hangs itself.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Branch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Preglue

/-!
# Maps near branches

The discs of a branch are joined to maps that depend on the length of the necks.  First the discs
that hang at the middle disc are put into it, at small scales, and then the middle disc with them is
put into the first one.

## Main definitions

* `KnotContact.Gluing.branchPiece D₀ D₁ E p₀ p δ l lam T v u`: a map near a branch as a piece.
* `KnotContact.Gluing.BranchMap`: maps near a branch for all lengths of the necks.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders)
open ScaledHalfPlane (area)

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}

/-- The parameters of motions near the middle disc of a branch. -/
abbrev MiddleParameter (k₁ : ℕ) (k' : ι → ℕ) : Type _ :=
  Fin k₁ × Fin 2 ⊕ Σ i, Fin (k' i) × Fin 2

/-- The equality of such parameters is decidable. -/
abbrev decidableEqMiddleParameter : DecidableEq (MiddleParameter k₁ k') := inferInstance

attribute [local instance] decidableEqMiddleParameter

/-- The middle disc `D₁` with the discs `E i` in it, which are seen at the scales `lam i`, as a
piece. -/
def middlePiece (D₁ : MarkedDisc k₁ n₁) (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k₁) (δ : ℝ)
    (lam : ι → ℝ) (T : Target) (v : ℂ → Phase) :
    Piece (MiddleParameter k₁ k') (Fin n₁ ⊕ Σ i, Fin (n' i)) :=
  D₁.openPiece.glue (fun i => (E i).openPiece) (fun i => D₁.point (p i)) lam δ T v

/-- A map `u` near a branch as a piece.  Its middle part is seen at the scale `l` as the map `v`. -/
def branchPiece (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p₀ : Fin k₀) (p : ι → Fin k₁) (δ l : ℝ) (lam : ι → ℝ) (T : Target) (v u : ℂ → Phase) :
    Piece ((Fin k₀ × Fin 2 ⊕ Unit) ⊕ Σ _ : Unit, MiddleParameter k₁ k')
      (Fin n₀ ⊕ Σ _ : Unit, Fin n₁ ⊕ Σ i, Fin (n' i)) :=
  D₀.closedPiece.glue (fun _ : Unit => middlePiece D₁ E p δ lam T v) (fun _ => D₀.point p₀)
    (fun _ => l) δ T u

/-- Maps `map s` near a branch, with necks of the length `s`.  Their linearised equations have
bounds that do not depend on `s`. -/
structure BranchMap (𝒯 : Set Target) (L : Set Phase) (N : Phase → Phase) (V : Cylinders ν)
    (δ ε : ℝ) (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p₀ : Fin k₀) (p : ι → Fin k₁) (e₀ : Fin k₀ → ν) (e₁ : Fin k₁ → ν) (σ : ℝ) (T : Target) where
  /-- The radius of the half discs into which discs are put. -/
  radius : ℝ
  /-- The radius of the half disc in which they live, and a bound for all discs. -/
  size : ℝ
  /-- The logarithm of the width of the necks. -/
  margin : ℝ
  /-- The exponent of the cylinder on the first neck. -/
  exponent : ℝ
  /-- The exponents of the cylinders on the others. -/
  exponent' : ι → ℝ
  /-- The translations of the cylinder on the first neck at its two ends. -/
  shift : ℝ × ℝ
  /-- The translations of the others. -/
  shift' : ι → ℝ × ℝ
  /-- The scale of the middle disc. -/
  scale : ℝ → ℝ
  /-- The scales of the discs in it. -/
  scale' : ℝ → ι → ℝ
  /-- The middle disc joined with the discs in it. -/
  middle : ℝ → ℂ → Phase
  /-- The maps. -/
  map : ℝ → ℂ → Phase
  radius_pos : 0 < radius ∧ 4 * radius ≤ D₀.radius ∧ 4 * radius ≤ D₁.radius
  one_lt_margin : 1 < margin
  isNest : IsNest D₀.closedPiece (fun _ : Unit => D₁.openPiece) (fun _ => D₀.point p₀) radius size
  isNest_middle : IsNest D₁.openPiece (fun i => (E i).openPiece) (fun i => D₁.point (p i)) radius
    size
  isConicMap : 0 < σ * exponent ∧ IsConicMap L (V.map (e₀ p₀)) exponent
  isConicMap_middle : ∀ i, σ * exponent' i < 0 ∧ IsConicMap L (V.map (e₁ (p i))) (exponent' i)
  hasNecks : HasNecks D₀.closedPiece (fun _ : Unit => D₁.openPiece) (fun _ => D₀.point p₀)
    (fun _ => V.map (e₀ p₀)) (fun _ => shift.1) (fun _ => shift.2) radius size ε
  hasNecks_middle : HasNecks D₁.openPiece (fun i => (E i).openPiece) (fun i => D₁.point (p i))
    (fun i => V.map (e₁ (p i))) (fun i => (shift' i).1) (fun i => (shift' i).2) radius size ε
  scale_pos : ∀ s, 0 < scale s ∧ ∀ i, 0 < scale' s i
  tendsto_scale : Tendsto scale atTop (𝓝 0) ∧ ∀ i, Tendsto (fun s => scale' s i) atTop (𝓝 0)
  exp_eq : ∀ s, Real.exp (-(σ * s)) = shift.1 / shift.2 * scale s ^ exponent
  exp_eq_middle : ∀ s i, Real.exp (σ * s) = (shift' i).1 / (shift' i).2 * scale' s i ^ exponent' i
  isJoined : ∀ η > 0, ∀ᶠ s in atTop, IsJoined L D₀.map (fun _ : Unit => middle s)
    (fun _ => D₀.point p₀) (fun _ => scale s) (fun _ => Real.exp (-(σ * s))) (fun _ => η) (2 * size)
    radius margin (map s)
  isJoined_middle : ∀ η > 0, ∀ᶠ s in atTop, IsJoined L D₁.map (fun i => (E i).map)
    (fun i => D₁.point (p i)) (scale' s) (fun _ => Real.exp (σ * s)) (fun _ => η) size radius margin
    (middle s)
  defect_le : ∀ η > 0, ∀ᶠ s in atTop,
    let P := branchPiece D₀ D₁ E p₀ p δ (scale s) (scale' s) T (middle s) (map s)
    eLpNorm (defect N T.acs P.marks P.map) 4 (area P.marks (endWeight P.marks δ δ)) ≤
      ENNReal.ofReal η
  exists_isFramed : ∃ (m : ℕ) (C M : ℝ), ∀ᶠ s in atTop,
    let P := branchPiece D₀ D₁ E p₀ p δ (scale s) (scale' s) T (middle s) (map s)
    P.IsFramed 𝒯 L N m C M (endWeight P.marks δ δ)

end KnotContact.Gluing

end
