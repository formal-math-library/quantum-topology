/-
Maps of the half plane with invertible linearised equations, and their gluing.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Nearby

/-!
# Pieces

A piece is a map of the half plane with motions of its punctures and with added equations that make its
linearised equation invertible.  At some punctures of a piece other ones are put in at small scales;
the weight of the function spaces falls off at all finite punctures, at infinity it falls off for the
first piece and grows for those that are put in.

## Main definitions

* `KnotContact.Gluing.endWeight X δ δ'`: the weights.
* `KnotContact.Gluing.jetDist r u u' z`: the distance of two maps with their derivatives.
* `KnotContact.Gluing.AgreeAlong T T' u O`: two targets that agree along a map.
* `KnotContact.Gluing.Piece U Q`, `KnotContact.Gluing.Piece.IsFramed`: pieces and their bounds.
* `KnotContact.Gluing.Piece.glue`: a map near several pieces as a piece.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily relDist)
open ScaledHalfPlane (BorderedOperator area scale)

/-- The weight that decays with the exponent `δ` at the finite punctures, and with the exponent
`2 δ' - δ` at infinity. -/
def endWeight (X : Finset ℂ) (δ δ' : ℝ) (z : ℂ) : ℝ :=
  scale X z ^ (-δ) * (1 + ‖z‖ ^ 2) ^ δ'

/-- The distance of the maps `u` and `u'` at `z`, with that of their derivatives at the scale `r`, in
the cylindrical metric. -/
def jetDist (r : ℝ) (u u' : ℂ → Phase) (z : ℂ) : ℝ :=
  relDist (u' z) (u z) + r *
    (‖(ContinuousLinearMap.fst ℝ Space Space).comp
        (fderivWithin ℝ u' upperHalf z - fderivWithin ℝ u upperHalf z)‖ +
      ‖(u z).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp
        (fderivWithin ℝ u' upperHalf z - fderivWithin ℝ u upperHalf z)‖)

/-- The structures of `T` and `T'` agree near the values of `u` on `O`. -/
def AgreeAlong (T T' : Target) (u : ℂ → Phase) (O : Set ℂ) : Prop :=
  ∀ z ∈ O, ∀ y, relDist y (u z) ≤ 1 / 2 → T.acs y = T'.acs y

/-- A map of the half plane with motions of its domain and with added equations. -/
structure Piece (U Q : Type*) where
  /-- The target. -/
  target : Target
  /-- The marked points; the real ones are the punctures. -/
  marks : Finset ℂ
  /-- The map. -/
  map : ℂ → Phase
  /-- The motions. -/
  motion : Motion U
  /-- The added equations. -/
  form : Q → ℂ →₀ (Vec →L[ℝ] ℝ)

namespace Piece

variable {U Q : Type*} [DecidableEq U]

/-- The punctures. -/
def punctures (P : Piece U Q) : Finset ℝ :=
  (P.marks.filter fun a => a.im = 0).image Complex.re

/-- The linearised equation. -/
def operator (N : Phase → Phase) (P : Piece U Q) (w : ℂ → ℝ) : BorderedOperator 3 U Q :=
  linearised N P.target.acs P.marks w P.map P.motion P.form

/-- The linearised equation is invertible, with bounds for all data. -/
structure IsFramed [Fintype U] [Fintype Q] (𝒯 : Set Target) (L : Set Phase) (N : Phase → Phase)
    (n : ℕ) (C M : ℝ) (P : Piece U Q) (w : ℂ → ℝ) : Prop where
  mem : P.target ∈ 𝒯
  isAdmissible : (P.operator N w).IsAdmissible n C
  isInvertible : (P.operator N w).IsInvertible M
  isBoundedMap : IsBoundedMap L P.marks C P.map
  isMotion : P.motion.IsMotion P.punctures
  norm_part_le : ∀ z, ‖P.motion.part z‖ ≤ C
  eLpNorm_part_le : ∀ j, eLpNorm (fun z => P.motion.part z (Pi.single j 1)) 4 (area P.marks w) ≤
    ENNReal.ofReal C

/-- The map `u` for the target `T` as a piece, if it is near `P₀` away from the points `x i` and near
`P i`, in the coordinate `(z - x i) / lam i`, about `x i`. -/
def glue {ι : Type*} [Fintype ι] {U' Q' : ι → Type*} (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i))
    (x lam : ι → ℝ) (δ : ℝ) (T : Target) (u : ℂ → Phase) :
    Piece (U ⊕ Σ i, U' i) (Q ⊕ Σ i, Q' i) where
  target := T
  marks := (P₀.marks \ Finset.univ.image fun i => (x i : ℂ)) ∪
    Finset.univ.biUnion fun i => (P i).marks.image fun a => lam i * a + x i
  map := u
  motion := P₀.motion.glue (fun i => (P i).motion) x lam fun i => lam i ^ δ
  form := Sum.elim P₀.form fun k =>
    (lam k.1 ^ δ)⁻¹ • ((P k.1).form k.2).mapDomain fun a : ℂ => lam k.1 * a + x k.1

end Piece

end KnotContact.Gluing

end
