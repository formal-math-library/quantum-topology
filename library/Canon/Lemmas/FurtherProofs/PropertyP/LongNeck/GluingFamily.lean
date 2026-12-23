/-
Data in general position on the halves of a twisted space, and the pairs of their solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ExpLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularToward
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignPatterns

/-!
# Solutions on both halves

The solutions with insertions on a twisted space with a long neck are glued from pairs of solutions
on both halves which have the same limit on the neck.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsNeckSystem S V x m`: the critical points of a neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData`: data on a half in general position.
* `FurtherProofs.PropertyP.TwistedHalf.IsGluingFamily`: all pairs of solutions which fit together.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*} {ϑ : Type} [Fintype ϑ]

/-- The critical points `x` of the equation with the term `S` on a neck have the levels `m`.  They
are quiet and pairwise not equivalent, solutions between them raise the levels, and the set `V`
meets every component of the neck. -/
structure SliceTerm.IsNeckSystem (S : SliceTerm hf pairTwist) (V : Set N)
    (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) : Prop where
  isQuietSystem : S.IsQuietSystem x
  eq_of_isGaugeEquivalent {k k' : κ} : IsGaugeEquivalent f pairTwist (x k) (x k') → k = k'
  isSteep : S.IsSteep x m
  exists_abs_function_le : ∃ β : ℝ, ∀ B, IsConnection J pairTwist B → |S.function B| ≤ β
  inter_connectedComponent_nonempty (y : N) : (V ∩ connectedComponent y).Nonempty

namespace TwistedHalf

/-- The perturbation `P` and the insertions `C` at the places `l` on a half are in general position:
the index of a solution, which is twice the charge and the level of its limit, less `a`, is at least
twice the number of the conditions which hold, and the solutions of the smallest index at which all
conditions hold are regular. -/
structure IsRegularData (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (S : SliceTerm hf pairTwist) (V : Set N) (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) (a : ℝ)
    (l : List (Place L.toPiece)) (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ) : Prop where
  isCountData : L.IsCountData S V l P C
  isGenericHalf : IsGenericHalf L.toPiece.isLocalFrameOn P hf x A L.neck C m a
  isRegularInsertion {k : κ} {b : ℝ} {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)} :
    2 * b + m k - a = 2 * (l.length : ℝ) →
      z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b →
        IsRegularInsertion L.toPiece.isLocalFrameOn P C z.1 z.2

/-- **All pairs of solutions on both halves which fit together.**  The solutions `a j` and `b j`
with insertions at the points `p j` and `p' j` tend to the same connections `ξ j` and `η j` on the
neck.  Every pair of solutions with the same limit `x k` is represented, for all ways to identify
the limits, and no two members of the family are equivalent. -/
structure IsGluingFamily (L : TwistedHalf f A c)
    (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
    (hf : IsLocalFrameOn J E' ∞ f univ) (hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ)
    (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) (a₁ a₂ : ℝ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
    (C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ ϑ ℂ)
    (C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ ϑ ℂ) {α : Type*}
    (ξ a : α → Fin 4 → L.toPiece → ℍ[ℝ]) (p : α → ι₁ → L.toPiece)
    (η b : α → Fin 4 → R.toPiece → ℍ[ℝ]) (p' : α → ι₂ → R.toPiece) : Prop where
  isRegularToward_left (j : α) :
    IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime (ξ j) (a j) (p j)
  isRegularToward_right (j : α) :
    IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime (η j) (b j) (p' j)
  apply_neck (j : α) (n : Fin 4) (t t' : ℝ) (y : N) : 1 ≤ t → 1 ≤ t' →
    ξ j n (L.neck (t, y)) = η j n (R.neck (t', y))
  eq_of_gaugeTransform {j j' : α} {g : L.toPiece → ℍ[ℝ]} {h : R.toPiece → ℍ[ℝ]} :
    g ∈ gaugeGroup (𝓡 4) pairTwist → h ∈ gaugeGroup (𝓡 4) pairTwist →
    gaugeTransform L.toPiece.frame g (a j) = a j' → gaugeTransform R.toPiece.frame h (b j) = b j' →
    p j = p j' → p' j = p' j' →
    (∀ ε > 0, ∃ t₀, ∀ t ≥ t₀, ∀ y, ‖g (L.neck (t, y)) - h (R.neck (t, y))‖ ≤ ε) → j = j'
  exists_gauge {k : κ} {b₁ b₂ : ℝ} {z₁ : (Fin 4 → L.toPiece → ℍ[ℝ]) × (ι₁ → L.toPiece)}
    {z₂ : (Fin 4 → R.toPiece → ℍ[ℝ]) × (ι₂ → R.toPiece)} :
    2 * b₁ + m k - a₁ = 2 * (Fintype.card ι₁ : ℝ) → 2 * b₂ - m k - a₂ = 2 * (Fintype.card ι₂ : ℝ) →
    z₁ ∈ insertionsToward L.toPiece.isLocalFrameOn P₁ hf A L.neck C₁ (x k) b₁ →
    z₂ ∈ insertionsToward R.toPiece.isLocalFrameOn P₂ hf' (fun y => -A y) R.neck C₂ (-x k) b₂ →
      ∃ (A₁ : Fin 4 → L.toPiece → ℍ[ℝ]) (A₂ : Fin 4 → R.toPiece → ℍ[ℝ]) (w₁ w₂ : N → ℍ[ℝ]),
        IsGaugeEquivalent L.toPiece.frame pairTwist z₁.1 A₁ ∧
        IsGaugeEquivalent R.toPiece.frame pairTwist z₂.1 A₂ ∧
        w₁ ∈ gaugeGroup J pairTwist ∧ w₂ ∈ gaugeGroup J pairTwist ∧
        HasFormLimit L.neckTime A L.neck A₁ (gaugeTransform f w₁ (x k)) ∧
        HasFormLimit R.neckTime (fun y => -A y) R.neck A₂ (-gaugeTransform f w₂ (x k)) ∧
        ∀ γ ∈ signFunctions N, ∃ j, ∃ u ∈ gaugeGroup (𝓡 4) pairTwist,
          ∃ v ∈ gaugeGroup (𝓡 4) pairTwist,
          (∀ t t' y, 1 ≤ t → 1 ≤ t' →
            w₁ y * u (L.neck (t, y)) = ((γ y : ℤ) : ℝ) • (w₂ y * v (R.neck (t', y)))) ∧
          a j = gaugeTransform L.toPiece.frame u A₁ ∧ b j = gaugeTransform R.toPiece.frame v A₂ ∧
            p j = z₁.2 ∧ p' j = z₂.2

end TwistedHalf

end FurtherProofs.PropertyP
