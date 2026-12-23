import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ReducedPair
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul

/-!
# The row of the crossing of two strands

Minus the reduced potential of two strands is the product of `g₂₁ y₁₂ / Δ` and
`g₁₁ (x₁₁ - x₂₂) + g₂₁ x₁₂`.  The group multiplies both by characters, so this row is equivariant if
the group acts on its generator by a character.

## Main definitions

* `FurtherTheory.crossingCharacter`: this character.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory

/-- The character `λ² μ (b₂)₁₁ / (b₁)₁₁`. -/
def crossingCharacter : EquivGroup Unit 2 2 →* ℂˣ :=
  (scaleCharacter Unit 2 2 ^ 2 * muCharacter Unit 2 2).comp (strongProj Unit 2 2) *
    (copyEntry Unit 1 0 * (copyEntry Unit 0 0)⁻¹)

theorem coe_crossingCharacter (h : EquivGroup Unit 2 2) : (crossingCharacter h : ℂ) =
    (h.2.2.1 : ℂ) ^ 2 * h.2.2.2 * ((OblomkovRozansky.borelEntry 0 (h.2.1 1) : ℂ) *
      (OblomkovRozansky.borelEntry 0 (h.2.1 0) : ℂ)⁻¹) := by
  show ((h.2.2.1 ^ 2 * h.2.2.2 * (OblomkovRozansky.borelEntry 0 (h.2.1 1) *
    (OblomkovRozansky.borelEntry 0 (h.2.1 0))⁻¹) : ℂˣ) : ℂ) = _
  simp

theorem crossingCharacter_mem :
    (fun h => (crossingCharacter h : ℂ)) ∈ equivGroupRing unitFunctions 2 2 :=
  mul_mem (mul_mem (pow_mem scaleCharacter_mem 2) muCharacter_mem).2.1
    (mul_mem (copyEntry_mem 1 0) (copyEntry_inv_mem 0 0))

/-- The action of the group on the generator of the row, the only one for two strands. -/
abbrev crossingAction : Representation ℂ (EquivGroup Unit 2 2) (Root 2 1 → ℂ) :=
  characterAction fun _ => crossingCharacter

theorem crossingAction_rational : IsRationalRep unitFunctions crossingAction :=
  characterAction_rational fun _ => crossingCharacter_mem

/-- The function `g₂₁ y₁₂ / Δ`. -/
def crossingLeft (z : (reducedSpace 2).Point) : ℂ :=
  z.g.val 1 0 * z.Y 0 1 / z.g.val.det

/-- The function `g₁₁ (x₁₁ - x₂₂) + g₂₁ x₁₂`. -/
def crossingRight (z : (reducedSpace 2).Point) : ℂ :=
  z.g.val 0 0 * (z.X 0 0 - z.X 1 1) + z.g.val 1 0 * z.X 0 1

theorem crossingLeft_eq :
    crossingLeft = fun z => ReducedPair.lowerEntry z * ReducedPair.scaledEntry z := by
  funext z
  rw [crossingLeft, ReducedPair.lowerEntry, ReducedPair.scaledEntry, div_eq_mul_inv, mul_assoc]

theorem crossingRight_eq : crossingRight = ReducedPair.framedEntry := by
  funext z
  rw [crossingRight, ReducedPair.framedEntry, mul_comm, mul_comm (z.g.val 1 0)]

theorem crossingLeft_mem : crossingLeft ∈ (reducedSpace 2).ring :=
  crossingLeft_eq ▸ mul_mem ReducedPair.lowerEntry_mem ReducedPair.scaledEntry_mem

theorem crossingRight_mem : crossingRight ∈ (reducedSpace 2).ring :=
  crossingRight_eq ▸ ReducedPair.framedEntry_mem

variable (h : EquivGroup Unit 2 2) (z : (reducedSpace 2).Point)

theorem crossingLeft_smul : (fun _ : Root 2 1 => crossingLeft (h • z)) =
    (h.2.2.2 : ℂ) • crossingAction h fun _ => crossingLeft z := by
  funext k
  show crossingLeft (h • z) = h.2.2.2 * (crossingCharacter h * crossingLeft z)
  rw [crossingLeft_eq]
  dsimp only
  rw [ReducedPair.lowerEntry_smul, ReducedPair.scaledEntry_smul, coe_crossingCharacter]
  field_simp

theorem crossingRight_smul (v : Root 2 1 → ℂ) :
    ∑ k, crossingRight (h • z) * crossingAction h v k =
      h.2.2.2 * ∑ k, crossingRight z * v k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show crossingRight (h • z) * (crossingCharacter h * v k) = _
  rw [crossingRight_eq, ReducedPair.framedEntry_smul, coe_crossingCharacter]
  field_simp

theorem crossingLeft_mul_crossingRight :
    ∑ _k : Root 2 1, crossingLeft z * crossingRight z = -reducedPotential 2 z := by
  rw [Finset.sum_const, Finset.card_univ, ← ReducedPair.neg_reducedPotential, crossingLeft_eq,
    crossingRight_eq]
  refine (one_smul ℕ _).trans ?_
  ring

end FurtherTheory
