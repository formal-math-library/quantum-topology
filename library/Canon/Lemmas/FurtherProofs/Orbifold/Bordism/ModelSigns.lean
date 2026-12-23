/-
Signs on the parts of composites over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds

/-!
# Signs on the parts of composites over orbifolds

At a long neck in a composite the ends of the parts are listed in another order, and they begin
later.  Coherent signs stay coherent, and the numbers of solutions stay the same.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.Model.leftSigns`,
  `FurtherProofs.Orbifold.Bordism.Model.rightSigns`,
  `FurtherProofs.Orbifold.Bordism.Model.outerSigns`: the orientations for these ends.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsCoherent.leftSigns`, `rightSigns`, `outerSigns`: coherent
  orientations.
* `FurtherProofs.Orbifold.Bordism.Model.number_leftSigns`, `number_rightSigns`,
  `number_outerSigns`: the numbers of solutions.
-/

open scoped Manifold
open Function Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {a : ℝ} (ha : 0 ≤ a) {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {U : Set Λ}

section Left

variable [IsEmpty η'] [Finite ι₁] [Finite κ₁] [Finite η]

/-- The orientations for the later ends of the first part. -/
def Model.leftSigns (m : L.Model) {P : Family m.bundle Λ}
    (o : ∀ x, P.Signs (m.ends.withLimits x)) :
    ∀ x, P.Signs ((m.leftEnds.late ha).withLimits x) :=
  (m.leftEnds.isShift_late ha).signs (m.isReindexed_leftEnds.signs o)

variable {m : L.Model} {P : Family m.bundle Λ} {o : ∀ x, P.Signs (m.ends.withLimits x)} {r r'}

theorem IsCoherent.leftSigns (h : IsCoherent r r' P o) :
    (m.leftEnds.late ha).IsCoherent (fun k => Sum.elim r r' (leftOrder ι₁ κ₁ η η' k))
      (Sum.rec (fun k => (K k).degree) fun k => (Sum.elim N₁ N₁' k).degree)
      (Sum.rec (fun k => (K k).signs) fun k => (Sum.elim N₁ N₁' k).signs) P (m.leftSigns ha o) :=
  (m.isReindexed_leftEnds.isCoherent (fun _ => rfl) (by rintro (k | k | k) <;> rfl)
    (by rintro (k | k | k) <;> rfl) h).late ha

theorem Model.number_leftSigns [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    {c : Λ → (L.Space → FormSpace) → Φ} (x : ∀ i, (N₁ i).Generator) (y : ∀ k, (N₁' k).Generator)
    (s : ∀ k, (K k).Generator) :
    (P.problem c).number {z | z.2 ∈ (m.leftEnds.late ha).withLimits (Sum.rec s (limits x y)) ∧
      z.1 ∈ U} (m.leftSigns ha o (Sum.rec s (limits x y))).sgn =
      entries o (P.problem c) U (Sum.rec x isEmptyElim) (Sum.rec y s) := by
  refine (m.leftEnds.isShift_late ha).number_signs.trans (m.isReindexed_leftEnds.number_signs ?_)
  rintro (k | k | k) <;> rfl

end Left

section Right

variable [IsEmpty η'] [Finite ι₂] [Finite κ₂] [Finite η]

/-- The orientations for the later ends of the second part. -/
def Model.rightSigns (m : R.Model) {P : Family m.bundle Λ}
    (o : ∀ x, P.Signs (m.ends.withLimits x)) :
    ∀ x, P.Signs ((m.rightEnds.late ha).withLimits x) :=
  (m.rightEnds.isShift_late ha).signs (m.isReindexed_rightEnds.signs o)

variable {m : R.Model} {P : Family m.bundle Λ} {o : ∀ x, P.Signs (m.ends.withLimits x)} {r r'}

theorem IsCoherent.rightSigns (h : IsCoherent r r' P o) :
    (m.rightEnds.late ha).IsCoherent (fun k => Sum.elim r r' (rightOrder ι₂ κ₂ η η' k))
      (Sum.rec (fun k => (K k).degree) fun k => (Sum.elim N₂ N₂' k).degree)
      (Sum.rec (fun k => (K k).signs) fun k => (Sum.elim N₂ N₂' k).signs) P (m.rightSigns ha o) :=
  (m.isReindexed_rightEnds.isCoherent (fun _ => rfl) (by rintro (k | k | k) <;> rfl)
    (by rintro (k | k | k) <;> rfl) h).late ha

theorem Model.number_rightSigns [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    {c : Λ → (R.Space → FormSpace) → Φ} (x : ∀ i, (N₂ i).Generator) (y : ∀ k, (N₂' k).Generator)
    (s : ∀ k, (K k).Generator) :
    (P.problem c).number {z | z.2 ∈ (m.rightEnds.late ha).withLimits (Sum.rec s (limits x y)) ∧
      z.1 ∈ U} (m.rightSigns ha o (Sum.rec s (limits x y))).sgn =
      entries o (P.problem c) U (Sum.rec x s) (Sum.rec y isEmptyElim) := by
  refine (m.rightEnds.isShift_late ha).number_signs.trans (m.isReindexed_rightEnds.number_signs ?_)
  rintro (k | k | k) <;> rfl

end Right

section Outer

variable [Finite ι₁] [Finite κ₁] [Finite ι₂] [Finite κ₂]

/-- The orientations for the later ends of a composite. -/
def Model.outerSigns (m : X.Model) {P : Family m.bundle Λ}
    (o : ∀ x, P.Signs (m.ends.withLimits x)) :
    ∀ x, P.Signs ((m.outerEnds.late ha).withLimits x) :=
  (m.outerEnds.isShift_late ha).signs (m.isReindexed_outerEnds.signs o)

variable {m : X.Model} {P : Family m.bundle Λ} {o : ∀ x, P.Signs (m.ends.withLimits x)} {r r'}

theorem IsCoherent.outerSigns (h : IsCoherent r r' P o) :
    (m.outerEnds.late ha).IsCoherent
      (fun k => Sum.elim r r' (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂ k))
      (Sum.rec (fun k => (Sum.elim N₁ N₁' k).degree) fun k => (Sum.elim N₂ N₂' k).degree)
      (Sum.rec (fun k => (Sum.elim N₁ N₁' k).signs) fun k => (Sum.elim N₂ N₂' k).signs) P
        (m.outerSigns ha o) :=
  (m.isReindexed_outerEnds.isCoherent (fun _ => rfl) (by rintro ((k | k) | (k | k)) <;> rfl)
    (by rintro ((k | k) | (k | k)) <;> rfl) h).late ha

theorem Model.number_outerSigns [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    {c : Λ → (X.Space → FormSpace) → Φ} (x : ∀ i, (Sum.elim N₁ N₂ i).Generator)
    (y : ∀ k, (Sum.elim N₁' N₂' k).Generator) :
    (P.problem c).number {z | z.2 ∈ (m.outerEnds.late ha).withLimits
      (Sum.rec (limits (fun i => x (.inl i)) fun k => y (.inl k))
        (limits (fun i => x (.inr i)) fun k => y (.inr k))) ∧ z.1 ∈ U} (m.outerSigns ha o
          (Sum.rec (limits (fun i => x (.inl i)) fun k => y (.inl k))
            (limits (fun i => x (.inr i)) fun k => y (.inr k)))).sgn =
      entries o (P.problem c) U x y := by
  refine (m.outerEnds.isShift_late ha).number_signs.trans (m.isReindexed_outerEnds.number_signs ?_)
  rintro ((k | k) | (k | k)) <;> rfl

end Outer

end FurtherProofs.Orbifold.Bordism
