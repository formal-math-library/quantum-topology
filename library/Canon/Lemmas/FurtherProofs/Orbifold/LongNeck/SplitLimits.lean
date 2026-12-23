/-
The limits at the ends of a four-orbifold, one end first.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinAt
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.AttachedCylinder

/-!
# Limits at the ends in another order

The connections with given limits at the ends of a four-orbifold do not depend on the order of the
ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.near_split`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.withLimits_split`: one end first.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.near_swap`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.withLimits_swap`: the two kinds of ends in
  the other order.
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (forall_joinAt joinAt joinAt_eq_self)

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

section Split

variable (W : F.Ends N ε) {k : κ} {σ : ℝ} (hσ : ε k = σ)

omit [J.Boundaryless] in
/-- The connections near given ones at the ends, the end `k` first. -/
theorem near_split (B : ∀ i, {B // (Sum.elim (fun _ : Fin 1 => N k)
    (fun j : {j // j ≠ k} => N j) i).term.IsCritical B}) :
    (W.split k hσ).near B = W.near (joinAt k (B (.inl 0)) fun j => B (.inr j)) := by
  subst hσ
  refine ext fun A => exists_congr fun A₀ => exists_congr fun R => and_congr_right' <|
    and_congr_right' (Iff.trans ?_ (forall_joinAt (X := fun k => {B // (N k).term.IsCritical B})
      (p := fun k B => ∀ t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B.1 y))).symm)
  rw [Sum.forall, Fin.forall_fin_one]
  rfl

/-- The connections with given limits at the ends, the end `k` first. -/
theorem withLimits_split (x : ∀ i, (Sum.elim (fun _ : Fin 1 => N k)
    (fun j : {j // j ≠ k} => N j) i).CriticalClass) :
    (W.split k hσ).withLimits x = W.withLimits (joinAt k (x (.inl 0)) fun j => x (.inr j)) := by
  subst hσ
  refine ext fun A => exists_congr fun A₀ => exists_congr fun R => and_congr_right' <|
    and_congr_right' (Iff.trans ?_ (forall_joinAt (X := fun k => (N k).CriticalClass)
      (p := fun k x => (W.toEnd k).IsConstantAfter A₀ x R)).symm)
  rw [Sum.forall, Fin.forall_fin_one]
  rfl

/-- The connections with the limits `x` at the ends, the end `k` first. -/
theorem withLimits_split_self (x : ∀ k, (N k).CriticalClass) :
    (W.split k hσ).withLimits (Sum.rec (fun _ => x k) fun j => x j) = W.withLimits x :=
  (W.withLimits_split hσ _).trans (congrArg W.withLimits (joinAt_eq_self x))

end Split

variable {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  (W : F.Ends (Sum.elim N N') (Sum.elim ε ε'))

omit [J.Boundaryless] in
/-- The connections near given ones, the ends in the other order. -/
theorem near_swap (B : ∀ k, {B // (Sum.elim N' N k).term.IsCritical B}) :
    W.swap.near B = W.near (Sum.rec (fun k => B (.inr k)) fun k => B (.inl k)) := by
  refine ext fun A => exists_congr fun A₀ => exists_congr fun R => and_congr_right' <|
    and_congr_right' ?_
  rw [Sum.forall, Sum.forall, and_comm]
  rfl

/-- The connections with given limits, the ends in the other order. -/
theorem withLimits_swap (x : ∀ k, (Sum.elim N' N k).CriticalClass) :
    W.swap.withLimits x = W.withLimits (Sum.rec (fun k => x (.inr k)) fun k => x (.inl k)) := by
  refine ext fun A => exists_congr fun A₀ => exists_congr fun R => and_congr_right' <|
    and_congr_right' ?_
  rw [Sum.forall, Sum.forall, and_comm]
  rfl

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
