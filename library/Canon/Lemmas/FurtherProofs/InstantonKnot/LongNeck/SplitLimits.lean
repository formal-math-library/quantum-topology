/-
The limits at the ends of a four-manifold, one end first.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinAt

/-!
# Limits at the ends in another order

The connections with given limits at the ends of a four-manifold do not depend on the order of the
ends.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.near_split`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.withLimits_split`: one end first.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.near_swap`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.withLimits_swap`: the two kinds of ends in
  the other order.
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

section Split

variable (W : F.Ends N ε) {k : κ} {σ : ℝ} (hσ : ε k = σ)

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

end Split

variable {κ' : Type*} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  (W : F.Ends (Sum.elim N N') (Sum.elim ε ε'))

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

end FurtherProofs.InstantonKnot
