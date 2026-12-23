/-
The number of monopoles with a clock, if there is only one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Constant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries

/-!
# Only one monopole with a clock

If the monopoles with a clock in a region are equivalent to a regular one, then their number is its
sign.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOnlySolution P K h b v`: the pair `v` is the
  only monopole in `K` with the clock `h = 0` in the region `b < 0`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.clockEntries_eq_sgn`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_clockEntries_eq`: on cobordisms.
* `FurtherProofs.MonopoleKnot.CountedDatum.clockEntries_eq_sgn`,
  `FurtherProofs.MonopoleKnot.CountedDatum.exists_clockEntries_eq`: on cylinders.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOnlySolution.sgn_comp`: the sign for other
  coordinates of the clock.
-/

open scoped Manifold ContDiff
open Manifold Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The pair `v` is a regular monopole in `K` with the clock `h = 0` in the region `b < 0`.  All
others are equivalent to it. -/
structure SpincBundle.Family.IsOnlySolution (P : S.Family Unit) (K : Set (M → PairSpace))
    (h : (M → PairSpace) → Φ) (b : (M → PairSpace) → ℝ) (v : M → PairSpace) : Prop where
  isSolution : (P.problem fun _ => h).IsSolution ((), v)
  mem : v ∈ K
  neg : b v < 0
  isRegular : (P.problem fun _ => h).IsRegular ((), v)
  isGaugeEquivalent (w : M → PairSpace) : w ∈ K → b w < 0 →
    (P.problem fun _ => h).IsSolution ((), w) → (P.problem fun _ => h).IsRegular ((), w) →
      S.theory.IsGaugeEquivalent v w

variable {P : S.Family Unit} {K : Set (M → PairSpace)} {o : P.Signs K} {h : (M → PairSpace) → Φ}
  {b : (M → PairSpace) → ℝ} {v : M → PairSpace}

/-- The sign of the only monopole for other coordinates of the clock. -/
theorem SpincBundle.Family.IsOnlySolution.sgn_comp {Φ' : Type*} [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] {Λ : Φ ≃L[ℝ] Φ'}
    (hv : P.IsOnlySolution K (fun w => Λ (h w)) b v) :
    o.sgn ((), v) ((P.problem fun _ w => Λ (h w)).linearization ((), v)) =
      basisSign Λ * o.sgn ((), v) ((P.problem fun _ => h).linearization ((), v)) := by
  obtain ⟨L, hL, hi⟩ := (Problem.isRegular_change_iff (P := P.problem fun _ => h) (z := ((), v))
    (.refl ℝ Unit) Λ).1 hv.isRegular
  have hu : ((), v) ∈ P.solutions K :=
    ⟨⟨hv.isSolution.isField, hv.isSolution.equation_eq_zero, rfl⟩, hv.mem⟩
  have h1 := Orientation.signOf_comp_equiv o (z := ⟨((), v), hu⟩)
    (Family.fst_comp_eq_fieldOperator hL hv.isSolution.isField) hi (.refl ℝ Unit) Λ
  rw [basisSign_refl, one_mul] at h1
  have h2 := (hL.change (z := ((), v)) (.refl ℝ Unit) Λ).linearization_eq
  exact (congrArg (o.sgn ((), v)) h2).trans ((dif_pos hu).trans (h1.trans
    (congrArg (basisSign Λ * ·) ((congrArg (o.sgn ((), v)) hL.linearization_eq).trans
      (dif_pos hu)).symm)))

variable (hv : P.IsOnlySolution K h b v)
include hv

/-- The number of monopoles is the sign of the only one. -/
private theorem SpincBundle.Family.IsOnlySolution.number_eq [I.Boundaryless] [T2Space M]
    (ho : o.IsInvariant) (hh : S.theory.IsCondition fun _ : Unit => h) :
    (P.problem fun _ => h).number {z | z.2 ∈ K ∧ b z.2 < 0} o.sgn =
      o.sgn ((), v) ((P.problem fun _ => h).linearization ((), v)) := by
  have h2 := Problem.count_eq_sum (P.problem fun _ => h) (R := {((), v)})
    (K := {z | z.2 ∈ K ∧ b z.2 < 0}) (fun z hz w hw => ho.sgn_eq hh
      ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1⟩
      ⟨⟨hw.1.isField, hw.1.equation_eq_zero, rfl⟩, hw.2.1⟩)
    (fun z hz => Finset.mem_singleton.1 hz ▸ ⟨⟨hv.isSolution, hv.mem, hv.neg⟩, hv.isRegular⟩)
    fun z hz hz' => ⟨_, ⟨Finset.mem_singleton_self _, rfl,
      hv.isGaugeEquivalent z.2 hz.2.1 hz.2.2 hz.1 hz'⟩, fun w hw => Finset.mem_singleton.1 hw.1⟩
  rwa [Finset.sum_singleton] at h2

/-- The sign of the only monopole is one or minus one. -/
private theorem SpincBundle.Family.IsOnlySolution.exists_sgn_eq :
    ∃ σ : ℤˣ, o.sgn ((), v) ((P.problem fun _ => h).linearization ((), v)) = σ := by
  obtain ⟨L, hL, hi⟩ := hv.isRegular
  have hu : ((), v) ∈ P.solutions K :=
    ⟨⟨hv.isSolution.isField, hv.isSolution.equation_eq_zero, rfl⟩, hv.mem⟩
  have h1 := o.sign_eq_one_or (z := ⟨((), v), hu⟩)
    ((corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL hv.isSolution.isField))
    (isInvertible_bordered hi)
  have h2 := (congrArg (o.sgn ((), v)) hL.linearization_eq).trans (dif_pos hu)
  exact h1.elim (fun h1 => ⟨1, h2.trans h1⟩) fun h1 => ⟨-1, h2.trans h1⟩

end Family

section Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N N' : CountedDatum} {V : S.Continuation N N'} {P : S.Family Unit}
  {hP : P.IsCylindrical V} {h : (M → PairSpace) → Φ} {b : (M → PairSpace) → ℝ}
  {s : N.CriticalClass} {t : N'.CriticalClass} (hh : S.theory.IsCondition fun _ : Unit => h)
  {v : M → PairSpace} (hv : P.IsOnlySolution
    (withLimits (SpincBundle.Ends.toEnd V) (SpincBundle.Continuation.limits s t)) h b v)
include hh hv

/-- **The number of monopoles** is the sign of the only one. -/
theorem SpincBundle.Continuation.clockEntries_eq_sgn : V.clockEntries hP h b s t =
    (V.signs.signs hP (limits s t)).sgn ((), v) ((P.problem fun _ => h).linearization ((), v)) :=
  hv.number_eq ((V.signs.isCoherent hP).isInvariant (limits s t)) hh

/-- The number of monopoles is one up to sign if there is only one of them. -/
theorem SpincBundle.Continuation.exists_clockEntries_eq :
    ∃ σ : ℤˣ, V.clockEntries hP h b s t = σ := by
  rw [clockEntries_eq_sgn hh hv]
  exact hv.exists_sgn_eq

end Continuation

section Cylinder

variable {N : CountedDatum} {s t : N.CriticalClass} {h : (ℝ × N.Slice → PairSpace) → Φ}
  {b : (ℝ × N.Slice → PairSpace) → ℝ} (hh : N.spinc.theory.IsCondition fun _ : Unit => h)
  {v : ℝ × N.Slice → PairSpace} (hv : (N.family Unit).IsOnlySolution
    (withLimits N.cylinder.toEnd (SliceDatum.limits s t)) h b v)
include hh hv

/-- **The number of trajectories** is the sign of the only one. -/
theorem CountedDatum.clockEntries_eq_sgn : N.clockEntries h b s t =
    (N.normalSigns.signs (SliceDatum.limits s t)).sgn ((), v)
      (((N.family Unit).problem fun _ => h).linearization ((), v)) :=
  hv.number_eq (N.isCoherent_normalSigns.isInvariant (SliceDatum.limits s t)) hh

/-- The number of trajectories is one up to sign if there is only one of them. -/
theorem CountedDatum.exists_clockEntries_eq : ∃ σ : ℤˣ, N.clockEntries h b s t = σ := by
  rw [clockEntries_eq_sgn hh hv]
  exact hv.exists_sgn_eq

end Cylinder

end FurtherProofs.MonopoleKnot
