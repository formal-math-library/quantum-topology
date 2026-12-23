/-
The boundary formula for monopoles on bordisms in terms of the differentials of the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Losses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularLevel

/-!
# The boundary formula on bordisms

A monopole on a bordism which loses a trajectory becomes a pair of a monopole and a trajectory.  If
this is so for a family of equations, the boundary formula describes the monopoles on the boundary
of a set of parameters by the matrix `f` of the monopoles inside and by the differentials of the
ends.  If there are none on the boundary, the map `f` commutes with the differentials up to a sign.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.HasLosses`: lost trajectories belong to pairs.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.HasLosses.number_level_eq`: the boundary formula.
* `FurtherProofs.MonopoleKnot.Bordism.HasLosses.boundary_comp`: maps which commute with the
  differentials.
-/

open scoped Manifold ContDiff
open Set Manifold Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}
  {o : ∀ x, P.Signs (withLimits W.toEnd x)} {s s' : ℤ}

/-- The monopoles with the conditions `C` and with parameters in `U` which lose a trajectory at an
end belong to pairs of a monopole and a trajectory.  The pairs count with the factor `s` at the
incoming ends and with the factor `s'` at the outgoing ends. -/
def HasLosses (o : ∀ x, P.Signs (withLimits W.toEnd x)) (C : Λ → (M → PairSpace) → Φ) (U : Set Λ)
    (s s' : ℤ) : Prop :=
  ∀ x k, W.HasLoss x (P.problem C) U ((o x).sgn (Ψ := Φ × ℝ)) k
    (Sum.elim (fun _ => s) (fun _ => s') k * W.lossNumber (Sum.elim Fin.val Fin.val) degree
      (trajectories N N') (fun y => (P.problem C).number
        {z | z.2 ∈ withLimits W.toEnd y ∧ z.1 ∈ U} (o y).sgn) x k)

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] (hE : finrank ℝ E = 4)
  (hP : P.HasRegularEnds W C) (ho : ∀ x, (o x).IsInvariant) {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ)
  {c : ℝ} (hc : 0 < c) (hφc : IsCompact {l | φ l ≤ c})
  (h1 : ∀ x, (P.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ φ z.1 ≤ c} 1)
  (h : HasLosses o C {l | φ l < 0} s s')
include hE hP ho hφ hc hφc h1 h

/-- **The boundary formula on bordisms.** -/
theorem HasLosses.number_level_eq
    (hr : ∀ x, ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0) (x : ∀ i, (N i).CriticalClass)
    (y : ∀ i, (N' i).CriticalClass) :
    ((P.problem C).level (fun l _ => φ l) 0).number {z | z.2 ∈ withLimits W.toEnd (limits x y)}
      ((o (limits x y)).sgn (Ψ := Φ × ℝ)) =
        -(s • mapOfMatrix (entries o (P.problem C) {l | φ l < 0}) ∘ₗ boundary N +
          s' • boundary N' ∘ₗ mapOfMatrix (entries o (P.problem C) {l | φ l < 0}))
            (Finsupp.single x 1) y := by
  have h2 := (hP.number_level_add_sum_eq_zero hE hφ hc hφc h1 hr (limits x y)
    (ho (limits x y))).2 (h (limits x y))
  rw [Fintype.sum_sum_type] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum] at h2
  rw [sum_lossNumber_inl, sum_lossNumber_inr] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- **Maps which commute with the differentials**, up to a sign. -/
theorem HasLosses.boundary_comp
    (h0 : ∀ x, ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ withLimits W.toEnd x}, ∀ d ≤ 1,
      (P.problem C).HasDimension z d → φ z.1 ≠ 0) :
    s • mapOfMatrix (entries o (P.problem C) {l | φ l < 0}) ∘ₗ boundary N +
      s' • boundary N' ∘ₗ mapOfMatrix (entries o (P.problem C) {l | φ l < 0}) = 0 := by
  have h2 {x z d} (hz : z ∈ ((P.problem C).level (fun l _ => φ l) 0).solutions
      {z | z.2 ∈ withLimits W.toEnd x}) (hd : d ≤ 0) :
      ¬((P.problem C).level (fun l _ => φ l) 0).HasDimension z d := fun h =>
    have h2 := Problem.mem_solutions_level.1 hz
    h0 x z h2.1 (d + 1) (by linarith) h.of_level h2.2
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => neg_eq_zero.1 ?_)
  refine (h.number_level_eq hE hP ho hφ hc hφc h1 (fun x z hz L hL hF hi =>
    absurd ⟨L, hL, hF, rfl⟩ (h2 hz hi)) x y).symm.trans ?_
  exact finsum_eq_zero_of_forall_eq_zero fun c =>
    if_neg fun hr => h2 c.out.2 le_rfl hr.hasDimension

end FurtherProofs.MonopoleKnot.Bordism
