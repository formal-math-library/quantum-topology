/-
Trajectories are near the connections with the same ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Near
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Trajectories near their ends

A trajectory of the perturbed Chern-Simons function differs from each connection over the cylinder
which is equal to its limits at both ends by a bounded and square-integrable form.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.isNear`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (norm_pathForm pathForm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **A trajectory is near each connection** over the cylinder with the same constant ends. -/
theorem SliceTerm.IsTrajectory.isNear (h : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3)
    {B : ℝ × N → FormSpace} (hB : F.cylinder.IsConnection B) {R : ℝ}
    (hX : ∀ t ≤ -R, ∀ x, B (t, x) = liftForm (X x))
    (hY : ∀ t ≥ R, ∀ x, B (t, x) = liftForm (Y x)) : T.cylinder.IsNear (pathForm A) B := by
  by_contra hG
  obtain ⟨-, δ, hδ, h1⟩ := h.exists_orderSize_left_le hE
  obtain ⟨-, δ', hδ', h2⟩ := h.exists_orderSize_right_le hE
  obtain ⟨C, hC⟩ := h1 0
  obtain ⟨C', hC'⟩ := h2 0
  have key {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {D : ℝ≥0} {δ₀ t : ℝ} {y : N}
      (hδ₀ : min δ δ' ≤ δ₀) (hD : D ≤ max C C') (hZ : F.forms.cylinder.orderSize 0
        (fun p => A p.1 p.2 - Z p.2) (t, y) ≤ D * ENNReal.ofReal (Real.exp (-δ₀ * |t|))) :
      ‖pathForm A (t, y) - liftForm (Z y)‖ ≤ (max C C' : ℝ≥0) * Real.exp (-min δ δ' * |t|) := by
    rw [MetricBundle.orderSize_zero, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg,
      ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hZ
    have h3 : pathForm A (t, y) - liftForm (Z y) = pathForm (fun s => A s - Z) (t, y) :=
      PiLp.ext (Fin.cases (sub_self _) fun i => rfl)
    rw [h3, norm_pathForm]
    refine hZ.trans (mul_le_mul (NNReal.coe_le_coe.2 hD) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (NNReal.coe_nonneg _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hδ₀) (abs_nonneg t)
  refine hG ?_
  refine QuaternionBundle.isNear_of_exp (K := (max C C' : ℝ≥0)) (R := max R 0)
    h.isFlowLine.isConnectionPath.isConnection_pathForm hB (lt_min hδ hδ') fun t y ht => ?_
  rcases le_total t 0 with h3 | h3
  · rw [hX t (by rw [abs_of_nonpos h3] at ht; linarith [le_max_left R 0])]
    exact key (min_le_left _ _) (le_max_left _ _) (hC (t, y) h3)
  · rw [hY t ((le_max_left _ _).trans (ht.trans_eq (abs_of_nonneg h3)))]
    exact key (min_le_right _ _) (le_max_right _ _) (hC' (t, y) h3)

end FurtherProofs.Orbifold
