/-
The energy of a connection changed by a form of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Finite energy

A bounded connection of finite energy plus a smooth form of class `L²_1` has finite energy, if the
structure functions are bounded and the values of forms of class `L²_1` lie in `L⁴`.

## Main results

* `FurtherProofs.PropertyP.integrable_energyDensity_of_memLp_sub`
* `FurtherProofs.PropertyP.IsSmoothJet.integrable_energyDensity_add`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]} {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}

/-- The variation of the curvature is square integrable. -/
theorem IsSmoothJet.memLp_curvature_add_sub (h : IsSmoothJet J w) (hA : IsConnection I q A)
    {N K : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hK : ∀ i x, ‖A i x‖ ≤ K)
    {C : ℝ≥0} (hC : IsEmbedded he q C) (i j : Fin 4) :
    MemLp (fun x => curvature he (A + components w) i j x - curvature he A i j x) 2
      (frameVolume e) := by
  have hw := h.isConnection
  have h4 : MemLp w 4 (frameVolume e) := ⟨h.contMDiff.continuous.aestronglyMeasurable,
    (h.eLpNorm_le hC).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
  have h2 : MemLp (fun x => ‖w x‖ ^ 2) 2 (frameVolume e) := by
    have h5 := (memLp_norm_rpow_iff (q := 2) h4.1 two_ne_zero ENNReal.ofNat_ne_top).2 h4
    have h6 : (4 / 2 : ℝ≥0∞) = 2 := by
      rw [eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
      norm_num
    simpa [h6] using h5
  have hg := ((Lp.memLp J.1.1).norm.const_mul (2 + 4 * N + 4 * K)).add (h2.const_mul 2)
  refine hg.of_le ?_ ?_
  · exact ((contMDiff_curvature he (fun i => ((hA.add hw) i).1) i j).continuous.sub
      (contMDiff_curvature he (fun i => (hA i).1) i j).continuous).aestronglyMeasurable
  · filter_upwards [h.ae_eq] with x hx
    have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN x 0 0 0)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 x)
    set n := ‖J.1.1 x‖
    have h5 : ∀ k, ‖w x k‖ ≤ ‖w x‖ := PiLp.norm_apply_le (w x)
    have h6 : ‖w x‖ ≤ n := by
      rw [← show (J.1.1 x).1 = w x by rw [hx]]
      exact norm_fst_le _
    have h7 : ∀ k l, ‖frameDeriv e k (components w l) x‖ ≤ n := fun k l => by
      have h8 : frameDeriv e k (components w l) x = (J.1.1 x).2 k l := by
        rw [hx]
        exact frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) l)
          (h.contMDiff.mdifferentiableAt (by simp))
      rw [h8]
      exact (PiLp.norm_apply_le _ l).trans ((norm_le_pi_norm _ k).trans (norm_snd_le _))
    have hl : ∀ v u : ℍ[ℝ], ‖⁅v, u⁆‖ ≤ 2 * (‖v‖ * ‖u‖) := fun v u => by
      rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul]
      ring
    have h8 : ∀ k l, ‖⁅A k x, components w l x⁆‖ ≤ 2 * (K * n) := fun k l =>
      (hl _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hK k x) ((h5 l).trans h6)
        (norm_nonneg _) hK0) zero_le_two)
    have h9 : ‖∑ k, structureFunction he i j k x • components w k x‖ ≤ 4 * (N * n) := by
      refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, N * n = _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hN x i j k) ((h5 k).trans h6) (norm_nonneg _) hN0
    have h10 : ‖⁅components w i x, components w j x⁆‖ ≤ 2 * ‖w x‖ ^ 2 := by
      refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [sq]
      exact mul_le_mul (h5 i) (h5 j) (norm_nonneg _) (norm_nonneg _)
    rw [curvature_add he (fun k => (hA k).1.mdifferentiableAt (by simp))
      (fun k => (hw k).1.mdifferentiableAt (by simp)), add_assoc, add_sub_cancel_left, covExtDeriv,
      extDeriv, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    have h11 := norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le
      (norm_sub_le_of_le (h7 i j) (h7 j i)) h9) (h8 i j)) (h8 j i)) h10
    linarith

omit [BoundarylessManifold I M] in
/-- **Finite energy** of a connection whose curvature changes by a square integrable form. -/
theorem integrable_energyDensity_of_memLp_sub {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (hE : Integrable (energyDensity he A) (frameVolume e))
    (h : ∀ i j, MemLp (fun x => curvature he B i j x - curvature he A i j x) 2 (frameVolume e)) :
    Integrable (energyDensity he B) (frameVolume e) := by
  set D := fun i j x => curvature he B i j x - curvature he A i j x
  have h1 : ∀ i j, Integrable (fun x => ‖D i j x‖ ^ 2) (frameVolume e) := fun i j =>
    (h i j).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun x => 2 * energyDensity he A x + 2 * ∑ i : Fin 3,
      (‖D 0 i.succ x‖ ^ 2 + ‖D (i + 1).succ (i + 2).succ x‖ ^ 2)) (frameVolume e) :=
    (hE.const_mul 2).add ((integrable_finsetSum _ fun i _ => (h1 _ _).add (h1 _ _)).const_mul 2)
  refine h2.mono' hB.continuous_energyDensity.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h3 : ∀ i j, ‖curvature he B i j x‖ ^ 2 ≤
      2 * ‖curvature he A i j x‖ ^ 2 + 2 * ‖D i j x‖ ^ 2 := fun i j => by
    have h4 := norm_add_le (curvature he A i j x) (D i j x)
    rw [add_sub_cancel] at h4
    nlinarith [sq_nonneg (‖curvature he A i j x‖ - ‖D i j x‖),
      norm_nonneg (curvature he B i j x)]
  rw [Real.norm_of_nonneg (energyDensity_nonneg he _ x), energyDensity, energyDensity, ← mul_add,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by linarith [h3 0 i.succ, h3 (i + 1).succ (i + 2).succ]

/-- **Finite energy** of a connection changed by a form of class `L²_1`. -/
theorem IsSmoothJet.integrable_energyDensity_add (h : IsSmoothJet J w) (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {N K : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hK : ∀ i x, ‖A i x‖ ≤ K) {C : ℝ≥0}
    (hC : IsEmbedded he q C) :
    Integrable (energyDensity he (A + components w)) (frameVolume e) :=
  integrable_energyDensity_of_memLp_sub (hA.add h.isConnection) hE
    (h.memLp_curvature_add_sub hA hN hK hC)

end FurtherProofs.PropertyP
