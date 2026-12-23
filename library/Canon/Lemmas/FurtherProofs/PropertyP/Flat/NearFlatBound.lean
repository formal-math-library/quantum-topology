/-
Lower bounds for the deformation operators of connections which are nearly flat.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.NearFlat
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.CovariantGarding
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive

/-!
# Lower bounds near flat connections

If the deformation operators of all connections which are flat near a compact set have one lower
bound on the forms with support in this set, then so have those of the connections with little
energy near the set.

## Main result

* `FurtherProofs.PropertyP.exists_forall_eLpNorm_le_of_flat`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Lower bounds near flat connections.**  A lower bound for the deformation operators of all
connections which are flat near a compact set, on forms with support in this set, holds up to a
factor for the connections with little energy near the set. -/
theorem exists_forall_eLpNorm_le_of_flat [Fintype G] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {N₀ : ℝ} (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (Λ : ℝ) {W : M → FormSpace →L[ℝ] FormSpace} (hW : Continuous W) {C : ℝ≥0}
    (h : ∀ B w, IsConnection I q B → (∀ᶠ x in 𝓝ˢ K, ∀ i j, curvature he B i j x = 0) →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → tsupport w ⊆ K →
      IsCarried (twistForm q) imaginaryForms w → eLpNorm w 2 (frameVolume e) ≤
        C * eLpNorm (fun x => deformationAt he B w x + W x (w x)) 2 (frameVolume e)) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ A w, IsConnection I q A →
      (∀ x ∈ O, ∀ i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      ∫⁻ x in O, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ η →
      ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → tsupport w ⊆ K →
      IsCarried (twistForm q) imaginaryForms w → eLpNorm w 2 (frameVolume e) ≤
        3 * C * eLpNorm (fun x => deformationAt he A w x + W x (w x)) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  obtain ⟨k, δ, hδ, h4⟩ := exists_eLpNorm_four_le he hN₀ hS
  obtain ⟨w₀, hw₀⟩ := hK.exists_bound_of_continuousOn (f := W) hW.continuousOn
  set η := (64 * (k + 1) * (C + 1) * (w₀.toNNReal + 1))⁻¹
  obtain ⟨δ', hδ', hnear⟩ := exists_flat_near (he := he) ht hK hO hKO Λ (η := (η : ℝ≥0∞))
    (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun A w hA hF hE hw hwK hwc => ?_⟩
  obtain ⟨B, hB, hB0, hAB⟩ := hnear A hA hF (hE.trans (by simp))
  have hwcs : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hB1 := h B w hB hB0 hw hwK hwc
  have h41 : eLpNorm w 4 μ ≤ k * (eLpNorm (deformationAt he A w) 2 μ + eLpNorm w 2 μ) :=
    h4 A w (fun i => (hA i).1) (fun i => (hA i).2.1) hw hwcs
      ((lintegral_mono_set (hwK.trans hKO)).trans (hE.trans (by simp)))
  have hz : ∀ x ∉ tsupport w, deformationAt he A w x = 0 ∧ w x = 0 := fun x hx => by
    simp [deformationAt, image_eq_zero_of_notMem_tsupport hx,
      frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
  -- the norms
  have hD : Continuous (deformationAt he A w) := (continuous_deformationAt (fun i =>
    (hA i).1.continuous) hw).1
  have hWw : Continuous fun x => W x (w x) := hW.clm_apply hw.continuous
  have hT : MemLp (fun x => deformationAt he A w x + W x (w x)) 2 μ :=
    (hD.add hWw).memLp_of_hasCompactSupport (hwcs.mono' fun x hx => by
      by_contra h
      exact hx (by simp [hz x h]))
  have hw2 : MemLp w 2 μ := hw.continuous.memLp_of_hasCompactSupport hwcs
  have hWn : eLpNorm (fun x => W x (w x)) 2 μ ≤ w₀.toNNReal * eLpNorm w 2 μ := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    by_cases hx : x ∈ tsupport w
    · refine ((W x).le_opNNNorm (w x)).trans (mul_le_mul_left ?_ _)
      rw [← NNReal.coe_le_coe]
      exact (hw₀ x (hwK hx)).trans (Real.le_coe_toNNReal w₀)
    · simp [hz x hx]
  have hDn : eLpNorm (deformationAt he A w) 2 μ ≤
      eLpNorm (fun x => deformationAt he A w x + W x (w x)) 2 μ + w₀.toNNReal * eLpNorm w 2 μ := by
    refine le_trans ?_ (add_le_add_right hWn _)
    refine le_trans (le_of_eq (congrArg (eLpNorm · 2 μ) (funext fun x => ?_)))
      (eLpNorm_sub_le hT.1 hWw.aestronglyMeasurable one_le_two)
    simp
  have hBn : eLpNorm (fun x => deformationAt he B w x + W x (w x)) 2 μ ≤
      eLpNorm (fun x => deformationAt he A w x + W x (w x)) 2 μ + 32 * (η * eLpNorm w 4 μ) := by
    have h1 : (fun x => deformationAt he B w x + W x (w x)) =
        (fun x => deformationAt he A w x + W x (w x)) -
          fun x => formBracket (toForm (A - B) x) (w x) := funext fun x => by
      have h2 : toForm (A - B) x = toForm A x - toForm B x := rfl
      rw [Pi.sub_apply, h2, map_sub, _root_.sub_apply, deformationAt, deformationAt,
        deformationPotential_eq he A, deformationPotential_eq he B, _root_.add_apply,
        _root_.add_apply]
      simp only [toForm]
      abel
    have h2 : Continuous (toForm (A - B)) := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (hA i).1.continuous.sub (hB i).1.continuous)
    have h3 : Continuous fun x => formBracket (toForm (A - B) x) (w x) :=
      (formBracket.continuous.comp h2).clm_apply hw.continuous
    rw [h1]
    refine (eLpNorm_sub_le hT.1 h3.aestronglyMeasurable one_le_two).trans (add_le_add_right ?_ _)
    rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => by
      by_contra h
      exact hx (by simp [hz x fun h' => h (hwK h')])]
    refine (eLpNorm_formBracket_le h2.aestronglyMeasurable hw.continuous.aestronglyMeasurable).trans
      (mul_le_mul_right (mul_le_mul' (hAB 4 (by simp)) ?_) _)
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h5 := hB1.trans (mul_le_mul_right (hBn.trans (add_le_add_right (mul_le_mul_right
    (mul_le_mul_right (h41.trans (mul_le_mul_right (add_le_add_left hDn _) _)) _) _) _)) _)
  lift eLpNorm w 2 μ to ℝ≥0 using hw2.2.ne with a
  lift eLpNorm (fun x => deformationAt he A w x + W x (w x)) 2 μ to ℝ≥0 using hT.2.ne with d
  norm_cast at h5 ⊢
  have h6 : 64 * (η * k) * ((C + 1) * (w₀.toNNReal + 1)) ≤ 1 := by
    calc _ ≤ 64 * (η * (k + 1)) * ((C + 1) * (w₀.toNNReal + 1)) := by gcongr; simp
      _ = (64 * (k + 1) * (C + 1) * (w₀.toNNReal + 1)) * η := by ring
      _ = 1 := mul_inv_cancel₀ (by positivity)
  generalize w₀.toNNReal = b at h5 h6
  have h7 : 64 * (η * k) ≤ 1 := (le_mul_of_one_le_right' (by
    rw [← one_mul (1 : ℝ≥0)]
    exact mul_le_mul' (by simp) (by simp))).trans h6
  have h8 : 64 * (η * k) * (C * (b + 1)) ≤ 1 :=
    (mul_le_mul_right (mul_le_mul_left (by simp) _) _).trans h6
  have h9 := mul_le_mul_left h7 (C * d)
  have h10 := mul_le_mul_left h8 a
  rw [← NNReal.coe_le_coe] at h5 h9 h10 ⊢
  push_cast at h5 h9 h10 ⊢
  linarith

end FurtherProofs.PropertyP
