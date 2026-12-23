/-
The peaks among the flat connections on a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TrivialCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckPeak
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Variation

/-!
# The signs of a peak

## Main results

* `FurtherProofs.PropertyP.IsNeckFrame.isNeckPeak`: flat connections with the signs `-σ`.
* `FurtherProofs.PropertyP.IsFramedNeck.transportSum_ne_zero`: the others.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {B : Fin 3 → N → ℍ[ℝ]} {s : Fin 3 → ℤˣ} {σ : ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- **Flat connections with the signs `-σ` on the upper sheet** are peaks. -/
theorem IsNeckFrame.isNeckPeak (h : IsNeckFrame he pairTwist d d' up low B s g g')
    (hN : IsFramedNeck I e pairTwist d d' up low) (hB : IsConnection I pairTwist B) (h0 : s 0 = -σ)
    (h1 : s 1 = -σ) : IsNeckPeak he σ up B where
  isConnection := hB
  curvature_eq_zero i j y := by
    obtain ⟨T, hT, -⟩ := h.exists_isTrivialisation hN.toIsGenusTwoNeck hN.isTwist hB
    exact hT.curvature_eq_zero he (fun i => (hB i).1) (fun i => (hB i).2.1) i j y
  neckHolonomy_eq k := by
    have hα := hN.isSheet_up.isSheetConnection (he := he) hN.isTwist hB
    have hs : ∀ r : ℝ, (0, ringPoint) + r • -sheetBasis (loopDirection k) ∈ sheet := fun r => by
      fin_cases k
      · exact coreSheet_subset (coreVertical_subset
          (by simpa [coreVertical, loopDirection, sheetBasis] using ringPoint_mem_coreVertical 0))
      · exact coreSheet_subset (coreHorizontal_subset (by
          simpa [coreHorizontal, loopDirection, sheetBasis] using ringPoint_mem_coreHorizontal 0))
    have h2 : g ((0, ringPoint) + -sheetBasis (loopDirection k)) =
        1 * g (0, ringPoint) * (((-σ : ℤˣ) : ℤ) • (1 : ℍ[ℝ])⁻¹) := by
      obtain ⟨hd1, hd2, -⟩ := hN.toIsNeckTwist.eq_one
      have hq : pairTwist 1 = 1 := by simp [pairTwist]
      have h4 := hs 1
      rw [one_smul] at h4
      have key : ∀ {X Y : ℍ[ℝ]}, X = Y * (((-σ : ℤˣ) : ℤ) • (1 : ℍ[ℝ])) →
          Y = 1 * X * (((-σ : ℤˣ) : ℤ) • (1 : ℍ[ℝ])⁻¹) := fun {X Y} h => by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [h]
      fin_cases k
      · have h3 := h.up.add_I _ h4
        refine key ?_
        simpa [loopDirection, sheetBasis, hd2, hq, h1] using h3
      · have h3 := h.up.add_one _ h4
        refine key ?_
        simpa [loopDirection, sheetBasis, h0, hd1, hq] using h3
    have h3 := h.up.loopTransport_eq hα hs (Or.inl rfl) h2
    rw [loopTransport_eq_segmentTransport hα.isConnectionOn hs, ← sub_eq_add_neg] at h3
    refine (congrArg (σ • ·) h3).trans ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

variable [T2Space N] {ν : Type*} [Fintype ν] {w : ν → N → ℝ}
  {γ : ν → PathSystem e (Fin 2 → ℤˣ) (up (0, ringPoint))}

/-- **The section of a neck has no zeros at other flat connections** than those whose holonomies on
the upper sheet are `-σ`. -/
theorem IsFramedNeck.transportSum_ne_zero (hN : IsFramedNeck I e pairTwist d d' up low)
    (hs : IsNeckSection he σ up low d d' γ w) (hB : IsConnection I pairTwist B)
    (h : IsNeckFrame he pairTwist d d' up low B s g g') (hσ : s 0 ≠ -σ ∨ s 1 ≠ -σ) {y : N}
    (hy : y ∈ neckSlice (Fin 2 → ℤˣ) up low) : transportSum pairTwist γ w B y ≠ 0 := by
  intro h0
  obtain ⟨C, -, h1⟩ := hN.exists_norm_holonomy_add_one_le_section he hs
  have hκ : IsLoopProfile 0 := ⟨fun _ => contDiff_const, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨T, hT, -⟩ := h.exists_isTrivialisation hN.toIsGenusTwoNeck hN.isTwist hB
  have key (k : Fin 2) : s (![1, 0] k) = -σ := by
    have hz : ((0, ⟨1 / 2, 1 / 2⟩) : ℝ × ℂ) ∈ loopPart k := fun m => by
      have h2 : loopPosition k ⟨1 / 2, 1 / 2⟩ = 1 / 2 := by fin_cases k <;> rfl
      rw [h2, lt_abs]
      rcases le_or_gt m 0 with hm | hm
      · have h3 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
        exact .inl (by linarith)
      · have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact .inr (by linarith)
    have h2 := h1 0 hκ B 0 hB le_rfl (fun i j y => by
      rw [hT.curvature_eq_zero he (fun i => (hB i).1) (fun i => (hB i).2.1) i j y, norm_zero])
        y hy k _ ⟨1, _, hz, one_smul _ _⟩
    rw [hN.holonomy_eq_loopSign hB h hz, h0, norm_zero, add_zero, mul_zero, norm_le_zero_iff] at h2
    have h3 : ((σ : ℤ) : ℝ) * loopSign s k = -1 := by
      simpa [Units.smul_def] using congrArg (fun v : ℍ[ℝ] => v.re) (eq_neg_of_add_eq_zero_left h2)
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or (s (![1, 0] k)) with h4 | h4 <;>
        first | exact h4 | norm_num [loopSign, h4] at h3
  exact hσ.elim (fun h => h (key 1)) fun h => h (key 0)

end FurtherProofs.PropertyP
