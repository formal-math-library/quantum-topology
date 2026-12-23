/-
Cut-offs of the torus that vanish near marked points.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedStructure

/-!
# Cut-offs near marked points

The cut-offs of the torus of a long neck vanish at the puncture.  Multiplied by a function that
vanishes near the marked points and is one off larger discs they give those of a long neck with
marked points.

## Main results

* `FurtherProofs.NeckTriangles.exists_markedTorusCutoff`: the cut-off that scales the structures.
* `FurtherProofs.NeckTriangles.exists_markedPunctureCutoff`: the cut-off of the sum.
-/

open Set Metric Topology Filter HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The projection of the plane to the torus is open. -/
theorem isOpenMap_proj : IsOpenMap AngleTorus.proj :=
  (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- The discs about the marked points are compact. -/
theorem isCompact_markDiscs {k : ℕ} (q : Fin k → ℂ) (ρ : ℝ) : IsCompact (markDiscs q ρ) :=
  (isCompact_iUnion fun i => isCompact_closedBall (q i) ρ).image AngleTorus.continuous_proj

/-- Larger discs hold the smaller ones. -/
theorem markDiscs_mono {k : ℕ} (q : Fin k → ℂ) {a b : ℝ} (hab : a ≤ b) :
    markDiscs q a ⊆ markDiscs q b :=
  image_mono (iUnion_mono fun _ => closedBall_subset_closedBall hab)

/-- A smooth function that vanishes on discs about the marked points and is one off larger ones. -/
theorem exists_markCutoff {k : ℕ} (q : Fin k → ℂ) {a b : ℝ} (hab : a < b) :
    ∃ ψ : AngleTorus → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ e, ψ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∈ markDiscs q a, ψ e = 0) ∧ ∀ e ∉ markDiscs q b, ψ e = 1 := by
  have ho : IsOpen (AngleTorus.proj '' ⋃ i, ball (q i) b) :=
    isOpenMap_proj _ (isOpen_iUnion fun _ => isOpen_ball)
  have hA : (AngleTorus.proj '' ⋃ i, ball (q i) b)ᶜ ⊆ interior (markDiscs q a)ᶜ := by
    rw [(isCompact_markDiscs q a).isClosed.isOpen_compl.interior_eq]
    exact compl_subset_compl.2 (image_mono (iUnion_mono fun _ => closedBall_subset_ball hab))
  obtain ⟨ψ, hψ, hψI, hψ0, hψ1⟩ := exists_cutoff ho.isClosed_compl hA
  exact ⟨ψ, hψ, hψI, fun e he => hψ0 e (not_not.2 he), fun e he => hψ1.self_of_nhdsSet e fun h =>
    he (image_mono (iUnion_mono fun _ => ball_subset_closedBall) h)⟩

/-- A cut-off that vanishes at the puncture and on small discs about the marked points and is one
near the cross off larger ones. -/
theorem exists_markedTorusCutoff {k : ℕ} (q : Fin k → ℂ) {a b : ℝ} (hab : a < b) :
    ∃ χ : AngleTorus → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) ∧
      (∀ e ∈ markDiscs q a, χ e = 0) ∧ ∀ e ∈ crossNbhd (3 / 2), e ∉ markDiscs q b → χ e = 1 := by
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_torusCutoff
  obtain ⟨ψ, hψ, hψI, hψ0, hψ1⟩ := exists_markCutoff q hab
  refine ⟨fun e => χ e * ψ e, hχ.mul hψ, fun e => ⟨mul_nonneg (hχI e).1 (hψI e).1,
    mul_le_one₀ (hχI e).2 (hψI e).1 (hψI e).2⟩, fun e he => ?_, fun e he => ?_, fun e he he' => ?_⟩
  · exact mul_eq_zero_of_left (hχ0 e he) _
  · exact mul_eq_zero_of_right _ (hψ0 e he)
  · show χ e * ψ e = 1
    rw [hχ1 e he, hψ1 e he', mul_one]

/-- A cut-off that vanishes at the puncture and is one off a larger disc, and one that vanishes also
near the marked points and is the same off larger discs about them. -/
theorem exists_markedPunctureCutoff {k : ℕ} (q : Fin k → ℂ) {a b : ℝ} (hab : a < b) :
    ∃ κ κ₀ : AngleTorus → ℝ, (ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ κ ∧ (∀ e, κ e ∈ Icc (0 : ℝ) 1) ∧
        ∀ e ∈ (torusCoordinates.coord 0).symm '' closedBall 0 (5 / 2), κ e = 0) ∧
      (ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ κ₀ ∧ (∀ e, κ₀ e ∈ Icc (0 : ℝ) 1) ∧
        ∀ e ∈ (torusCoordinates.coord 0).symm '' closedBall 0 (5 / 2), κ₀ e = 0) ∧
      (∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ₀ e = 1) ∧
      (∀ e ∈ markDiscs q a, κ e = 0) ∧ ∀ e ∉ markDiscs q b, κ e = κ₀ e := by
  obtain ⟨κ₀, hκ, hκI, hκ0, hκ1⟩ := exists_punctureCutoff
  obtain ⟨ψ, hψ, hψI, hψ0, hψ1⟩ := exists_markCutoff q hab
  refine ⟨fun e => κ₀ e * ψ e, κ₀, ⟨hκ.mul hψ, fun e => ⟨mul_nonneg (hκI e).1 (hψI e).1,
    mul_le_one₀ (hκI e).2 (hψI e).1 (hψI e).2⟩, fun e he => ?_⟩, ⟨hκ, hκI, hκ0⟩, hκ1,
    fun e he => ?_, fun e he => ?_⟩
  · exact mul_eq_zero_of_left (hκ0 e he) _
  · exact mul_eq_zero_of_right _ (hψ0 e he)
  · show κ₀ e * ψ e = κ₀ e
    rw [hψ1 e he, mul_one]

end FurtherProofs.NeckTriangles

end
