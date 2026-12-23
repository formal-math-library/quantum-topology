/-
A bundle of the group SU(2) is trivial over a ball in a chart.
-/
import Canon.Lemmas.Gauge.ChartBridge.Chart
import Canon.Lemmas.Gauge.MatrixBundle.QuaternionSections
import Canon.Lemmas.Gauge.Patching.LocalGauges
import Canon.Lemmas.Gauge.QuaternionMatrixInverse

/-!
# Trivialisation over a ball

Read in the coordinates of a chart, the transition functions of an `SU(2)`-bundle are a cocycle
of unit quaternions, which has sections over a ball whose closure lies in the coordinates.
Their adjoints are a local gauge of the bundle.

## Main results

* `Gauge.MatrixBundle.exists_isLocalGauge_ball`: a local gauge over a ball in a chart.
-/

open Set Metric
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space)

noncomputable section

universe w

namespace Gauge.MatrixBundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **An `SU(2)`-bundle has a local gauge over every open ball of a chart whose closed ball lies
in the coordinates.** -/
theorem exists_isLocalGauge_ball
    (P : MatrixBundle.{w} (𝓡 n) M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    {e : OpenPartialHomeomorph M (Space n)} (he : ChartBridge.IsSmoothChart e) {c : Space n}
    {R : ℝ} (hR : 0 < R) (hsub : closedBall c R ⊆ e.target) :
    ∃ σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ, P.IsLocalGauge (e.source ∩ e ⁻¹' ball c R) σ := by
  set V : P.ι → Set (Space n) := fun i => e.target ∩ e.symm ⁻¹' P.baseSet i
  set g : P.ι → P.ι → Space n → ℍ[ℝ] := fun i j z =>
    Quaternion.ofMatrixCLM (P.transition i j (e.symm z))
  have hsu : ∀ i j, ∀ z ∈ V i ∩ V j, P.transition i j (e.symm z) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun i j z hz => P.transition_mem i j _ ⟨hz.1.2, hz.2.2⟩
  have hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (V i ∩ V j) := fun i j =>
    Quaternion.ofMatrixCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((P.contMDiffOn_transition i j).comp (he.contMDiffOn_symm.mono fun z hz => hz.1.1)
        fun z hz => ⟨hz.1.2, hz.2.2⟩))
  obtain ⟨s, hs, hsn, hrel⟩ := exists_quaternion_sections (U := V) (g := g)
    (fun i => e.symm.isOpen_inter_preimage (P.isOpen_baseSet i)) hg
    (fun i j z hz => Quaternion.norm_ofMatrixCLM (hsu i j z hz))
    (fun i z hz => by
      show Quaternion.ofMatrixCLM (P.transition i i (e.symm z)) = 1
      rw [P.transition_self i _ hz.2, ← map_one Quaternion.toMatrix,
        Quaternion.ofMatrixCLM_toMatrix])
    (fun i j k z hz => by
      apply Quaternion.toMatrix_injective
      rw [map_mul, Quaternion.toMatrix_ofMatrixCLM (hsu i j z hz.1),
        Quaternion.toMatrix_ofMatrixCLM (hsu j k z ⟨hz.1.2, hz.2⟩),
        Quaternion.toMatrix_ofMatrixCLM (hsu i k z ⟨hz.1.1, hz.2⟩)]
      exact P.transition_mul i j k _ ⟨⟨hz.1.1.2, hz.1.2.2⟩, hz.2.2⟩)
    hR fun z hz => by
      obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
      exact mem_iUnion.2 ⟨i, hsub hz, hi⟩
  have hmem : ∀ i, ∀ y ∈ (e.source ∩ e ⁻¹' ball c R) ∩ P.baseSet i,
      e y ∈ V i ∩ ball c R := fun i y hy =>
    ⟨⟨e.map_source hy.1.1, by simpa [e.left_inv hy.1.1] using hy.2⟩, hy.1.2⟩
  refine ⟨fun i y => Quaternion.toMatrixStarCLM (s i (e y)), ⟨fun i => ?_, fun i y hy => ?_,
    fun i j y hy => ?_⟩⟩
  · exact ((Quaternion.toMatrixStarCLM.contDiff.comp_contDiffOn (hs i)).contMDiffOn).comp
      (he.contMDiffOn.mono fun y hy => hy.1.1) fun y hy => hmem i y hy
  · exact Quaternion.toMatrix_mem_specialUnitaryGroup (by rw [norm_star, hsn i _ (hmem i y hy)])
  · have hi := hmem i y ⟨hy.1, hy.2.1⟩
    have hj := hmem j y ⟨hy.1, hy.2.2⟩
    have hgU := hsu i j (e y) ⟨hi.1, hj.1⟩
    have hT : P.transition i j y = Quaternion.toMatrix (g i j (e y)) := by
      show _ = Quaternion.toMatrix (Quaternion.ofMatrixCLM _)
      rw [Quaternion.toMatrix_ofMatrixCLM hgU, e.left_inv hy.1.1]
    show Quaternion.toMatrix (star (s i (e y))) * P.transition i j y =
      Quaternion.toMatrix (star (s j (e y)))
    have hn : ‖g i j (e y)‖ = 1 := Quaternion.norm_ofMatrixCLM hgU
    rw [hT, ← map_mul, hrel i j (e y) ⟨⟨hi.1, hj.1⟩, hi.2⟩, star_mul, mul_assoc,
      Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]
    simp

end Gauge.MatrixBundle

end
