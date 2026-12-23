/-
The index of the connection zero in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.CountData
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Parts

/-!
# The index of the connection zero

A surjective part of a twisted space is a diffeomorphism.  If it preserves the frame off a compact
set, then the deformation operators of the connection zero have the same index.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.index_zero_eq`
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The potential in the linearised equation at the zero connection is bounded. -/
theorem memLp_deformationPotential_zero (X : TwistedSpace) :
    MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame) := by
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  exact memLp_top_deformationPotential (fun i => continuous_const) hN (K := 0) (by simp)

theorem isTrivialFarOut_zero (X : TwistedSpace) : IsTrivialFarOut X 0 where
  isConnection := isConnection_zero _
  exists_norm_le := ⟨0, fun i x => by simp⟩
  exists_gaugeTransform := ⟨1, 0, fun x _ => ⟨contMDiff_const.contMDiffAt, norm_one,
    fun g => by simp, fun i => by simp [gaugeTransform_one]⟩⟩

/-- **The index of the connection zero** does not change with the frame on a compact set. -/
theorem Piece.IsPart.index_zero_eq {X Y : TwistedSpace} {F : X.toPiece → Y.toPiece}
    (hF : Piece.IsPart F) (hFs : Function.Surjective F) {K : Set X} (hK : IsCompact K)
    (hFK : ∀ x ∉ K, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) F x (X.toPiece.frame i x) = Y.toPiece.frame i (F x))
    {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}
    {h0' : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → Y → ℍ[ℝ])}
    {hm0' : MemLp (deformationPotential Y.isLocalFrameOn 0) ∞ (frameVolume Y.frame)} :
    (deformationOperator Y.isTwist h0' hm0').toLinearMap.index =
      (deformationOperator X.isTwist h0 hm0).toLinearMap.index := by
  obtain ⟨φ, e', -, h, he', ht', hA⟩ := hF.exists_isFrameDiffeo hFs
  have hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn e' x).det := fun x => by
    obtain ⟨A, hA0, hA'⟩ := hF.exists_matrix x
    have h1 := congrArg Matrix.det (hA x A hA')
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).1 hA0
  have hO : ∀ x ∉ K, frameMatrix X.isLocalFrameOn e' x ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => by
    have h1 := hA x 1 fun i => by
      rw [hFK x hx i]
      simp [Matrix.one_apply]
    rw [one_mul] at h1
    exact h1 ▸ one_mem _
  obtain ⟨D', hD', hi⟩ := h.exists_index_pushForm_eq he' ht' hK hO (isTrivialFarOut_zero X) hdet
    (isLinearization_deformationOperator X.isTwist h0 hm0)
  have h2 : pushForm X.isLocalFrameOn e' φ (0 : Fin 4 → X → ℍ[ℝ]) = 0 :=
    funext fun i => funext fun y => by simp [pushForm, formIn]
  rw [h2] at hD'
  rw [← hi, hD'.eq Y.denseRange_smoothJet (isLinearization_deformationOperator Y.isTwist h0' hm0')]

end FurtherProofs.PropertyP
