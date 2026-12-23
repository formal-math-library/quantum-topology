/-
Coverings of one set by different square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Relabel
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover

/-!
# Coverings by other square roots

The square roots of two functions and those of two other functions may give the same covering, where
the group acts through an automorphism.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_relabel`: the map of the pieces.
-/

open scoped Manifold ContDiff
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.IsLabelling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A B : Fin 2 → W → ℂ} {U : Opens W} (hA : IsLabelling I A U) (hB : IsLabelling I B U)
  (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)

/-- **The same covering with other labels**: a map of the square roots which commutes with the group
up to an automorphism. -/
theorem exists_relabel (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ))
    {s : hA.rootData.Cover → hB.rootData.Cover} (hs : Continuous s)
    (hsp : ∀ p, hB.rootData.proj (s p) = hA.rootData.proj p)
    (hsσ : ∀ (g : Fin 2 → ℤˣ) p, s (g • p) = σ g • s p) :
    ∃ m : hA.piece hE he → (hB.piece hE he).relabel σ, Piece.IsEmbedding m ∧
      Surjective m ∧ ∀ x, hB.base hE he (m x) = hA.base hE he x := by
  have := sigmaCompactSpace_opens I U
  have := isLocalFrameOn_restrict he U
  let a := hA.rootData
  let b := hB.rootData
  let da := a.toPiece hE (isLocalFrameOn_restrict he U)
  let db := b.toPiece hE (isLocalFrameOn_restrict he U)
  let m (x : hA.piece hE he) : hB.piece hE he := db (s (da.symm x))
  have hm : Continuous m := db.contMDiff.continuous.comp (hs.comp da.symm.contMDiff.continuous)
  have hmb : ∀ x, hB.base hE he (m x) = hA.base hE he x := fun x =>
    congrArg Subtype.val ((RootData.base_toPiece (a := b) (s (da.symm x))).trans
      (hsp (da.symm x)))
  have hl : IsLocalDiffeomorph (𝓡 4) I ∞ (hB.base hE he) := isLocalDiffeomorph_base
  have hms : ContMDiff (𝓡 4) (𝓡 4) ∞ m := fun x =>
    ((hl (m x)).contMDiffAt_comp_iff_left hm.continuousAt).1
      ((contMDiff_base x).congr_of_eventuallyEq (.of_forall hmb))
  have hsi : Injective s := fun p p' hp => by
    obtain ⟨g, rfl⟩ := RootData.proj_eq_iff.1 ((hsp p).symm.trans ((congrArg b.proj hp).trans
      (hsp p')))
    rw [hsσ] at hp
    rw [(map_eq_one_iff σ σ.injective).1 (RootData.eq_one_of_smul_eq hp.symm), one_smul]
  have hmi : Injective m := db.injective.comp (hsi.comp da.symm.injective)
  have hmG : ∀ (g : Fin 2 → ℤˣ) x, m (g • x) = σ g • m x := fun g x =>
    (congrArg (fun p => db (s p)) (RootData.toPiece_symm_smul g x)).trans
      ((congrArg db (hsσ g _)).trans (RootData.toPiece_smul b hE _ (σ g) (s (da.symm x))))
  have hme : ∀ i x, mfderiv (𝓡 4) (𝓡 4) m x ((hA.piece hE he).frame i x) =
      (hB.piece hE he).frame i (m x) := fun i x => by
    refine ((hl (m x)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv (𝓡 4) I (hB.base hE he) (m x) _ = mfderiv (𝓡 4) I (hB.base hE he) (m x) _
    rw [mfderiv_base_frame, ← mfderiv_comp_apply x ((hl (m x)).contMDiffAt.mdifferentiableAt
      (by simp)) ((hms x).mdifferentiableAt (by simp))]
    have h1 : ∀ F F' : hA.piece hE he → W, F = F' → ∀ v,
        (mfderiv (𝓡 4) I F x v : E) = mfderiv (𝓡 4) I F' x v := by
      rintro F _ rfl v
      rfl
    exact (h1 _ _ (funext hmb) _).trans ((mfderiv_base_frame i x).trans
      (congrArg (fun w => (e i w : E)) (hmb x).symm))
  refine ⟨m, ⟨hmi, hms, hmG, hme⟩, fun y => ?_, hmb⟩
  obtain ⟨x, hx⟩ : hB.base hE he y ∈ range (hA.base hE he) := by
    rw [range_base]
    exact base_mem y
  obtain ⟨g, hg⟩ := base_eq_iff.1 ((hmb x).trans hx)
  exact ⟨σ.symm g • x, (hmG _ x).trans (by rwa [MulEquiv.apply_symm_apply])⟩

end FurtherProofs.PropertyP.IsLabelling
