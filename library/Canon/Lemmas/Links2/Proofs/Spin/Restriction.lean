/-
Spin structures of open subsets: the versions of the proofs are the official ones.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Lemmas.Links2.Proofs.Spin.ManifoldSpinStructure
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FillingComponents
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinGluing

/-!
# Spin structures of open subsets

The restriction of a spin structure to a connected open subset is the same in the proofs and in the
official definitions.  In dimension three the proofs also take the spin structures of an open subset
as homomorphisms on the first homology of the frames of the manifold over the subset, those that are
odd on turns.  On a connected open subset these are the official spin structures.

## Main results

* `Published2.Links.ManifoldSpin.spinEquiv_restrict`: the restrictions agree.
* `Published2.Links.ManifoldSpin.isTurnOdd_iff`: the homomorphisms that are odd on turns.
-/

open scoped Manifold ContDiff
open Manifold Module OrientedFrameBundle Published2.OrientedFrames TopologicalSpace

noncomputable section

namespace Published2.Links.ManifoldSpin

section Restrict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ} [NeZero n]

/-- A spin structure pulled back along the inclusion of an open subset is its restriction. -/
theorem pullback_subtype_val {o : Canon.ManifoldOrientation I M} {U : Opens M}
    {o' : Canon.ManifoldOrientation I U} (e : o' = o.restrict U)
    (τ : Canon.ManifoldSpinStructure o n) (h : finrank ℝ E = n)
    (ho : Canon.IsOrientationPreserving o' o (Subtype.val : U → M))
    (hc : ContMDiff I I 1 (Subtype.val : U → M)) : e ▸ τ.pullback h ho hc = τ.restrict U := by
  subst e
  rfl

/-- **Restrictions of spin structures agree.**  Under the bijection of spin structures the
restriction `Canon.ManifoldSpinStructure.restrict` to a connected open subset is the official one,
for connected oriented manifolds of positive dimension. -/
theorem spinEquiv_restrict [ConnectedSpace M] {o : Manifold.Orientation I M} (h : finrank ℝ E = n)
    (U : Opens M) [ConnectedSpace U]
    (p₀ : OrientedFrameBundle (Published2.ManifoldOrientation.restrict o U))
    (σ : SpinStructureB o (differential (Published2.ManifoldOrientation.preserves_restrict o U)
      contMDiff_subtype_val rfl p₀)) :
    ManifoldOrientation.otherEquiv_restrict o U ▸
      spinEquiv p₀ h (Published2.SpinStructure.restrict U σ) = (spinEquiv _ h σ).restrict U := by
  rw [Published2.SpinStructure.restrict, spinEquiv_pullback _ _ h h]
  exact pullback_subtype_val (ManifoldOrientation.otherEquiv_restrict o U) _ h _ _

end Restrict

section TurnOdd

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The frames of an open subset of a 3-manifold, as frames of the manifold. -/
def framesInclusion (o : Manifold.Orientation (𝓡 3) M) (W : Opens M) :
    C(OrientedFrameBundle (Published2.ManifoldOrientation.restrict o W),
      Canon.PositiveFrames o.toOther 3) :=
  ContinuousMap.comp (otherHomeomorph (o := o) finrank_euclideanSpace_fin : C(_, _))
    (push (Published2.ManifoldOrientation.preserves_restrict o W) contMDiff_subtype_val)

/-- The frames of an open subset are the frames over the subset. -/
theorem range_framesInclusion (o : Manifold.Orientation (𝓡 3) M) (W : Opens M) :
    Set.range (framesInclusion o W) = Canon.framesOver o.toOther W := by
  ext e
  obtain ⟨p, rfl⟩ := (otherHomeomorph (o := o) finrank_euclideanSpace_fin).surjective e
  have hfoot : Canon.PositiveFrames.foot o.toOther 3
      (otherHomeomorph finrank_euclideanSpace_fin p) = proj p :=
    DFunLike.congr_fun (Frames.foot_comp_otherHomeomorph finrank_euclideanSpace_fin) p
  have hp := Set.ext_iff.1 (range_push (Published2.ManifoldOrientation.preserves_restrict o W)
    contMDiff_subtype_val) p
  rw [Subtype.range_val] at hp
  rw [Set.mem_preimage, hfoot]
  refine Iff.trans ?_ hp
  exact exists_congr fun q => (otherHomeomorph (o := o) finrank_euclideanSpace_fin).injective.eq_iff

/-- The space of frames of an open subset is that of the frames of the manifold over the subset. -/
def overHomeomorph (o : Manifold.Orientation (𝓡 3) M) (W : Opens M) :
    OrientedFrameBundle (Published2.ManifoldOrientation.restrict o W) ≃ₜ
      Canon.framesOver o.toOther W :=
  ((otherHomeomorph (o := o) finrank_euclideanSpace_fin).isEmbedding.comp
    (isEmbedding_push (Published2.ManifoldOrientation.preserves_restrict o W)
      contMDiff_subtype_val Topology.IsEmbedding.subtypeVal)).toHomeomorph.trans
    (Homeomorph.setCongr (range_framesInclusion o W))

/-- **Homomorphisms that are odd on turns.**  For a connected open subset `W` of an oriented
3-manifold, a homomorphism modulo two on the first homology of the frames over `W` is odd on turns
exactly when it has the values of an official spin structure of `W` on the closed curves of
frames. -/
theorem isTurnOdd_iff (o : Manifold.Orientation (𝓡 3) M) (W : Opens M) [ConnectedSpace W]
    (p₀ : OrientedFrameBundle (Published2.ManifoldOrientation.restrict o W))
    (u : Canon.singularHomology 1 (Canon.framesOver o.toOther W) →+ ZMod 2) :
    Canon.IsTurnOdd u ↔ ∃ σ : SpinStructureB (Published2.ManifoldOrientation.restrict o W) p₀,
      ∀ γ g, FundamentalGroup.RepresentsLoop g γ →
        u (Canon.closedCurveClass ((overHomeomorph o W : C(_, _)).comp γ)) =
          Canon.signEquiv (Additive.ofMul (σ.1 g)) := by
  let h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hW := Published2.ManifoldOrientation.preserves_restrict o W
  let A := OrientedFrameBundle (Published2.ManifoldOrientation.restrict o W)
  let e : A ≃ₜ Canon.framesOver o.toOther W := overHomeomorph o W
  let j : A ≃ₜ Canon.PositiveFrames (Published2.ManifoldOrientation.restrict o W).toOther 3 :=
    otherHomeomorph h
  constructor
  · intro hu
    let τ : Canon.ManifoldSpinStructure (Published2.ManifoldOrientation.restrict o W).toOther 3 :=
      { finrank_eq := h
        monodromy := u.comp (Canon.singularHomologyMap 1 (j.symm.trans e : C(_, _)))
        monodromy_planeTurn := fun γ hγ => by
          rw [AddMonoidHom.comp_apply, Canon.singularHomologyMap_closedCurveClass]
          exact hu _ (hγ.push ((Manifold.Orientation.preserves_toOther_iff _ o _).2 hW)
            contMDiff_subtype_val) }
    refine ⟨(spinEquiv p₀ h).symm τ, fun γ g hg => ?_⟩
    rw [← monodromy_spinEquiv p₀ h _ hg, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg u (Canon.singularHomologyMap_closedCurveClass _ _)).symm
    congr 2
  · rintro ⟨σ, hσ⟩ γ hγ
    obtain ⟨δ, rfl⟩ : ∃ δ : C(Circle, A), ContinuousMap.comp (e : C(_, _)) δ = γ :=
      ⟨ContinuousMap.comp (e.symm : C(_, _)) γ, ContinuousMap.ext fun z => e.apply_symm_apply _⟩
    have := SpinStructureB.pathConnectedSpace_frames p₀
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ δ
    obtain ⟨q, hq⟩ := (Frames.isPlaneTurn_iff h (by norm_num)
      ((push hW contMDiff_subtype_val).comp δ)).1 hγ
    obtain ⟨p, rfl⟩ : q ∈ Set.range (push hW contMDiff_subtype_val) :=
      mem_range_push hW _ q ⟨proj (δ 1), congrArg proj (DFunLike.congr_fun hq 1)⟩
    have h01 : (⟨0, by omega⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hδ : δ = rotationLoop p _ _ h01 :=
      ContinuousMap.ext fun z => (isEmbedding_push hW contMDiff_subtype_val
        Topology.IsEmbedding.subtypeVal).injective ((DFunLike.congr_fun hq z).trans
          (DFunLike.congr_fun (pushMap_comp_rotationLoop p h01) z).symm)
    rw [hσ δ g hg, σ.2 p _ _ _ g (hδ ▸ hg), Canon.signEquiv_neg_one]

end TurnOdd

end Published2.Links.ManifoldSpin
