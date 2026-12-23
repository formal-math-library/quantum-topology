/-
Spin structures on levels of functions: the restriction of the proofs is the official one.
-/
import Canon.Lemmas.Links2.Proofs.Spin.ManifoldSpinStructure
import Canon.Lemmas.Links2.SpinHypersurface
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin

/-!
# Spin structures on levels of functions

The proofs restrict a spin structure of a 4-manifold to a regular level of a function by completing
the frames of the level with a vector down which the function decreases.  This is the official
restriction of a spin structure to a hypersurface.

## Main result

* `Published2.Links.ManifoldSpin.restrictsTo_iff`
-/

open scoped Manifold ContDiff
open Manifold Module OrientedFrameBundle

noncomputable section

namespace Published2.Links.ManifoldSpin

section Monodromy

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H H' : Type}
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {X Y : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] [ConnectedSpace X] [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
  [ConnectedSpace Y] {o : Manifold.Orientation I X} {o' : Manifold.Orientation J Y}
  {m n : ℕ} [NeZero m] [NeZero n]

/-- Let `F` and `Φ` be one map of frames, in the two versions of the frame spaces.  A spin
structure is pulled back along `Φ` to another one exactly when the two have the same values on loops
of frames and their images under `F`. -/
theorem monodromy_comp_eq_iff (h : finrank ℝ E = m) (h' : finrank ℝ E' = n)
    {F : C(OrientedFrameBundle o, OrientedFrameBundle o')}
    {Φ : C(Canon.PositiveFrames o.toOther m, Canon.PositiveFrames o'.toOther n)}
    (hF : ∀ p, otherHomeomorph h' (F p) = Φ (otherHomeomorph h p)) {p₀ : OrientedFrameBundle o}
    {q₀ : OrientedFrameBundle o'} (σ : SpinStructureB o p₀) (τ : SpinStructureB o' q₀) :
    (spinEquiv q₀ h' τ).monodromy.comp (Canon.singularHomologyMap 1 Φ) =
        (spinEquiv p₀ h σ).monodromy ↔
      ∀ γ g g', FundamentalGroup.RepresentsLoop g γ → FundamentalGroup.RepresentsLoop g' (F.comp γ) →
        σ.1 g = τ.1 g' := by
  let a : OrientedFrameBundle o ≃ₜ Canon.PositiveFrames o.toOther m := otherHomeomorph h
  have hcomp (γ : C(Circle, OrientedFrameBundle o)) :
      Φ.comp (ContinuousMap.comp (a : C(_, _)) γ) =
        ContinuousMap.comp (otherHomeomorph (o := o') h' : C(_, _)) (F.comp γ) :=
    ContinuousMap.ext fun z => (hF (γ z)).symm
  have hτ {γ g'} (hg' : FundamentalGroup.RepresentsLoop g' (F.comp γ)) :
      ((spinEquiv q₀ h' τ).monodromy.comp (Canon.singularHomologyMap 1 Φ))
          (Canon.closedCurveClass (ContinuousMap.comp (a : C(_, _)) γ)) =
        Canon.signEquiv (Additive.ofMul (τ.1 g')) := by
    rw [AddMonoidHom.comp_apply, Canon.singularHomologyMap_closedCurveClass, hcomp]
    exact monodromy_spinEquiv q₀ h' τ hg'
  constructor
  · intro he γ g g' hg hg'
    have h1 := (monodromy_spinEquiv p₀ h σ hg).symm.trans
      ((DFunLike.congr_fun he _).symm.trans (hτ hg'))
    exact Additive.ofMul.injective (Canon.signEquiv.injective h1)
  · refine fun he => Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_
    obtain ⟨δ, rfl⟩ : ∃ δ : C(Circle, OrientedFrameBundle o),
        ContinuousMap.comp (a : C(_, _)) δ = γ :=
      ⟨ContinuousMap.comp (a.symm : C(_, _)) γ, ContinuousMap.ext fun z => a.apply_symm_apply _⟩
    have := SpinStructureB.pathConnectedSpace_frames p₀
    have := SpinStructureB.pathConnectedSpace_frames q₀
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ δ
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop q₀ (F.comp δ)
    refine (hτ hg').trans (Eq.trans ?_ (monodromy_spinEquiv p₀ h σ hg).symm)
    rw [he δ g g' hg hg']

end Monodromy

variable {M N : Canon.ClosedOrientedManifold 3}
  {W : Canon.Bordism M (Canon.ClosedOrientedManifold.empty 3)}

/-- The dimension of a filling of a 3-manifold. -/
theorem finrank_filling :
    finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by
  simp

/-- **Restrictions of spin structures to levels.**  Let `ι` identify a connected 3-manifold with a
regular level of a smooth function on a connected filling.  A spin structure of the filling
restricts to one of the level in the sense of the proofs exactly when it does so officially. -/
theorem restrictsTo_iff [ConnectedSpace N.carrier] [ConnectedSpace W.carrier] {f : W.carrier → ℝ}
    {c : ℝ} {ι : N.carrier → W.carrier} (hf : ContMDiff (Canon.collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hι : W.IsRegularLevel f c ι)
    {p₀ : OrientedFrameBundle (Manifold.Orientation.ofOther N.orientation)}
    {q₀ : OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation)}
    (σ : SpinStructureB _ p₀) (τ : SpinStructureB _ q₀) :
    W.RestrictsTo (spinEquiv q₀ finrank_filling τ) f ι (spinEquiv p₀ finrank_euclideanSpace_fin σ) ↔
      Published2.SpinHypersurface.IsRestriction σ ι τ := by
  obtain ⟨w, -, hd, hpos⟩ := hι.exists_completion hf
  let Φ := Canon.Bordism.completion (hι.contMDiff.continuous_tangentMap (by simp)) w hpos
  have hΦ (e) (i : Fin 3) : (Φ e).1 i.castSucc = tangentMap (𝓡 3) (Canon.collarModel 3) ι (e.1 i) :=
    Canon.Bordism.completion_castSucc e i
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let a : OrientedFrameBundle (Manifold.Orientation.ofOther N.orientation) ≃ₜ
    Canon.PositiveFrames N.orientation 3 := otherHomeomorph h3
  let b : OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation) ≃ₜ
    Canon.PositiveFrames W.orientation 4 := otherHomeomorph finrank_filling
  let F : C(OrientedFrameBundle (Manifold.Orientation.ofOther N.orientation),
      OrientedFrameBundle (Manifold.Orientation.ofOther W.orientation)) :=
    ContinuousMap.comp (b.symm : C(_, _)) (Φ.comp (a : C(_, _)))
  have hF : Published2.SpinHypersurface.IsFrameCompletion ι (Fin.last _) F := by
    refine ⟨by simp, fun p => ⟨?_, fun i => ?_⟩⟩
    · have h0 : ((Φ (a p)).1 0).proj = ι ((a p).1 0).proj :=
        congrArg Bundle.TotalSpace.proj (hΦ (a p) 0)
      refine h0.trans (congrArg ι ?_)
      exact congrArg Bundle.TotalSpace.proj (p.totalSpaceMk_vec _).symm
    · rw [Fin.succAbove_last]
      exact hΦ (a p) (Fin.cast h3 i)
  refine (Canon.Bordism.restrictsTo_iff_monodromy Φ hΦ fun e => by
    rw [Canon.Bordism.completion_last]
    exact hd _).trans ?_
  exact (monodromy_comp_eq_iff h3 finrank_filling (F := F) (fun p => b.apply_symm_apply _)
    σ τ).trans ⟨fun h => ⟨Fin.last _, F, hF, h⟩, fun h γ g g' hg hg' => h.apply_eq hF hg hg'⟩

end Published2.Links.ManifoldSpin
