/-
The spin structure of a filling on its interior: the version of the proofs is the official one.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Interior
import Canon.Lemmas.Links2.Proofs.Spin.ManifoldSpinStructure
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedRegular

/-!
# The spin structure of the interior of a filling

The proofs restrict a spin structure of a 4-manifold with boundary to the interior, with charts in
Euclidean space.  This is the official restriction to the open subset of interior points, carried to
the other charts by the identity.

## Main result

* `Published2.Links.ManifoldSpin.spinEquiv_interiorSpin`
-/

open scoped Manifold ContDiff
open Manifold Module OrientedFrameBundle Published2.OrientedFrames

noncomputable section

namespace Published2.Links.ManifoldSpin

/-- Pull-backs of spin structures of the proofs compose. -/
theorem pullback_pullback {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H H' H'' : Type}
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' 1 Y]
    [TopologicalSpace Z] [ChartedSpace H'' Z] [IsManifold I'' 1 Z]
    {o : Canon.ManifoldOrientation I X} {o' : Canon.ManifoldOrientation I' Y}
    {o'' : Canon.ManifoldOrientation I'' Z} {n : ℕ} [NeZero n] {f : X → Y} {g : Y → Z}
    (τ : Canon.ManifoldSpinStructure o'' n) (h : finrank ℝ E = n) (h' : finrank ℝ E' = n)
    (hf : Canon.IsOrientationPreserving o o' f) (hf' : ContMDiff I I' 1 f)
    (hg : Canon.IsOrientationPreserving o' o'' g) (hg' : ContMDiff I' I'' 1 g)
    (hgf : Canon.IsOrientationPreserving o o'' (g ∘ f)) :
    (τ.pullback h' hg hg').pullback h hf hf' = τ.pullback h hgf (hg'.comp hf') := by
  refine Canon.ManifoldSpinStructure.ext (AddMonoidHom.ext fun c => ?_)
  have key : (Canon.PositiveFrames.push (n := n) hg hg').comp (Canon.PositiveFrames.push hf hf') =
      Canon.PositiveFrames.push hgf (hg'.comp hf') :=
    ContinuousMap.ext fun e => Subtype.ext (funext fun i => (tangentMap_comp_at (e.1 i)
      (hg'.mdifferentiableAt (by simp)) (hf'.mdifferentiableAt (by simp))).symm)
  show τ.monodromy (Canon.singularHomologyMap 1 _ (Canon.singularHomologyMap 1 _ c)) =
    τ.monodromy (Canon.singularHomologyMap 1 _ c)
  rw [← Canon.singularHomologyMap_comp, key]

variable {M : Canon.ClosedOrientedManifold 3}
  (W : Canon.Bordism M (Canon.ClosedOrientedManifold.empty 3))

/-- The identity of the interior preserves the orientation of the proofs and the official one. -/
theorem preserves_interior : (Manifold.Orientation.ofOther W.interiorOrientation).Preserves
    (Published2.ManifoldOrientation.restrict (Manifold.Orientation.ofOther W.orientation)
      W.interiorOpens) (ManifoldOrientation.interiorDiffeomorph W) :=
  ManifoldOrientation.preserves_interiorOrientation W

/-- The identity of the interior is continuously differentiable. -/
theorem contMDiff_interior :
    ContMDiff (𝓡 4) (Canon.collarModel 3) 1 (ManifoldOrientation.interiorDiffeomorph W) :=
  (ManifoldOrientation.interiorDiffeomorph W).contMDiff.of_le (by simp)

/-- The two models of a filling have one dimension. -/
theorem finrank_interior : finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
    finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) := by
  simp

variable [ConnectedSpace W.carrier]

/-- The open subset of interior points of a connected filling is connected. -/
instance connectedSpace_interiorOpens : ConnectedSpace W.interiorOpens :=
  connectedSpace_interior (J := Canon.collarModel 3)

/-- The interior of a connected filling is connected. -/
instance connectedSpace_interior : ConnectedSpace W.Interior :=
  inferInstanceAs (ConnectedSpace W.interiorOpens)

/-- **The spin structure of the interior.**  Let `W` be a connected filling of a closed oriented
3-manifold.  Under the bijections of spin structures, `Canon.Bordism.interiorSpin` is the official
restriction to the open subset of interior points, followed by the official pull-back along the
identity between the two versions of the interior. -/
theorem spinEquiv_interiorSpin
    (p₀ : OrientedFrameBundle (Manifold.Orientation.ofOther W.interiorOrientation))
    (σ : SpinStructureB (Manifold.Orientation.ofOther W.orientation)
      (differential (Published2.ManifoldOrientation.preserves_restrict _ W.interiorOpens)
        contMDiff_subtype_val rfl
          (differential (preserves_interior W) (contMDiff_interior W) finrank_interior p₀))) :
    spinEquiv p₀ finrank_euclideanSpace_fin (Published2.SpinStructure.pullback
      (preserves_interior W) (contMDiff_interior W) finrank_interior
        (Published2.SpinStructure.restrict W.interiorOpens σ)) =
      W.interiorSpin (spinEquiv _ (finrank_interior.symm.trans finrank_euclideanSpace_fin) σ) := by
  let h : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  rw [spinEquiv_pullback _ _ h (finrank_interior.symm.trans h), Published2.SpinStructure.restrict,
    spinEquiv_pullback _ _ (finrank_interior.symm.trans h) (finrank_interior.symm.trans h)]
  exact pullback_pullback (Y := W.interiorOpens) (I' := Canon.collarModel 3)
    (f := ManifoldOrientation.interiorDiffeomorph W) (g := Subtype.val) _ h
    (finrank_interior.symm.trans h) _ _ _ _ W.isOrientationPreserving_interiorIncl

end Published2.Links.ManifoldSpin
