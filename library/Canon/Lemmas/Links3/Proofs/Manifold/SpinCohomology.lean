import Canon.Bridge.Proofs.Spin.Frames
import Canon.Published3.Manifold.SpinCohomology

/-!
# Spin structures as classes modulo two

The proofs turn a spin structure, a homomorphism from the fundamental group of the frame bundle to
`{1, -1}`, into a class modulo two on the homology of the space of positive frames.  The official
bijection turns it into a class in the first cohomology of the frame bundle.  Both classes have the
same value on every closed curve of frames.
-/

open AlgebraicTopology FundamentalGroup Manifold Module
open scoped Manifold

namespace Published3.Links

/-- The two classes modulo two of a **spin structure** have the same value on every closed curve of
frames. -/
theorem monodromy_otherEquiv_eq_evalLoop {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation I M} {n : ℕ} [NeZero n] (p₀ : OrientedFrameBundle o)
    (h : finrank ℝ E = n) (hn : 3 ≤ n) (σ : SpinStructureB o p₀)
    (γ : C(Circle, OrientedFrameBundle o)) :
    (SpinStructureB.otherEquiv p₀ h hn σ).monodromy (Canon.closedCurveClass
        (ContinuousMap.comp (OrientedFrameBundle.otherHomeomorph (o := o) h : C(_, _)) γ)) =
      singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) (circleLoop γ)
        (spinCohomologyEquiv (by omega) p₀ σ).1 := by
  have := SpinStructureB.pathConnectedSpace_frames p₀
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ γ
  exact (SpinStructureB.monodromy_otherEquiv p₀ h hn σ hg).trans (evalLoop_signClass σ.1 hg).symm

end Published3.Links
