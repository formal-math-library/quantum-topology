/-
The action of the first cohomology group on spin structures: the one of the proofs and the official
one.
-/
import Canon.Lemmas.Links2.Proofs.Spin.ManifoldSpinStructure
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Published2.SpinStructure.CohomologyAction

/-!
# The action of the first cohomology group on spin structures

The spin structures of the proofs are classes modulo 2 on the first homology group of the space of
positive frames, and a class of the base adds its value on the feet of the frames.  The official
ones are homomorphisms from a fundamental group, and a class of the base multiplies them by its
pullback.  The bijection of spin structures turns one action into the other.

## Main results

* `Published2.Links.Spin.spinEquiv_smul`: the two actions agree.
-/

open scoped Manifold
open Module Manifold Published2.OrientedFrames

noncomputable section

namespace Published2.Links.Spin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {n : ℕ} [NeZero n]

/-- **The two actions of mod 2 classes on spin structures agree** on every connected oriented
manifold of positive dimension.  A class on the first homology group acts on the official spin
structures by its values on the fundamental group. -/
theorem spinEquiv_smul (p₀ : OrientedFrameBundle o) (h : finrank ℝ E = n)
    (α : Canon.singularHomology 1 M →+ ZMod 2) (σ : SpinStructureB o p₀) :
    letI := SpinStructure.cohomologyAction o p₀
    ManifoldSpin.spinEquiv p₀ h (Canon.signHom (projection o p₀) α • σ) =
      (ManifoldSpin.spinEquiv p₀ h σ).twist α := by
  have := SpinStructureB.pathConnectedSpace_frames p₀
  let e : OrientedFrameBundle o ≃ₜ Canon.PositiveFrames o.toOther n :=
    OrientedFrameBundle.otherHomeomorph h
  refine Canon.ManifoldSpinStructure.ext (Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_)
  obtain ⟨δ, rfl⟩ : ∃ δ : C(Circle, OrientedFrameBundle o),
      (e : C(OrientedFrameBundle o, Canon.PositiveFrames o.toOther n)).comp δ = γ :=
    ⟨(e.symm : C(Canon.PositiveFrames o.toOther n, OrientedFrameBundle o)).comp γ,
      ContinuousMap.ext fun z => e.apply_symm_apply (γ z)⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ δ
  refine (ManifoldSpin.monodromy_spinEquiv p₀ h _ hg).trans ?_
  change Canon.signEquiv (Additive.ofMul (σ.1 g) + Additive.ofMul
    (Canon.signHom (projection o p₀) α (FundamentalGroup.map (projection o) p₀ g))) =
      (ManifoldSpin.spinEquiv p₀ h σ).monodromy _ + α _
  rw [map_add, ManifoldSpin.monodromy_spinEquiv p₀ h σ hg]
  refine congrArg _ ?_
  rw [Canon.signHom_apply, ofMul_toMul, AddEquiv.apply_symm_apply,
    Canon.singularHomologyMap_closedCurveClass,
    ← Canon.closedCurveClass_eq_loopClassHom (hg.map (projection o))]
  refine congrArg (fun c => α (Canon.closedCurveClass c)) (ContinuousMap.ext fun z => ?_)
  obtain ⟨b, -, hb⟩ := (δ z).2
  exact (congrArg Bundle.TotalSpace.proj (hb _)).symm

end Published2.Links.Spin

end
