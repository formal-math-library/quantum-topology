/-
Contact pairs on manifolds of the lowest universe.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.FurtherProofs.TautFoliation.ContactPair

/-!
# Contact pairs under diffeomorphisms

A contact pair is carried back along diffeomorphisms that preserve the orientation.  So a compact
manifold with a contact pair is diffeomorphic to one of the lowest universe with a contact pair.

## Main results

* `FurtherProofs.TautFoliation.IsContactPair.pullback`
* `FurtherProofs.TautFoliation.IsContactPair.exists_type_zero`
-/

open Module
open GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}

/-- A positive three-form is positive after pull-back along a map that preserves the orientation. -/
theorem isPositiveAt_pullback {f : N → M} {x : N} (hf : oN.PreservesAt o f x)
    {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} (h : IsPositiveAt o Ω (f x)) :
    IsPositiveAt oN (Manifold.pullback (𝓡 3) (𝓡 3) f Ω) x := by
  obtain ⟨A, hA, ho⟩ := hf
  intro b hb
  have h1 : (b.map A).orientation = o.toFun (f x) := by
    rw [← ho, Basis.orientation_map, hb]
    exact (congrArg (fun e => e (_root_.Orientation.map _ A (oN.toFun x)))
      (_root_.Orientation.reindex_refl ℝ (TangentSpace (𝓡 3) (f x))
        (ι := Fin (finrank ℝ Space3)))).symm
  refine (h _ h1).trans_eq (congrArg (Ω (f x)) (funext fun i => ?_))
  exact hA _

variable {β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Contact pairs are carried back** along diffeomorphisms that preserve the orientation. -/
theorem IsContactPair.pullback (h : IsContactPair o β α α') (Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hΦ : oN.Preserves o Φ) :
    IsContactPair oN (Manifold.pullback (𝓡 3) (𝓡 3) Φ β) (Manifold.pullback (𝓡 3) (𝓡 3) Φ α)
      (Manifold.pullback (𝓡 3) (𝓡 3) Φ α') := by
  have hw : ∀ γ δ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (Manifold.pullback (𝓡 3) (𝓡 3) Φ γ)
        (Manifold.extDeriv (𝓡 3) (Manifold.pullback (𝓡 3) (𝓡 3) Φ δ)) =
      Manifold.pullback (𝓡 3) (𝓡 3) Φ (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) γ
        (Manifold.extDeriv (𝓡 3) δ)) := fun γ δ => by
    rw [Manifold.extDeriv_pullback_diffeomorph, Manifold.pullback_wedgeOne]
  have hneg : (-oN).Preserves (-o) Φ := Manifold.Orientation.preserves_neg_neg_iff.2 hΦ
  refine ⟨h.isSmoothForm.pullback Φ.contMDiff, isContactForm_iff.2
    ⟨h.isContactForm.1.pullback Φ.contMDiff, fun x => ?_⟩, isContactForm_iff.2
    ⟨h.isContactForm_neg.1.pullback Φ.contMDiff, fun x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [contactVolume, hw]
    exact isPositiveAt_pullback (hΦ x) ((isContactForm_iff.1 h.isContactForm).2 _)
  · rw [contactVolume, hw]
    exact isPositiveAt_pullback (hneg x) ((isContactForm_iff.1 h.isContactForm_neg).2 _)
  · rw [hw]
    exact isPositiveAt_pullback (hΦ x) (h.isPositiveAt _)
  · rw [hw]
    exact isPositiveAt_pullback (hΦ x) (h.isPositiveAt_neg _)

/-- **A compact manifold with a contact pair is diffeomorphic to one of the lowest universe.** -/
theorem IsContactPair.exists_type_zero [CompactSpace M] (h : IsContactPair o β α α') :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : N ≃ₜ M) (oN : Manifold.Orientation (𝓡 3) N)
      (β α α' : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), IsContactPair oN β α α' := by
  obtain ⟨N, _, _, _, oN, Φ, hΦ⟩ := Manifold.exists_type_zero_diffeomorph o
  exact ⟨N, _, _, _, Φ.toHomeomorph, oN, _, _, _, h.pullback Φ hΦ⟩

end FurtherProofs.TautFoliation
