/-
Closed one-forms on a closed manifold with finite first homology are exact, in any universe.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.Manifold.SmallOrientedModel

/-!
# Closed one-forms in any universe

## Main results

* `FurtherProofs.TautFoliation.exists_extDeriv_eq_of_finite_abelianization`: closed one-forms on a
  closed oriented manifold are exact if the first homology is finite.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Closed one-forms on a closed oriented manifold of any universe are exact if the first homology
is finite. -/
theorem exists_extDeriv_eq_of_finite_abelianization {n : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [PathConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (o : Manifold.Orientation (𝓡 n) M) (x : M)
    [Finite (Abelianization (FundamentalGroup M x))]
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (hd : Manifold.extDeriv (𝓡 n) η = 0) :
    ∃ f : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 n) f ∧ Manifold.extDeriv (𝓡 n) f = η := by
  obtain ⟨N, _, _, _, -, Φ, -⟩ := exists_type_zero_diffeomorph o
  let e := Φ.symm.toHomeomorph
  have : PathConnectedSpace N := e.surjective.pathConnectedSpace e.continuous
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) N
  have : Finite (Additive (Abelianization (FundamentalGroup N (e x)))) :=
    Finite.of_equiv (Abelianization (FundamentalGroup M x))
      ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(M, N)) x)
        (FundamentalGroup.map_homeomorph_bijective e x)).abelianizationCongr.toEquiv.trans
        Additive.ofMul)
  have : Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (e x)).toEquiv
  obtain ⟨f, hf, hfd⟩ := exists_extDeriv_eq_of_finite_homology (hη.pullback Φ.contMDiff) (by
    rw [extDeriv_pullback hη Φ.contMDiff, hd, pullback_zero])
  refine ⟨pullback (𝓡 n) (𝓡 n) Φ.symm f, hf.pullback Φ.symm.contMDiff, ?_⟩
  rw [extDeriv_pullback hf Φ.symm.contMDiff, hfd, ← pullback_comp
    (Φ.contMDiff.mdifferentiable (by simp)) (Φ.symm.contMDiff.mdifferentiable (by simp)),
    show Φ ∘ Φ.symm = id from funext Φ.apply_symm_apply, pullback_id]

end FurtherProofs.TautFoliation
