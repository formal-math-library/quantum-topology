/-
The signature of a compact four-manifold with boundary from the form on its second homology.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Lemmas.Manifold.HomologyFormSignature
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.SignaturePointValue

/-!
# The signature of a four-manifold from its homology

If the second integral homology of a compact oriented four-manifold, possibly with boundary, has a
finite basis, the signature of the manifold is that of the matrix of the intersection form.

## Main results

* `FurtherTheorems.GordonLitherland.isSignature_iff_toMatrix`.
-/

open scoped Manifold
open Set AlgebraicTopology Manifold IsHomologyIntersectionForm
  BordismPresentation.SignatureLayer

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) 1 M] {o : Orientation (𝓡∂ 4) M}

/-- **The signature from homology.**  The signature of a compact oriented four-manifold is that of
the matrix of the intersection form in a basis of the second homology. -/
theorem isSignature_iff_toMatrix {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))}
    (hQ : IsHomologyIntersectionForm o Q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) {s : ℤ} :
    IsSignature 1 o s ↔
      s = ((LinearMap.BilinForm.toMatrix v Q).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨⟨μ, hμ, hcap⟩, hval⟩ := hQ
  have := secondCountableTopology_of_halfSpace (M := M) 4
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ M ℝ ((𝓡∂ 4).boundary M) (1 + 1)) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact FurtherTheory.Rho.finiteDimensional_relativeCohomology_boundary
      TopManifold.IsTopologicalManifold.of_chartedSpace 1
  have key : ∀ (z : singularChain M (1 + 1 + (1 + 1))) (hz : IsFundamentalCycle o z),
      (sigPos (cupForm hz.2.1).toQuadraticMap : ℤ) - sigNeg (cupForm hz.2.1).toQuadraticMap =
        ((LinearMap.BilinForm.toMatrix v Q).map (Int.cast : ℤ → ℝ)).signature := fun z hz => by
    obtain ⟨c, hc, w, hw⟩ := hμ.exists_boundary_eq_sub_sub_halfSpace (m := 2) hz
    choose α hα using fun i => hcap (v i)
    have hα' : ∀ i, IsCapClass z (α i).1 (v i) := fun i =>
      (hα i).of_sub_sub_mem (α i).2 hμ.2.1 hz.2.1 hc hw
    have hspan : Submodule.span ℤ (range fun i => cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm (capChain 2 2 (2 + 2) (α i).1 z))) = ⊤ := by
      simp only [← (hα' _).eq_cycleClass]
      exact v.span_eq
    rw [sigPos_sub_sigNeg_cupForm (by decide) hz.2.1 (fun i => (α i).2) hspan]
    congr 2
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact (hval z (α i) (α j) _ _ hz (hα' i) (hα' j)).symm
  rw [isSignature_iff_exists_sigPos_sub_sigNeg]
  constructor
  · rintro ⟨z, q, hz, hq, rfl⟩
    rw [← key z hz]
    have : q = (cupForm (m := 1 + 1) hz.2.1).toQuadraticMap := by
      ext x
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact hq φ
    rw [this]
  · rintro rfl
    exact ⟨μ, (cupForm (m := 1 + 1) hμ.2.1).toQuadraticMap, hμ, fun φ => cupForm_mk hμ.2.1 φ φ,
      (key μ hμ).symm⟩

end FurtherTheorems.GordonLitherland
