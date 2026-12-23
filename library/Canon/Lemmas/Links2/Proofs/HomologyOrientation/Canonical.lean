import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.HomologyOrientation.Degreewise
import Canon.Lemmas.Links2.Proofs.HomologyOrientation.Basic
import Canon.Lemmas.Links2.Proofs.HomologyOrientation.SelfDual
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalOrientationExists

/-!
# The canonical homology orientation of a closed 3-manifold

`Canon.IsCanonicalHomologyOrientation` is the homology orientation of points, cycles, dual surfaces
and fundamental classes of the components; `Manifold.IsCanonicalHomologyOrientation` is that of
every graded basis with Poincaré dual halves.  They agree on all closed oriented smooth
3-manifolds, connected or not.

## Main results

* `Published2.Links.HomologyOrientation.finiteDimensional_totalRealHomology`: the total real
  homology of a closed oriented 3-manifold is finite dimensional.
* `Published2.Links.HomologyOrientation.isCanonicalHomologyOrientation_iff`: the two notions agree.
-/

noncomputable section

open AlgebraicTopology Module Manifold
open scoped Manifold ContDiff

namespace Published2.Links.HomologyOrientation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The total real homology of a closed oriented 3-manifold has finite dimension, so that it has
homology orientations. -/
theorem finiteDimensional_totalRealHomology [CompactSpace M]
    (o : Canon.ManifoldOrientation (𝓡 3) M) : FiniteDimensional ℝ (Canon.TotalRealHomology M) := by
  obtain ⟨-, -, -, -, -, -, -, -, B, -⟩ := Canon.exists_isCanonicalHomologyOrientation o
  exact Module.Finite.of_basis B

/-- One graded basis with Poincaré dual halves decides which homology orientation is canonical. -/
theorem isCanonicalHomologyOrientation_of_isPositive [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {ωM : AlgebraicTopology.HomologyOrientation M} {k : ℕ → ℕ}
    {h : ∀ i, Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : Manifold.IsCanonicalHomologyOrientation.IsSelfDualBasis o h) (h4 : ∀ i, 3 < i → k i = 0)
    (hω : ωM.IsPositive h) : Manifold.IsCanonicalHomologyOrientation o ωM := by
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨k, h, hh⟩, fun k' h' hh' => ?_⟩
  obtain rfl : k' = k := HomologyOrientation.card_eq_of_bases h' h
  obtain ⟨h₃, h₂, ⟨μ, β, hμ, hy, hδ⟩, ⟨ν, γ, hν, hz, hε⟩⟩ := hh
  obtain ⟨_, _, ⟨μ', β', hμ', hy', hδ'⟩, ⟨ν', γ', hν', hz', hε'⟩⟩ := hh'
  have e₀ := det_mul_det_eq_one_of_dual (p := 2) (h 0) (h' 0)
    ((h 3).reindex (finCongr h₃)) ((h' 3).reindex (finCongr h₃))
    (hμ.exists_boundary_eq_sub hμ') hμ.boundary_eq_zero hδ hδ'
    (fun i => by rw [Basis.reindex_apply]; exact hy i)
    (fun i => by rw [Basis.reindex_apply]; exact hy' i)
  have e₁ := det_mul_det_eq_one_of_dual (p := 1) (h 1) (h' 1)
    ((h 2).reindex (finCongr h₂)) ((h' 2).reindex (finCongr h₂))
    (hν.exists_boundary_eq_sub hν') hν.boundary_eq_zero hε hε'
    (fun i => by rw [Basis.reindex_apply]; exact hz i)
    (fun i => by rw [Basis.reindex_apply]; exact hz' i)
  have hre : ∀ {a b : ℕ} (hab : k' a = k' b)
      (x x' : Basis (Fin (k' a)) ℝ ((singularChainComplexB ℝ M).homology a)),
      (x.reindex (finCongr hab)).det (x'.reindex (finCongr hab)) = x.det x' := fun hab x x' => by
    rw [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  rw [hre h₃ (h 3) (h' 3)] at e₀
  rw [hre h₂ (h 2) (h' 2)] at e₁
  refine hω.of_det_four (fun i hi => h4 i (by omega)) ?_
  have : (h 0).det (h' 0) * (h 1).det (h' 1) * (h 2).det (h' 2) * (h 3).det (h' 3) = 1 := by
    linear_combination ((h 1).det (h' 1) * (h 2).det (h' 2)) * e₀ + e₁
  exact one_pos.trans_eq this.symm

/-- The homology orientation that the proofs attach to an oriented 3-manifold is the canonical one
in the official sense, for all Hausdorff smooth 3-manifolds, with any number of components.  Either
notion holds on compact manifolds only, and there the total real homology is finite dimensional. -/
theorem isCanonicalHomologyOrientation_iff [FiniteDimensional ℝ (Canon.TotalRealHomology M)]
    (o : Canon.ManifoldOrientation (𝓡 3) M) (η : Canon.HomologyOrientation M) :
    Canon.IsCanonicalHomologyOrientation o η ↔
      Manifold.IsCanonicalHomologyOrientation (Manifold.Orientation.ofOther o)
        (orientationEquiv M η) := by
  have key : ∀ η : Canon.HomologyOrientation M, Canon.IsCanonicalHomologyOrientation o η →
      Manifold.IsCanonicalHomologyOrientation (Manifold.Orientation.ofOther o)
        (orientationEquiv M η) := by
    rintro _ ⟨m, p, c, b, h, f, hN, B, hp, hc, hf, rfl, hB⟩
    have he : Canon.IsOrientationPreserving o (Manifold.Orientation.ofOther o).toOther
        (Diffeomorph.refl (𝓡 3) M ∞) := Canon.isOrientationPreserving_id o
    have : CompactSpace M := (Manifold.IsFundamentalCycle.of_copy _ he hc).compactSpace
    obtain ⟨k, g, ε, hk, hε, hg, hdual⟩ := exists_isSelfDualBasis _ he hN hp hc hf hB
    exact isCanonicalHomologyOrientation_of_isPositive hdual hk
      ((isPositive_orientationEquiv_iff _ B g ε hε hg).2 rfl)
  refine ⟨key η, fun h => ?_⟩
  have : CompactSpace M := h.2.1
  obtain ⟨η', hη'⟩ := Canon.exists_isCanonicalHomologyOrientation o
  obtain ⟨k, g, hg⟩ := h.2.2.2.1
  rwa [← (orientationEquiv M).injective
    (((key η' hη').2.2.2.2 k g hg).unique (h.2.2.2.2 k g hg))]

end Published2.Links.HomologyOrientation
