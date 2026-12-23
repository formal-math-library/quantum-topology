/-
The bidegree parts of a skein lasagna module, split by classes.
-/
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree

/-!
# Bidegree parts are sums of their parts of given class

With empty boundary link the part of one bidegree of a skein lasagna module is the direct sum,
over the classes in second homology, of its intersections with the summands of the classes.

## Main results

* `KhovanovStudies.nonempty_gradedPiece_equiv_classes`: the direct sum, along any indexing of the
  classes.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Lasagna
open scoped Manifold ContDiff

namespace KhovanovStudies

variable {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N} {W : Type} [TopologicalSpace W]
  [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type}

/-- The part of bidegree `q` is the direct sum over the classes of its parts of given class. -/
theorem nonempty_gradedPiece_equiv_classes
    (c : ι ≃ (singularHomologyB ℤ 2).obj (TopCat.of W)) (q : ℤ × ℤ) :
    Nonempty (↥(SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) q) ≃ₗ[k]
      DirectSum ι fun i => ↥(SkeinModule.classPiece o A (c i) ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) q)) := by
  classical
  set P : ι → Submodule k _ := fun i => SkeinModule.classPiece o A (c i) ⊓
    SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) q
  have indep : iSupIndep P :=
    SkeinModule.iSupIndep_classPiece_inf_gradedPiece.comp (f := fun i => (c i, q))
      fun i j h => c.injective (congrArg Prod.fst h)
  have eq : ⨆ i, P i = SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) q := by
    refine le_antisymm (iSup_le fun i => inf_le_right) (Submodule.span_le.2 ?_)
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨α, hα⟩ := F.filling.exists_hasClass
    refine Submodule.mem_iSup_of_mem (c.symm α) ⟨?_, Submodule.subset_span ⟨F, hF, rfl⟩⟩
    rw [c.apply_symm_apply]
    exact Submodule.subset_span ⟨F, hα, rfl⟩
  exact ⟨((LinearEquiv.ofInjective (DFinsupp.lsum ℕ fun i => (P i).subtype)
    indep.dfinsupp_lsum_injective).trans (LinearEquiv.ofEq _ _
      ((Submodule.iSup_eq_range_dfinsupp_lsum P).symm.trans eq))).symm⟩

end KhovanovStudies

end
