import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismSingularities.Reduction.Proofs.Transport
import Canon.CobordismSingularities.Test.Proofs.Final
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# Boundary theories and bordisms of manifolds with singularities

Lurie defines the framed bordisms with a boundary theory as the bordisms of manifolds with one kind
of singularity: the link is a point, so that a manifold with such singularities is a manifold with
boundary.  They are equivalent to the framed bordisms with coloured boundary, and a boundary theory
for a field theory `Z` is an extension of `Z` to them.

## Main results

* `HigherBord.exists_isFramedBoundaryTheory_iff`: boundary theories as extensions to the bordisms
  of manifolds with singularities.
-/

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace CobordismSingularities

namespace HigherBord

/-- **Boundary theories are extensions to Lurie's bordisms with a boundary theory.**  These are the
framed bordisms of manifolds with singularities whose link is a point, the category
`(halfIntervalEnd n).datum.bord` with the inclusion `(halfIntervalEnd n).frInclusion` of the framed
bordisms.  Some map `f` from them to the framed bordisms with coloured boundary is a weak
equivalence at every value and every multi-index and carries this inclusion to
`PBordFrBdryGamma.inclusion`.  For every symmetric monoidal `(∞, n + 1)`-category `C`

* every functor on Lurie's bordisms is, up to equivalence, the restriction along `f` of one on the
  bordisms with coloured boundary, and this one is unique up to equivalence;
* `Zb` is a boundary theory for `Z` if and only if the functor on Lurie's bordisms that it
  restricts to is `Z` on the framed bordisms, up to equivalence. -/
theorem exists_isFramedBoundaryTheory_iff (n : ℕ) :
    ∃ f : (halfIntervalEnd n).datum.bord ⟶ PBordFrBdryGamma n (n + 1),
      (∀ m K, IsWeakEquivalence ((f.app m).app K)) ∧
      (halfIntervalEnd n).frInclusion ≫ f = PBordFrBdryGamma.inclusion n (n + 1) ∧
      ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}, IsSymmetricMonoidalComplete C →
        (∀ Y : (symmMonoidalFun (halfIntervalEnd n).datum.bord C).Obj,
          ∃ Zb, IsEquivalentObj _ (objMap (symmMonoidalFun.precomp f C) Zb) Y) ∧
        (∀ Zb Zb', IsEquivalentObj _ (objMap (symmMonoidalFun.precomp f C) Zb)
          (objMap (symmMonoidalFun.precomp f C) Zb') ↔ IsEquivalentObj _ Zb Zb') ∧
        ∀ Zb Z, IsFramedBoundaryTheory Zb Z ↔
          IsEquivalentObj _ (objMap (symmMonoidalFun.precomp (halfIntervalEnd n).frInclusion C)
            (objMap (symmMonoidalFun.precomp f C) Zb)) Z := by
  obtain ⟨f, hf, hi, -⟩ : ∃ f : (halfIntervalEnd n).datum.bord ⟶ PBordFrBdryGamma n (n + 1), _ :=
    Test.exists_levelwise_weakEquivalence n
  refine ⟨f, hf, hi, fun {C} hC => ?_⟩
  have h : BraidedDualizability.Transport.IsCompleteEquivalence (symmMonoidalFun.precomp f C) :=
    ⟨Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ hC.2,
      Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ hC.2,
      CobordismLurie.Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise f hf hC⟩
  refine ⟨h.exists_isEquivalentObj id fun Zb => ⟨Zb, ?_⟩, fun Zb Zb' => ⟨h.isEquivalentObj_of_map,
    isEquivalentObj_objMap _⟩, fun Zb Z => ?_⟩
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal h.1 _ _).2 rfl
  · have e : symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n (n + 1)) C =
        symmMonoidalFun.precomp f C ≫ symmMonoidalFun.precomp (halfIntervalEnd n).frInclusion C :=
      (congrArg (symmMonoidalFun.precomp · C) hi.symm).trans
        (Reduction.precomp_comp (halfIntervalEnd n).frInclusion f)
    rw [IsFramedBoundaryTheory, e]
    exact Iff.rfl

end HigherBord
