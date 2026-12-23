import Canon.Lemmas.Links2.SingularHomology.ChainBoundary
import Canon.Lemmas.SingularHomology.Bounded.Duality
import Canon.Published2.SingularHomology.RelativeCycles

/-!
# The chains that do not change a relative class

The proofs on bounded cochains work with the real singular chains of Mathlib's complex, for the
whole space seen as a subset of itself.  For a subset `B`, the chains which do not change a class
modulo `B` are sums of a boundary and a chain of `B`.  They are the official relative boundaries.

## Main definitions

* `Published2.Links.SingularHomology.mathlibEquiv`: the chains of Mathlib's complex are the
  official chains.
* `Published2.Links.SingularHomology.univEquiv`: so are those of the whole space seen as a subset.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Opposite Simplicial Set

universe u v

namespace Published2.Links.SingularHomology

variable (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)

/-- The singular chains of Mathlib's complex are the official chains, the finite combinations of
singular simplices. -/
def mathlibEquiv : (singularChainComplexB R X).X n ≃ₗ[R]
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n :=
  singularChainLinearEquivFinsupp R X n

variable {X}

/-- The map of Mathlib's chains which a continuous map induces is the official one. -/
theorem mathlibEquiv_map {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) :
    (mathlibEquiv R Y n).toLinearMap ∘ₗ ((singularChainMap R f).f n).hom =
      (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom ∘ₗ
        (mathlibEquiv R X n).toLinearMap := by
  refine singularChain_linearMap_ext R fun σ => ?_
  refine (congrArg (mathlibEquiv R Y n) (map_singularSimplexChain R f σ)).trans
    ((singularChainLinearEquivFinsupp_singularSimplexChain R _).trans (Eq.trans ?_
      (congrArg (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom
        (singularChainLinearEquivFinsupp_singularSimplexChain R σ)).symm))
  exact ((Finsupp.lmapDomain_apply _ _ _ _).trans Finsupp.mapDomain_single).symm

/-- The boundary of Mathlib's chains is the official one. -/
theorem mathlibEquiv_d :
    (mathlibEquiv R X n).toLinearMap ∘ₗ ((singularChainComplexB R X).d (n + 1) n).hom =
      (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom ∘ₗ
        (mathlibEquiv R X (n + 1)).toLinearMap := by
  refine singularChain_linearMap_ext R fun σ => ?_
  refine (congrArg (mathlibEquiv R X n) (d_singularSimplexChain R σ)).trans (Eq.trans ?_
    (congrArg (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom
      (singularChainLinearEquivFinsupp_singularSimplexChain R σ)).symm)
  refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (Published2.SingularHomology.d_single R σ 1).symm)
  refine (map_zsmul _ _ _).trans ((congrArg _
    (singularChainLinearEquivFinsupp_singularSimplexChain R _)).trans ?_)
  exact (Finsupp.smul_single _ _ _).trans
    (congrArg _ ((zsmul_eq_mul _ _).trans (by push_cast; rfl)))

variable (X) in
/-- The map from the official chains of the whole space, seen as a subset of itself, to those of the
space. -/
def fromUniv : (TopCat.singularChainComplexOver R).obj (TopCat.of (univ : Set X)) ≅
    (TopCat.singularChainComplexOver R).obj (TopCat.of X) :=
  (TopCat.singularChainComplexOver R).mapIso (TopCat.isoOfHomeo (X := TopCat.of (univ : Set X))
    (Y := TopCat.of X) (Homeomorph.Set.univ X))

/-- The chains of the whole space, seen as a subset of itself, are the official chains. -/
def univEquiv : (singularChainComplexB R (univ : Set X)).X n ≃ₗ[R]
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n :=
  mathlibEquiv R univ n ≪≫ₗ
    ((HomologicalComplex.eval _ _ n).mapIso (fromUniv R X)).toLinearEquiv

/-- The boundary of the chains of the whole space is the official one. -/
theorem univEquiv_d :
    (univEquiv R n).toLinearMap ∘ₗ ((singularChainComplexB R (univ : Set X)).d (n + 1) n).hom =
      (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom ∘ₗ
        (univEquiv R (n + 1)).toLinearMap := by
  refine LinearMap.ext fun c => ?_
  refine (congrArg ((fromUniv R X).hom.f n).hom
    (LinearMap.congr_fun (mathlibEquiv_d R n (X := (univ : Set X))) c)).trans ?_
  exact ConcreteCategory.congr_hom ((fromUniv R X).hom.comm (n + 1) n).symm _

/-- The inclusion of a subset on the chains is the official one. -/
theorem univEquiv_inclusion (B : Set X) :
    (univEquiv R n).toLinearMap ∘ₗ ((inclusionChainMap R univ B (subset_univ B)).f n).hom =
      (((TopCat.singularChainComplexOver R).map
        (TopCat.ofHom ⟨((↑) : B → X), continuous_subtype_val⟩)).f n).hom ∘ₗ
        (mathlibEquiv R B n).toLinearMap := by
  refine LinearMap.ext fun c => ?_
  refine (congrArg ((fromUniv R X).hom.f n).hom (LinearMap.congr_fun (mathlibEquiv_map R n
    (restrictPair (ContinuousMap.id X) (fun _ hx => subset_univ B hx))) c)).trans ?_
  let i : TopCat.of B ⟶ TopCat.of (univ : Set X) :=
    TopCat.ofHom (restrictPair (ContinuousMap.id X) fun _ hx => subset_univ B hx)
  exact congrArg (fun f => (f.f n).hom (mathlibEquiv R B n c))
    ((TopCat.singularChainComplexOver R).map_comp i
      (TopCat.isoOfHomeo (Y := TopCat.of X) (Homeomorph.Set.univ X)).hom).symm

/-- **The chains that do not change a class modulo `B`**, `SingularSubdivision.negligibleChains`,
are the official relative boundaries with real coefficients, for every subset `B` of a space. -/
theorem map_univEquiv_negligibleChains (B : Set X) (k : ℕ) :
    (SingularSubdivision.negligibleChains B k).map (univEquiv ℝ k).toLinearMap =
      Published2.SingularHomology.relativeBoundaries ℝ B k := by
  rw [SingularSubdivision.negligibleChains, Submodule.map_sup, ← LinearMap.range_comp,
    ← LinearMap.range_comp, univEquiv_d, univEquiv_inclusion, LinearEquiv.range_comp,
    LinearEquiv.range_comp]
  rfl

end Published2.Links.SingularHomology
