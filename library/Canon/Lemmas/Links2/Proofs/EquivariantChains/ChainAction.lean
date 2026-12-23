import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EquivariantChains
import Canon.Published2.EquivariantChains

/-!
# Chains of the maximal abelian covering over the group ring

`Canon.MaximalAbelianCover.chainAction` is the action of the integral group ring of the abelianised
fundamental group on the singular chains of the maximal abelian covering. It is the module structure
of the official complex `Published2.EquivariantChains.singularChainComplex`.
-/

open AlgebraicTopology Topology.RelCWComplex Published2.EquivariantChains

noncomputable section

universe u v w

namespace Published2.Links.EquivariantChains

section General

variable (R : Type v) [CommRing R] (E : Type u) [TopologicalSpace E] (G : Type w) [Group G]
  [MulAction G E] [ContinuousConstSMul G E] (n : ℕ)

/-- The elements of the official module over the group ring are the singular chains. -/
def toChain : (singularChainComplex R E G).X n ≃+ (singularChainComplexB R E).X n :=
  (singularRepresentation R E G n).asModuleEquiv.toAddEquiv

variable {R E G n}

/-- A multiple of a group element moves a chain by this element. -/
theorem toChain_single_smul (g : G) (r : R) (c : (singularChainComplex R E G).X n) :
    toChain R E G n (MonoidAlgebra.single g r • c) =
      r • ((singularChainMap R (smulMap G g : C(E, E))).f n).hom (toChain R E G n c) := by
  refine ((singularRepresentation R E G n).asModuleEquiv_map_smul _ _).trans ?_
  rw [Representation.asAlgebraHom_single]
  rfl

end General

/-- The image of a chain under a continuous map is the official one. -/
theorem chainEquiv_pushChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {n : ℕ} (c : Canon.singularChains X n) :
    EulerStructure.chainEquiv Y n (Canon.pushChain f n c) =
      ((singularChainMap ℤ f).f n).hom (EulerStructure.chainEquiv X n c) := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (A := (singularChainComplexB ℤ Y).X n)
    (f := (EulerStructure.chainEquiv Y n).toAddMonoidHom.comp (Canon.pushChain f n))
    (g := ((singularChainMap ℤ f).f n).hom.toAddMonoidHom.comp
      (EulerStructure.chainEquiv X n).toAddMonoidHom) fun σ => ?_) c
  change EulerStructure.chainEquiv Y n (Canon.pushChain f n σ.toChain) =
    ((singularChainMap ℤ f).f n).hom (EulerStructure.chainEquiv X n σ.toChain)
  rw [Canon.pushChain_toChain]
  refine (EulerStructure.chainEquiv_chain (f.comp σ)).trans (Eq.trans ?_ (congrArg
    ((singularChainMap ℤ f).f n).hom (EulerStructure.chainEquiv_chain σ)).symm)
  exact (singularChainComplexB.map_ofSimplex ℤ f σ).symm

variable {X : Type} [TopologicalSpace X] {x : X} (P : Canon.MaximalAbelianCover X x)

/-- The covering transformations are continuous. -/
local instance : ContinuousConstSMul (Abelianization (FundamentalGroup X x)) P.Total :=
  P.isQuotientCoveringMap.toContinuousConstSMul

/-- The singular chains of the maximal abelian covering are the elements of the official module
over the group ring. -/
def chainEquiv (n : ℕ) : Canon.singularChains P.Total n ≃+
    (singularChainComplex ℤ P.Total (Abelianization (FundamentalGroup X x))).X n :=
  (EulerStructure.chainEquiv P.Total n).trans (toChain ℤ P.Total _ n).symm

/-- The boundary of a chain is the official one. -/
theorem chainEquiv_boundary (n : ℕ) (c : Canon.singularChains P.Total (n + 1)) :
    chainEquiv P n (Canon.singularBoundary P.Total n c) =
      ((singularChainComplex ℤ P.Total (Abelianization (FundamentalGroup X x))).d (n + 1) n).hom
        (chainEquiv P (n + 1) c) := by
  refine (toChain ℤ P.Total _ n).injective ?_
  refine Eq.trans ?_ (singularChainOf_d _).symm
  exact EulerStructure.chainEquiv_boundary n c

/-- **The action of the group ring on the chains of the maximal abelian covering** is the
multiplication in the official module. -/
theorem chainEquiv_chainAction {n : ℕ}
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
    (c : Canon.singularChains P.Total n) :
    chainEquiv P n (P.chainAction n a c) = a • chainEquiv P n c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_smul]; exact map_zero _
  | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]; exact map_add _ _ _
  | single g m =>
    rw [Canon.MaximalAbelianCover.chainAction_single, map_zsmul]
    refine (toChain ℤ P.Total _ n).injective ?_
    rw [toChain_single_smul, map_zsmul]
    exact (congrArg (m • ·) (chainEquiv_pushChain (Canon.MaximalAbelianCover.deckMap P g) c)).trans
      (int_smul_eq_zsmul _ m _).symm

end Published2.Links.EquivariantChains
