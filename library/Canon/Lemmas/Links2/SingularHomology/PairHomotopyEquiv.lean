/-
Maps of pairs that are homotopy equivalences on both spaces.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.NormalizedRelative
import Mathlib.Topology.Homotopy.Equiv

/-!
# Relative homology and homotopy equivalences of the two spaces of a pair

A commuting square of continuous maps whose horizontal maps are injective and whose vertical maps
are homotopy equivalences induces isomorphisms on the relative singular homology
`TopCat.relativeSingularHomologyFunctor` in every degree, by the five lemma.  The homotopy inverses
need not form a commuting square.

## Main results

* `Published2.PairHomotopy.quasiIso_normalizedSingularChainFunctor_map`: a homotopy equivalence
  induces a quasi-isomorphism of normalized singular chains.
* `Published2.PairHomotopy.isIso_relativeSingularHomologyFunctor_map`: the statement above.
-/

universe u

open CategoryTheory Limits TopCat

namespace Published2.PairHomotopy

variable (R : Type u) [CommRing R]

/-- A continuous map that is the underlying map of a homotopy equivalence induces a
quasi-isomorphism of normalized singular chains, in degrees `ℕ`. -/
theorem quasiIso_normalizedSingularChainFunctorNat_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (e : ContinuousMap.HomotopyEquiv X Y) (he : e.toFun = f.hom) :
    QuasiIso ((normalizedSingularChainFunctorNat R).map f) := by
  have h1 : QuasiIso ((singularChainFunctor R).map f) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h := (AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv (C := ModuleCat.{u} R)
      (ModuleCat.of R R) n e).isIso_hom
    have hf : f = TopCat.ofHom e.toFun := by rw [he]; rfl
    rw [hf]
    exact h
  have h2 : QuasiIso ((toNormalizedSingularChains R).app X ≫
      (normalizedSingularChainFunctorNat R).map f) := by
    rw [← (toNormalizedSingularChains R).naturality f]
    infer_instance
  exact quasiIso_of_comp_left ((toNormalizedSingularChains R).app X) _

/-- A continuous map that is the underlying map of a homotopy equivalence induces a
quasi-isomorphism of normalized singular chains. -/
theorem quasiIso_normalizedSingularChainFunctor_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (e : ContinuousMap.HomotopyEquiv X Y) (he : e.toFun = f.hom) :
    QuasiIso ((normalizedSingularChainFunctor R).map f) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingDownNatToInt).2
    (quasiIso_normalizedSingularChainFunctorNat_map R f e he)

/-- A map of pairs, presented as a commuting square whose horizontal maps are injective, induces
isomorphisms of relative singular homology in every degree if both of its components are
homotopy equivalences. -/
theorem isIso_relativeSingularHomologyFunctor_map {P Q : Arrow TopCat.{u}} [Mono P.hom]
    [Mono Q.hom] (φ : P ⟶ Q) (l : ContinuousMap.HomotopyEquiv P.left Q.left)
    (hl : l.toFun = φ.left.hom) (r : ContinuousMap.HomotopyEquiv P.right Q.right)
    (hr : r.toFun = φ.right.hom) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map φ) := by
  have hP : Mono ((normalizedSingularChainFunctor R).map P.hom) :=
    (HomologicalComplex.extendCokernelShortComplex_shortExact ComplexShape.embeddingDownNatToInt
      ((normalizedSingularChainFunctorNat R).map P.hom)).mono_f
  have hQ : Mono ((normalizedSingularChainFunctor R).map Q.hom) :=
    (HomologicalComplex.extendCokernelShortComplex_shortExact ComplexShape.embeddingDownNatToInt
      ((normalizedSingularChainFunctorNat R).map Q.hom)).mono_f
  have h := SingularHomology.quasiIso_cokernel_map ((normalizedSingularChainFunctor R).map P.hom)
    ((normalizedSingularChainFunctor R).map Q.hom) ((normalizedSingularChainFunctor R).map φ.left)
    ((normalizedSingularChainFunctor R).map φ.right)
    (by rw [← Functor.map_comp, ← Functor.map_comp, Arrow.w φ])
    (quasiIso_normalizedSingularChainFunctor_map R φ.left l hl)
    (quasiIso_normalizedSingularChainFunctor_map R φ.right r hr)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (h.quasiIsoAt n)

end Published2.PairHomotopy
