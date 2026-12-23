import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Weak equivalences and chains

A weak equivalence of simplicial sets is a homotopy equivalence on chains, with any coefficients.
The maps from `X` to the simplicial set of the morphisms `R ⟶ Nₙ` are the maps to `N` from the
copies of `R` indexed by the simplices of `X`, with the same homotopies, and these simplicial sets
are Kan complexes; so the copies of `R` indexed by weakly equivalent simplicial sets have the same
homotopy classes of maps to every `N`.

## Main results

* `HigherCat.IsWeakEquivalence.exists_homotopyEquiv_chainComplex`: a weak equivalence is a homotopy
  equivalence on chains.
* `HigherCat.IsWeakEquivalence.quasiIso_chainComplexMap`: it is a quasi-isomorphism.
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

noncomputable section

universe w u

namespace HigherCat

variable {C : Type u} [Category.{w} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

/-- The simplicial set of the morphisms from `R` to a simplicial object. -/
abbrev morphismsFrom : SimplicialObject C ⥤ SSet.{w} :=
  (SimplicialObject.whiskering _ _).obj (coyoneda.obj (op R))

/-- The copies of `R` indexed by the simplices of a simplicial set. -/
abbrev copies : SSet.{w} ⥤ SimplicialObject C :=
  (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)

/-- A map out of the copies of `R` is given by a morphism from `R` for each simplex. -/
def copiesAdj : copies R ⊣ morphismsFrom R := (sigmaConstAdj R).whiskerRight SimplexCategoryᵒᵖ

instance (N : SimplicialObject C) : SSet.KanComplex ((morphismsFrom R).obj N) :=
  DerivedGeometry.kanComplex_simplicialAddCommGrp (N ⋙ preadditiveCoyoneda.obj (op R))

variable {R} in
/-- Homotopic maps to a simplicial set of morphisms from `R` are homotopic on chains. -/
def chainHomotopy {X : SSet.{w}} {N : SimplicialObject C} {φ ψ : X ⟶ (morphismsFrom R).obj N}
    (H : SSet.Homotopy φ ψ) :
    Homotopy ((alternatingFaceMapComplex C).map (((copiesAdj R).homEquiv X N).symm φ))
      ((alternatingFaceMapComplex C).map (((copiesAdj R).homEquiv X N).symm ψ)) :=
  ((H.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj R)).postcomp
    ((copiesAdj R).counit.app N)).toChainHomotopy

/-- **A weak equivalence is a homotopy equivalence on chains**, with any coefficients. -/
theorem IsWeakEquivalence.exists_homotopyEquiv_chainComplex {X Y : SSet.{w}} {f : X ⟶ Y}
    (hf : IsWeakEquivalence f) :
    ∃ e : HomotopyEquiv (X.chainComplex R) (Y.chainComplex R),
      e.hom = SSet.chainComplexMap f R := by
  obtain ⟨c, hc⟩ := (hf ((morphismsFrom R).obj ((copies R).obj X))).2
    (HomotopyClass.mk ((copiesAdj R).unit.app X))
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hc
  have h : HomotopyClass.mk (g ≫ (morphismsFrom R).map ((copies R).map f)) =
      HomotopyClass.mk ((copiesAdj R).unit.app Y) := (hf _).1 <|
    (HomotopyClass.mk_comp_congr_left hc ((morphismsFrom R).map ((copies R).map f))).trans
      (congrArg HomotopyClass.mk ((copiesAdj R).unit.naturality f).symm)
  obtain ⟨K⟩ := nonempty_homotopy_of_mk_eq h
  let F := alternatingFaceMapComplex C
  have hF (Z : SSet.{w}) :
      F.map (((copiesAdj R).homEquiv Z _).symm ((copiesAdj R).unit.app Z)) = 𝟙 _ :=
    (congrArg F.map (Adjunction.homEquiv_symm_unit _ Z)).trans (F.map_id _)
  refine ⟨⟨SSet.chainComplexMap f R, F.map (((copiesAdj R).homEquiv _ _).symm g),
    .trans (.ofEq ?_) ((chainHomotopy H).trans (.ofEq (hF X))),
    .trans (.ofEq ?_) ((chainHomotopy K).trans (.ofEq (hF Y)))⟩, rfl⟩
  · rw [Adjunction.homEquiv_naturality_left_symm, F.map_comp]
    rfl
  · rw [Adjunction.homEquiv_naturality_right_symm, F.map_comp]
    rfl

/-- A weak equivalence is a quasi-isomorphism on chains, with any coefficients. -/
theorem IsWeakEquivalence.quasiIso_chainComplexMap [CategoryWithHomology C] {X Y : SSet.{w}}
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) : QuasiIso (SSet.chainComplexMap f R) := by
  obtain ⟨e, he⟩ := hf.exists_homotopyEquiv_chainComplex R
  exact he ▸ inferInstance

end HigherCat

end
