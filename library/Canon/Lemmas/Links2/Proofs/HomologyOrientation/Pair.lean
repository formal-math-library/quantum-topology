import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Lemmas.HomologyOrientation.Positive
import Canon.Lemmas.Links2.Proofs.HomologyOrientation.Graded

/-!
# Homology orientations of a pair

`Canon.PairHomologyOrientation X Y` orients the sum of the real homology groups of the pair
`(X, Y)` with forms in the numbers below its dimension, `AlgebraicTopology.HomologyOrientation X Y`
with forms in the pairs of a degree and a place.  The relative homology groups of the two are
isomorphic by the map that keeps the chains, and for a pair whose total real homology is finite
dimensional the two types are in bijection.  Corresponding orientations are determined by the same
graded bases, listed by increasing degree.

## Main definitions

* `Published2.Links.HomologyOrientation.pairChainIso`: the real chains of a pair.
* `Published2.Links.HomologyOrientation.pairHomologyEquiv`: its real homology in one degree.
* `Published2.Links.HomologyOrientation.pairOrientationEquiv`: its homology orientations.

## Main results

* `Published2.Links.HomologyOrientation.pairChainIso_simplexChain`: simplices are kept.
* `Published2.Links.HomologyOrientation.isPairPositive_pairOrientationEquiv_iff`: the graded bases
  that determine an orientation agree.
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits DirectSum Module

noncomputable section

namespace Published2.Links.HomologyOrientation

variable (X : Type) [TopologicalSpace X] (Y : Set X)

/-- The isomorphism of the two complexes of singular chains commutes with continuous maps. -/
theorem map_otherComplexIso {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (f : TopCat.of P ⟶ TopCat.of Q) :
    ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map f ≫
        (otherComplexIso ℝ Q).hom =
      (otherComplexIso ℝ P).hom ≫ ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).map f :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).map
    (ULift.moduleEquiv.{0} (R := ℝ) (M := ℝ)).symm.toModuleIso.hom).naturality f

/-- The real singular chains of a space are those of its subset of all points. -/
def univChainIso : Canon.singularChainsOver ℝ X ≅ singularChainComplexB ℝ (Set.univ : Set X) :=
  otherComplexIso ℝ X ≪≫ ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
    (ModuleCat.of ℝ (ULift.{0} ℝ))).mapIso (TopCat.isoOfHomeo (Homeomorph.Set.univ X).symm)

/-- The real singular chains of a pair are the same in both parts of the library. -/
def pairChainIso :
    Canon.pairChains X Y ≅ relativeChainComplex ℝ (Set.univ : Set X) Y (Set.subset_univ Y) :=
  cokernel.mapIso _ _ (otherComplexIso ℝ Y) (univChainIso X) (by
    rw [univChainIso, Iso.trans_hom, ← Category.assoc, map_otherComplexIso, Category.assoc]
    refine congrArg _ ?_
    exact (Functor.map_comp _ _ _).symm)

/-- The isomorphism keeps the singular simplices: the class of a simplex modulo the chains of the
subset goes to the class of the same simplex. -/
theorem pairChainIso_simplexChain {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((pairChainIso X Y).hom.f n).hom (((cokernel.π (((singularChainComplexFunctor
      (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map (TopCat.ofHom
        ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of Y ⟶ TopCat.of X))).f n).hom
          (Canon.simplexChain ℝ σ)) =
      ((toRelativeChainComplex ℝ (Set.univ : Set X) Y (Set.subset_univ Y)).f n).hom
        (singularChainComplexB.ofSimplex ℝ n
          ⟨fun t => ⟨σ t, Set.mem_univ _⟩, σ.continuous.subtype_mk _⟩) := by
  have h : cokernel.π (((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ)).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of Y ⟶ TopCat.of X)) ≫ (pairChainIso X Y).hom = (univChainIso X).hom ≫
      toRelativeChainComplex ℝ (Set.univ : Set X) Y (Set.subset_univ Y) :=
    cokernel.π_desc _ _ _
  refine (congrArg (fun φ => (φ.f n).hom (Canon.simplexChain ℝ σ)) h).trans
    (congrArg ((toRelativeChainComplex ℝ (Set.univ : Set X) Y (Set.subset_univ Y)).f n).hom ?_)
  refine (congrArg (((singularChainMap ℝ _).f n).hom) (otherComplexIso_simplexChain ℝ σ)).trans ?_
  exact singularChainComplexB.map_ofSimplex ℝ _ σ

/-- The real homology of a pair in one degree: the class of a relative cycle goes to the class of
the same chain. -/
def pairHomologyEquiv (n : ℕ) : (Canon.pairChains X Y).homology n ≃ₗ[ℝ]
    relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (pairChainIso X Y)).toLinearEquiv

/-- The homology orientations of a pair whose total real homology is finite dimensional are the same
in both parts of the library. -/
def pairOrientationEquiv [FiniteDimensional ℝ (Canon.PairRealHomology X Y)] :
    Canon.PairHomologyOrientation X Y ≃ HomologyOrientation X Y :=
  gradedEquiv (pairHomologyEquiv X Y)

/-- The bijection respects the passage to the opposite homology orientation. -/
theorem pairOrientationEquiv_neg [FiniteDimensional ℝ (Canon.PairRealHomology X Y)]
    (η : Canon.PairHomologyOrientation X Y) :
    pairOrientationEquiv X Y (-η) = -pairOrientationEquiv X Y η :=
  gradedEquiv_neg _ η

variable {X Y}

/-- A graded basis of the real homology of a pair determines a homology orientation in the official
sense exactly when its vectors, listed by increasing degree, form a basis with that orientation. -/
theorem isPairPositive_pairOrientationEquiv_iff
    [FiniteDimensional ℝ (Canon.PairRealHomology X Y)] (η : Canon.PairHomologyOrientation X Y)
    (b : Basis (Fin (finrank ℝ (Canon.PairRealHomology X Y))) ℝ (Canon.PairRealHomology X Y))
    {k : ℕ → ℕ} (g : ∀ i, Basis (Fin (k i)) ℝ ((Canon.pairChains X Y).homology i))
    (ε : (Σ i, Fin (k i)) ≃ Fin (finrank ℝ (Canon.PairRealHomology X Y)))
    (hε : ∀ i j, (ε ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, k l + j)
    (hb : ∀ i j, b (ε ⟨i, j⟩) =
      DirectSum.of (fun n => ((Canon.pairChains X Y).homology n : Type)) i (g i j)) :
    (pairOrientationEquiv X Y η).IsPairPositive
        (fun i => (g i).map (pairHomologyEquiv X Y i)) ↔ b.orientation = η := by
  classical
  have hk : ∀ i, k i = finrank ℝ ((Canon.pairChains X Y).homology i) := fun i => by
    rw [Module.finrank_eq_card_basis (g i), Fintype.card_fin]
  have hk' : ∀ i, k i =
      finrank ℝ (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) := fun i =>
    (hk i).trans (pairHomologyEquiv X Y i).finrank_eq
  let _ : Fintype (Σ i, Fin (finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))) :=
    Fintype.ofEquiv _ (ε.symm.trans (Equiv.sigmaCongrRight fun i => finCongr (hk' i)))
  have key : (pairOrientationEquiv X Y b.orientation).IsPairPositive
      (fun i => (g i).map (pairHomologyEquiv X Y i)) := by
    refine ⟨hk', inferInstance, ?_⟩
    refine (gradedEquiv_orientation (pairHomologyEquiv X Y) b _ hk' fun i j => ?_).symm
    refine Eq.trans (congrArg b (Fin.ext ?_)) ((hb i j).trans (congrArg _ ?_))
    · rw [val_listing, hε]
      simp only [hk]
      rfl
    · exact ((pairHomologyEquiv X Y i).symm_apply_apply (g i j)).symm
  exact ⟨fun h => (pairOrientationEquiv X Y).injective (key.unique h), fun h => h ▸ key⟩

end Published2.Links.HomologyOrientation
