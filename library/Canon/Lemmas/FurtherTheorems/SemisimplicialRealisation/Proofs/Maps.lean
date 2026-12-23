import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Diagonal
import Canon.Models.SingularCohomologyAdditive

/-!
# Realisations of levelwise weak equivalences

A map of semisimplicial spaces that is a weak equivalence on the spaces of simplices gives a weak
equivalence of the realisations.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.realisationMap φ`: the map of realisations.

## Main results

* `FurtherTheorems.SemisimplicialRealisation.isWeakEquivalence_toSSet_realisationMap`.
-/

open CategoryTheory Limits Opposite HigherCat CobordismProgram.Bisimplicial SingularCohomology

noncomputable section

namespace FurtherTheorems.SemisimplicialRealisation

/-- The singular simplices of a disjoint union lie in the summands. -/
theorem isIso_sigmaDesc_toSSet {ι : Type} (X : ι → TopCat.{0}) : IsIso (sigmaDesc (A := fun i ↦
    TopCat.toSSet.obj (X i)) fun i ↦ TopCat.toSSet.map (TopCat.sigmaι X i)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n ↦ (isIso_iff_bijective _).2 ?_
  induction n using Opposite.rec with | _ n
  induction n using SimplexCategory.rec with | _ m
  have h := (sigmaSimplexEquiv X m).bijective
  rwa [funext (sigmaSimplexEquiv_apply X m)] at h

/-- A disjoint union of weak equivalences of spaces is a weak equivalence. -/
theorem isWeakEquivalence_toSSet_sigma {ι : Type} {X Y : ι → TopCat.{0}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, IsWeakEquivalence (TopCat.toSSet.map (f i))) :
    IsWeakEquivalence (TopCat.toSSet.map (X := TopCat.of (Σ i, X i)) (Y := TopCat.of (Σ i, Y i))
      (TopCat.ofHom ⟨Sigma.map id fun i ↦ f i, .sigma_map fun i ↦ (f i).hom.continuous⟩)) := by
  have hX := isIso_sigmaDesc_toSSet X
  have hY := isIso_sigmaDesc_toSSet Y
  refine (isWeakEquivalence_of_isIso (sigmaDesc (A := fun i ↦ TopCat.toSSet.obj (X i)) fun i ↦
    TopCat.toSSet.map (TopCat.sigmaι X i))).of_comp_left ?_
  exact (isWeakEquivalence_sigmaMap _ hf).comp (isWeakEquivalence_of_isIso (sigmaDesc
    (A := fun i ↦ TopCat.toSSet.obj (Y i)) fun i ↦ TopCat.toSSet.map (TopCat.sigmaι Y i)))

variable {A B : SemiSimplicialObject TopCat.{0}} (φ : A ⟶ B)

/-- The image of the simplex with some of the vertices of `a`. -/
theorem sigmaMap_along {n : SimplexCategory} {r : SemiSimplexCategory}
    (ψ : n ⟶ SemiSimplexCategory.toSimplexCategory.obj r) (a : A.obj (op r)) :
    (Sigma.map id fun i ↦ φ.app (op i.1) : Degenerate A n → Degenerate B n) (along ψ a) =
      along ψ (φ.app (op r) a) := by
  obtain ⟨q, f, ε, hf, rfl⟩ := exists_comp_eq ψ
  rw [along_comp_eq_mk f hf, along_comp_eq_mk f hf]
  exact congrArg (Sigma.mk _) (NatTrans.naturality_apply φ ε.op a)

/-- The map of simplices with degeneracies that a map of semisimplicial spaces gives. -/
def degeneraciesHom : withDegeneracies A ⟶ withDegeneracies B where
  app _ := TopCat.ofHom ⟨Sigma.map id fun i ↦ φ.app (op i.1),
    .sigma_map fun i ↦ (φ.app (op i.1)).hom.continuous⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun x ↦
    sigmaMap_along φ (α.unop ≫ x.1.2.1) x.2

/-- The map of realisations that a map of semisimplicial spaces gives. -/
abbrev realisationMap : realisation A ⟶ realisation B :=
  (SimplexCategory.realizationBifunctor.{0} SemiSimplexCategory.toSimplexCategory ⋙
    coendFunctor SemiSimplexCategory TopCat.{0}).map φ

/-- The image of the class of a point of a simplex. -/
theorem realisationMap_point {r : SemiSimplexCategory} (a : A.obj (op r))
    (u : stdSimplex ℝ (Fin (r.len + 1))) :
    realisationMap φ (point a u) = point (φ.app (op r) a) u :=
  ConcreteCategory.congr_hom (coend.ι_map ((SimplexCategory.realizationBifunctor.{0}
    SemiSimplexCategory.toSimplexCategory).map φ) r) (a, ULift.up u)

/-- **Realisations of levelwise weak equivalences** are weak equivalences. -/
theorem isWeakEquivalence_toSSet_realisationMap
    (h : ∀ r, IsWeakEquivalence (TopCat.toSSet.map (φ.app r))) :
    IsWeakEquivalence (TopCat.toSSet.map (realisationMap φ)) := by
  have h₁ : IsWeakEquivalence (diag.map (Functor.whiskerRight (degeneraciesHom φ) TopCat.toSSet)) :=
    isWeakEquivalence_diag_map _ fun n ↦ isWeakEquivalence_toSSet_sigma
      (fun i : Σ q, {f : n.unop ⟶ SemiSimplexCategory.toSimplexCategory.obj q // Epi f} ↦
        φ.app (op i.1)) fun i ↦ h _
  refine (isWeakEquivalence_evaluation A).of_comp_left ?_
  have h₂ : evaluation A ≫ TopCat.toSSet.map (realisationMap φ) =
      diag.map (Functor.whiskerRight (degeneraciesHom φ) TopCat.toSSet) ≫ evaluation B := by
    ext L τ
    refine (TopCat.toSSetObjEquiv (realisation B) L).injective (ContinuousMap.ext fun t ↦ ?_)
    exact realisationMap_point φ _ _
  exact h₂ ▸ h₁.comp (isWeakEquivalence_evaluation B)

end FurtherTheorems.SemisimplicialRealisation
