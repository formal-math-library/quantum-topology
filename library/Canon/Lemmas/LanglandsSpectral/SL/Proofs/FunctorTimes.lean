import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanTimes
import Canon.Lemmas.LanglandsSpectral.SL.Ran.Enlargements

/-!
# Marked contractibility of the Ran space over any base

The de Rham prestack of a product of functors of points is the product of the de Rham prestacks.
So contractibility of the Ran space over any base says that for every prestack `W` and functor
of points `F` pullback along the projection `W × (F × Ran X)_dR ⟶ W × F_dR` is fully faithful,
and then so is pullback from marks to finite subsets with marks in them, over `W`.

## Main results

* `LanglandsSpectral.isPullback_functorDeRham_prod`,
  `LanglandsSpectral.exists_iso_functorDeRham_prod`
* `LanglandsSpectral.full_and_faithful_sheafPullback_prodMap_markedSubsets`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints
open AlgebraicGeometry (IsSeparated LocallyOfFiniteType QuasiCompact GeometricallyConnected)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u}

section

variable [CommRing k]

/-- The de Rham prestack of a product of functors of points is the fibre product of theirs over
animated algebras. -/
theorem isPullback_functorDeRham_prod (F G : CommAlgCat.{u} k ⥤ Type u) :
    IsPullback (Hom.points ((functorDeRham k).map (FunctorToTypes.prod.fst (F := F) (G := G))))
      (Hom.points ((functorDeRham k).map (FunctorToTypes.prod.snd (F := F) (G := G))))
      ((functorDeRham k).obj F).proj ((functorDeRham k).obj G).proj := by
  let K : CommAlgCat.{u} k ⥤ Type u := (Functor.const _).obj PUnit.{u + 1}
  have ht : IsTerminal K := Functor.isTerminalConst _ Types.isTerminalPUnit
  have sq : IsPullback (FunctorToTypes.prod.fst (F := F) (G := G))
      (FunctorToTypes.prod.snd (F := F) (G := G)) (ht.from F) (ht.from G) :=
    IsPullback.of_is_product' (FunctorToTypes.binaryProductLimit F G) ht
  have : IsIso (nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ K))) :=
    ⟨nerveMap ({ obj R := ⟨R, PUnit.unit⟩, map f := ⟨f, rfl⟩ } :
      RedAlg k ⥤ ((reducedAlgebras k).ι ⋙ K).Elements), rfl, rfl⟩
  have : IsIso ((functorDeRham k).obj K).proj :=
    (ReducedPoints.isPullback_functorDeRhamToReduced K).isIso_snd_of_isIso
  exact
    (isPullback_functorDeRham sq).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso ((functorDeRham k).obj K).proj) (by simp) (by simp)
      (by simp) (by simp)

/-- The de Rham prestack of a product of functors of points is the product of theirs. -/
theorem exists_iso_functorDeRham_prod (F G : CommAlgCat.{u} k ⥤ Type u) :
    ∃ c : (functorDeRham k).obj (FunctorToTypes.prod F G) ⟶
        Prestack.prod ((functorDeRham k).obj F) ((functorDeRham k).obj G), IsIso c ∧
      c ≫ Prestack.prod.fst _ _ = (functorDeRham k).map FunctorToTypes.prod.fst ∧
      c ≫ Prestack.prod.snd _ _ = (functorDeRham k).map FunctorToTypes.prod.snd := by
  have h₁ := isPullback_functorDeRham_prod F G
  let c := Prestack.prod.lift ((functorDeRham k).map (FunctorToTypes.prod.fst (F := F) (G := G)))
    ((functorDeRham k).map (FunctorToTypes.prod.snd (F := F) (G := G)))
  refine ⟨c, ?_, Prestack.prod.lift_fst _ _, Prestack.prod.lift_snd _ _⟩
  have h₂ : IsPullback
      (Hom.points (Prestack.prod.fst ((functorDeRham k).obj F) ((functorDeRham k).obj G)))
      (Hom.points (Prestack.prod.snd ((functorDeRham k).obj F) ((functorDeRham k).obj G)))
      ((functorDeRham k).obj F).proj ((functorDeRham k).obj G).proj :=
    IsPullback.of_hasPullback _ _
  have hc : Hom.points c = (h₁.isoIsPullback _ _ h₂).hom := by
    refine h₂.hom_ext ?_ ?_
    · rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (Prestack.prod.lift_fst
        ((functorDeRham k).map (FunctorToTypes.prod.fst (F := F) (G := G))) _)
    · rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (Prestack.prod.lift_snd
        _ ((functorDeRham k).map (FunctorToTypes.prod.snd (F := F) (G := G))))
  have : IsIso ((Over.forget _).map c.hom) := (congrArg IsIso hc).mpr (Iso.isIso_hom _)
  have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map c) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι _) c

end

variable [Field k] [CharZero k]
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [GeometricallyConnected X.hom] (W : Prestack k)

/-- Forgetting a finite subset over any base: pullback along `W × (F × Ran X)_dR ⟶ W × F_dR` is
fully faithful. -/
theorem full_and_faithful_sheafPullback_prodMap_fst (F : CommAlgCat.{u} k ⥤ Type u) :
    (sheafPullback (Prestack.prod.map (𝟙 W) ((functorDeRham k).map
        (FunctorToTypes.prod.fst (F := F) (G := finiteSubsets (algebraPoints X)))))).Full ∧
      (sheafPullback (Prestack.prod.map (𝟙 W) ((functorDeRham k).map
        (FunctorToTypes.prod.fst (F := F) (G := finiteSubsets (algebraPoints X)))))).Faithful := by
  let R : Prestack k := (functorDeRham k).obj (finiteSubsets (algebraPoints X))
  let A := (functorDeRham k).obj F
  obtain ⟨c, _, hc₁, hc₂⟩ := exists_iso_functorDeRham_prod F (finiteSubsets (algebraPoints X))
  let D := (functorDeRham k).obj (FunctorToTypes.prod F (finiteSubsets (algebraPoints X)))
  let p := Prestack.prod.map (𝟙 W) ((functorDeRham k).map
    (FunctorToTypes.prod.fst (F := F) (G := finiteSubsets (algebraPoints X))))
  let e : Prestack.prod W D ⟶ Prestack.prod (Prestack.prod W A) R :=
    Prestack.prod.lift p (Prestack.prod.snd W D ≫ c ≫ Prestack.prod.snd A R)
  let e' : Prestack.prod (Prestack.prod W A) R ⟶ Prestack.prod W D :=
    Prestack.prod.lift (Prestack.prod.fst _ R ≫ Prestack.prod.fst W A)
      (Prestack.prod.lift (Prestack.prod.fst _ R ≫ Prestack.prod.snd W A)
        (Prestack.prod.snd _ R) ≫ inv c)
  have hp₁ : p ≫ Prestack.prod.fst W A = Prestack.prod.fst W D :=
    (Prestack.prod.map_fst _ _).trans (Category.comp_id _)
  have hp₂ : p ≫ Prestack.prod.snd W A = Prestack.prod.snd W D ≫ c ≫ Prestack.prod.fst A R :=
    (Prestack.prod.map_snd _ _).trans (congrArg (Prestack.prod.snd W D ≫ ·) hc₁.symm)
  have he : IsIso e := by
    refine ⟨e', Prestack.prod.hom_ext ?_ ?_, Prestack.prod.hom_ext (Prestack.prod.hom_ext ?_ ?_) ?_⟩
    · simp only [e, e', Category.assoc, Category.id_comp, Prestack.prod.lift_fst,
        reassoc_of% @Prestack.prod.lift_fst, hp₁]
    · rw [Category.assoc, Prestack.prod.lift_snd, ← Category.assoc, IsIso.comp_inv_eq,
        Category.id_comp]
      refine Prestack.prod.hom_ext ?_ ?_
      · simp only [e, Category.assoc, Prestack.prod.lift_fst,
          reassoc_of% @Prestack.prod.lift_fst, hp₂]
      · simp only [e, Category.assoc, Prestack.prod.lift_snd]
    · simp only [e, e', Category.assoc, Category.id_comp, Prestack.prod.lift_fst, hp₁]
    · simp only [e, e', Category.assoc, Category.id_comp, Prestack.prod.lift_fst, hp₂,
        reassoc_of% @Prestack.prod.lift_snd, IsIso.inv_hom_id_assoc]
    · simp only [e, e', Category.assoc, Category.id_comp, Prestack.prod.lift_snd,
        reassoc_of% @Prestack.prod.lift_snd, IsIso.inv_hom_id_assoc]
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X (Prestack.prod W A)
  have : (sheafPullback (Prestack.prod.fst (Prestack.prod W A) R)).Full := hfull
  have : (sheafPullback (Prestack.prod.fst (Prestack.prod W A) R)).Faithful := hfaith
  have hp : e ≫ Prestack.prod.fst (Prestack.prod W A) R = p := Prestack.prod.lift_fst _ _
  have : (sheafPullback e).IsEquivalence :=
    (Cat.equivOfIso (qcohHo.mapIso (asIso e.op))).isEquivalence_functor
  change (sheafPullback p).Full ∧ (sheafPullback p).Faithful
  rw [← hp, sheafPullback_comp]
  exact ⟨Functor.Full.comp _ _, Functor.Faithful.comp _ _⟩

/-- **Marked contractibility over any base**: pullback from the tuples of marks to the finite
subsets with marks in them, times a prestack, is fully faithful. -/
theorem full_and_faithful_sheafPullback_prodMap_markedSubsets {ι : Type u} [Finite ι]
    (Z : Subfunctor (FunctorToTypes.prod (finiteSubsets (algebraPoints X))
      (marks (algebraPoints X) ι)))
    (hmem : ∀ (S : CommAlgCat.{u} k)
      (p : (FunctorToTypes.prod (finiteSubsets (algebraPoints X))
        (marks (algebraPoints X) ι)).obj S),
      Set.range p.2 ⊆ p.1.1 → p ∈ Z.obj S)
    (hmono : ∀ (S : CommAlgCat.{u} k)
      (p p' : (FunctorToTypes.prod (finiteSubsets (algebraPoints X))
        (marks (algebraPoints X) ι)).obj S),
      p.1.1 ⊆ p'.1.1 → p.2 = p'.2 → p ∈ Z.obj S → p' ∈ Z.obj S) :
    (sheafPullback (Prestack.prod.map (𝟙 W)
        ((functorDeRham k).map (Z.ι ≫ FunctorToTypes.prod.snd)))).Full ∧
      (sheafPullback (Prestack.prod.map (𝟙 W)
        ((functorDeRham k).map (Z.ι ≫ FunctorToTypes.prod.snd)))).Faithful :=
  full_and_faithful_markedSubsets Z hmem hmono
    ((timesDeRham W).op ⋙ qcohHo)
    (full_and_faithful_sheafPullback_prodMap_fst X W)

end LanglandsSpectral

end
