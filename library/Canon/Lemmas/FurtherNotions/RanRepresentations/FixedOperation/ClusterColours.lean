import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.FurtherNotions.RanRepresentations.DisjointSubsets
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Elements
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.OverRan

/-!
# The disjoint locus over the identity of a Hecke colour

Over the identity operation of a Hecke colour with several clusters the tuples over the operations
are those of the disjoint locus in a power of the curve, and their incidences are the points in the
graphs of their sets of entries.

## Main definitions and results

* `FurtherNotions.clusterIncidence X I`: the incidences, pulled back from the Ran space by
  `FurtherNotions.isPullback_clusterIncidenceRan`.
* `FurtherNotions.clusterTuplesAt X I`: the disjoint locus presents the tuples over the identity.
* `FurtherNotions.clusterOverRan X I`: the sets of entries of these tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory LanglandsTheory.RanTuples

noncomputable section

namespace FurtherNotions

variable {m : ℕ} (I : ClusterSet.{u} m)

/-- The identity operation of the Hecke colour with the labels and clusters of a set. -/
abbrev ClusterSet.identity : FactorisationOperation.{u + 1} :=
  InfinityCat.Operation.identity (π := FactorisationOperad.toFinPtd) I.colour (0 : Fin 1)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples with disjoint clusters, with a point in the union of their graphs. -/
def disjointMarked : Subfunctor (FunctorToTypes.prod (disjointMarks X I).toFunctor
    (marks (Prestack.algebraPoints X) PUnit.{u + 1})) where
  obj S := {p | ClassicalLanglands.LiesInGraphs
    (fun i => (p.1.1 i : (specOver.obj S).unop ⟶ X).left) (𝟙 (specOver.obj S).unop.left)
    (p.2 PUnit.unit : (specOver.obj S).unop ⟶ X).left}
  map {S S'} f p hp t := by
    obtain ⟨i, hi⟩ := hp.restrict (specOver.map f).unop.left t
    exact ⟨i, hi⟩

/-- The tuple. -/
abbrev disjointMarkedTuple : (disjointMarked I X).toFunctor ⟶ (disjointMarks X I).toFunctor :=
  (disjointMarked I X).ι ≫ FunctorToTypes.prod.fst

/-- The set of entries of a tuple with a point in its graphs, with this point. -/
def disjointMarkedRange : (disjointMarked I X).toFunctor ⟶ (markedInGraphs X).toFunctor where
  app S := ↾fun p => ⟨((rangeMarks X (Labels I.last)).app S p.1.1.1, p.1.2), fun t => by
    obtain ⟨i, hi⟩ := p.2 t
    exact ⟨⟨_, Set.mem_range_self i⟩, hi⟩⟩
  naturality S S' f := by
    ext p
    exact Subtype.ext (Prod.ext (Subtype.ext
      (Set.range_comp ((Prestack.algebraPoints X).map f) _)) rfl)

/-- Such a point is a tuple and its entries with a mark in their graphs. -/
theorem isPullback_disjointMarkedRange :
    IsPullback (disjointMarkedRange I X) (disjointMarkedTuple I X)
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)
      ((disjointMarks X I).ι ≫ rangeMarks X (Labels I.last)) := by
  refine IsPullback.of_forall_isPullback_app fun S => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p x h => ?_⟩
  · exact Subtype.ext (Prod.ext h₂ (congrArg (fun r => r.1.2) h₁))
  · refine ⟨⟨(x, p.1.2), fun t => ?_⟩, Subtype.ext (Prod.ext h.symm rfl), rfl⟩
    obtain ⟨⟨a, ha⟩, hy⟩ := p.2 t
    have ha' : a ∈ Set.range x.1 := (congrArg Subtype.val h).le ha
    obtain ⟨i, rfl⟩ := ha'
    exact ⟨i, hy⟩

/-- The incidences over the disjoint locus. -/
def clusterIncidence : Over (clusterTuples X I).points :=
  Over.mk (Prestack.Hom.points ((functorDeRham k).map (disjointMarkedTuple I X)))

/-- **They are pulled back from the Ran space.** -/
theorem isPullback_clusterIncidenceRan :
    IsPullback (Prestack.Hom.points ((functorDeRham k).map (disjointMarkedRange I X)))
      (clusterIncidence I X).hom (ranIncidence X).hom
      (Prestack.Hom.points (clusterTuples.toDisjoint X I ≫ disjointRan.union X m)) := by
  have h := Prestack.isPullback_functorDeRham (isPullback_disjointMarkedRange I X)
  rw [← disjointMarks.entries_union, (functorDeRham k).map_comp] at h
  exact h

/-- The tuples with disjoint clusters as tuples over the identity. -/
def tupleElements :
    (disjointMarks X I).toFunctor.Elements ⥤ (operationTupleFunctor X).Elements where
  obj e := ⟨(I.identity, e.1), ⟨⟨fun i => e.2.1 ⟨i⟩, fun i j h => e.2.2 ⟨i⟩ ⟨j⟩ h⟩⟩⟩
  map f := ⟨(𝟙 _, f.1), congrArg ULift.up (Subtype.ext (funext fun i =>
    congrFun (congrArg Subtype.val f.2) ⟨i⟩))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

theorem tupleElements_π :
    tupleElements I X ⋙ CategoryOfElements.π (operationTupleFunctor X) =
      CategoryOfElements.π (disjointMarks X I).toFunctor ⋙ withOperation I.identity :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The incidences as tuples over the identity with a further point. -/
def pairElements :
    (disjointMarked I X).toFunctor.Elements ⥤ (operationPairFunctor X).Elements where
  obj e := ⟨(I.identity, e.1), ⟨(⟨fun i => e.2.1.1.1 ⟨i⟩, fun i j h => e.2.1.1.2 ⟨i⟩ ⟨j⟩ h⟩,
    e.2.1.2 PUnit.unit)⟩⟩
  map f := ⟨(𝟙 _, f.1), congrArg ULift.up (Prod.ext
    (Subtype.ext (funext fun i => congrFun (congrArg (fun z => z.1.1.1) f.2) ⟨i⟩))
    (congrArg (fun z => z.1.2 PUnit.unit) f.2))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- The incidences as incidences over the identity. -/
def incidenceElements :
    (disjointMarked I X).toFunctor.Elements ⥤ (operationIncidenceProperty X).FullSubcategory :=
  (operationIncidenceProperty X).lift (pairElements I X) fun e =>
    ⟨rfl, fun t => let ⟨i, hi⟩ := e.2.2 t; ⟨i.down, hi⟩⟩

theorem incidenceElements_π :
    incidenceElements I X ⋙ (operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X) =
      CategoryOfElements.π (disjointMarked I X).toFunctor ⋙ withOperation I.identity :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The chains of tuples over the identity are those of the disjoint locus. -/
theorem isPullback_tupleElements :
    IsPullback (nerveMap (tupleElements I X))
      (nerveMap (CategoryOfElements.π (disjointMarks X I).toFunctor))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))
      (nerveMap (withOperation I.identity)) := by
  refine isPullback_nerveMap (tupleElements_π I X) (withOperation_obj_injective _) ?_ ?_ ?_
  · rintro ⟨R, x⟩ ⟨R', x'⟩ h
    obtain rfl : R = R' := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk R) (Subtype.ext (funext fun i =>
      congrFun (congrArg (fun z => z.down.1) h') i.down))
  · rintro ⟨⟨ρ, R⟩, x⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ = I.identity ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, ⟨fun i => x.down.1 i.down, fun i j h => x.down.2 i.down j.down h⟩⟩, rfl⟩
  · intro a b g f h
    refine ⟨⟨g, Subtype.ext (funext fun i => ?_)⟩, rfl⟩
    have h' : f.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact congrFun (congrArg (fun z => z.down.1)
      ((congrArg (fun q => (operationTupleFunctor X).map q _) h').symm.trans f.2)) i.down

/-- The chains of incidences over the identity are those of the disjoint locus. -/
theorem isPullback_incidenceElements :
    IsPullback (nerveMap (incidenceElements I X))
      (nerveMap (CategoryOfElements.π (disjointMarked I X).toFunctor))
      (nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X))) (nerveMap (withOperation I.identity)) := by
  refine isPullback_nerveMap (incidenceElements_π I X) (withOperation_obj_injective _) ?_ ?_ ?_
  · rintro ⟨R, x⟩ ⟨R', x'⟩ h
    obtain rfl : R = R' := congrArg (fun e => e.1.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj
      (congrArg (fun e : (operationIncidenceProperty X).FullSubcategory => e.obj) h)).2
    exact congrArg (Sigma.mk R) (Subtype.ext (Prod.ext
      (Subtype.ext (funext fun i => congrFun (congrArg (fun z => z.down.1.1) h') i.down))
      (funext fun _ => congrArg (fun z => z.down.2) h')))
  · rintro ⟨⟨⟨ρ, R⟩, x⟩, hx⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ = I.identity ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, ⟨(⟨fun i => x.down.1.1 i.down, fun i j h => x.down.1.2 i.down j.down h⟩,
      fun _ => x.down.2), fun t => let ⟨i, hi⟩ := hx.2 t; ⟨⟨i⟩, hi⟩⟩⟩, rfl⟩
  · intro a b g f h
    refine ⟨⟨g, Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun _ => ?_))⟩,
      rfl⟩
    all_goals
      have h' : f.hom.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
      have e := (congrArg (fun q => (operationPairFunctor X).map q _) h').symm.trans f.hom.2
    · exact congrFun (congrArg (fun z => z.down.1.1) e) i.down
    · exact congrArg (fun z => z.down.2) e

/-- The incidences lie over their tuples. -/
private theorem elementsAt_incidence_comm :
    elementsAt (incidenceElements_π I X) ≫ (operationIncidence X).hom =
      (clusterIncidence I X).hom ≫ elementsAt (tupleElements_π I X) := by
  have e : incidenceElements I X ⋙ (operationIncidenceProperty X).ι ⋙
        NatTrans.mapElements (operationPairTuple X) =
      CategoryOfElements.map (disjointMarkedTuple I X) ⋙ tupleElements I X :=
    elementsFunctor_ext (fun _ => rfl) rfl
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _))).symm
    exact (congrArg (· ≫ atOperation I.identity) (Prestack.Hom.points_proj
      ((functorDeRham k).map (disjointMarkedTuple I X))).symm).trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _))).symm
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg nerveMap e))

/-- **The disjoint locus presents the tuples over the identity** of a Hecke colour. -/
def clusterTuplesAt : TuplesAt X I.identity where
  tuples := clusterTuples X I
  incidence := clusterIncidence I X
  toTuples := elementsAt (tupleElements_π I X)
  toIncidence := elementsAt (incidenceElements_π I X)
  isPullback_toTuples := isPullback_elementsAt _ (isPullback_tupleElements I X)
  isPullback_toIncidence := by
    have key : ∀ {a b} (_ : a = ((functorDeRham k).obj (disjointMarked I X).toFunctor).proj)
        (_ : b = pullback.fst (reducedChains (k := k)) (nerveMap _)),
          IsPullback (elementsAt (incidenceElements_π I X)) a b (atOperation I.identity) := by
      rintro _ _ rfl rfl
      exact isPullback_elementsAt _ (isPullback_incidenceElements I X)
    exact IsPullback.of_bot (key (Prestack.Hom.points_proj _) (pullback.lift_fst _ _ _))
      (elementsAt_incidence_comm I X) (isPullback_elementsAt _ (isPullback_tupleElements I X))

/-- The point of the curve of an incidence. -/
private theorem disjointMarkedRange_point :
    Prestack.Hom.points ((functorDeRham k).map (disjointMarkedRange I X)) ≫
        (ranIncidencePoint X).left ≫ LanglandsTheory.ModuleLabels.curvePoints X =
      elementsAt (incidenceElements_π I X) ≫ LanglandsSpectral.incidencePoints X := by
  let β : (disjointMarked I X).toFunctor ⟶ Prestack.algebraPoints X :=
    { app _ := ↾fun p => p.1.2 PUnit.unit }
  have e : CategoryOfElements.map β = incidenceElements I X ⋙ (operationIncidenceProperty X).ι ⋙
      LanglandsSpectral.pairPointFunctor X :=
    elementsFunctor_ext (fun _ => rfl) rfl
  refine Eq.trans (b := (DerivedGeometry.fibreProduct _ _).ι ≫ CartesianMonoidalCategory.fst _ _ ≫
    nerveMap (CategoryOfElements.map β)) rfl ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap
    ((operationIncidenceProperty X).ι ⋙ LanglandsSpectral.pairPointFunctor X))
      (pullback.lift_snd _ _ _))).symm
  exact (congrArg (fun f => (DerivedGeometry.fibreProduct _ _).ι ≫
    CartesianMonoidalCategory.fst _ _ ≫ nerveMap f) e)

/-- **The sets of entries** of the tuples over the identity of a Hecke colour. -/
def clusterOverRan : (clusterTuplesAt I X).OverRan where
  toRan := clusterTuples.toDisjoint X I ≫ disjointRan.union X m
  toRanIncidence := Prestack.Hom.points ((functorDeRham k).map (disjointMarkedRange I X))
  isPullback_toRanIncidence := isPullback_clusterIncidenceRan I X
  toRanIncidence_point := disjointMarkedRange_point I X

end FurtherNotions

end
