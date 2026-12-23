import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Chains
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportLifts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelledTuples

/-!
# Tuples and supports over an operation whose labels form one cluster

Over an operation whose output has its labels in one cluster the tuples are the points of
`(X^ι)_dR`, for the labels `ι` of the output, and at a Hecke colour the supports are the incidences:
the points of `X` in the graphs of a tuple.

## Main definitions and results

* `LanglandsStatement.LocalSystemPoints.outputTuples X hρ`: the tuples over the operation, with
  `LanglandsStatement.LocalSystemPoints.isPullback_labelledTuples`.
* `LanglandsStatement.LocalSystemPoints.incidenceSupport X hρ hs`: the incidences as supports, with
  `LanglandsStatement.LocalSystemPoints.isPullback_incidenceSupport`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat SSet ClassicalLanglands
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration SatakeTheory

noncomputable section

namespace LanglandsStatement.LocalSystemPoints

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

section Tuples

variable {ι : Type u} {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (e : Fin (outputSlot ρ).labels ≃ ι)

variable (k ρ) in
/-- An operation with every animated algebra. -/
abbrev atOperation : animatedAlgebras k ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k :=
  lift (SSet.const (nerveEquiv.symm ρ)) (𝟙 _)

/-- The chains at an operation are the chains of algebras with it. -/
theorem atOperation_reducedHeckeChains :
    atOperation k ρ ≫ reducedHeckeChains =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (withAlgebra ρ) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- **The tuples over an operation whose labels form one cluster are `(X^ι)_dR`.** -/
theorem isPullback_labelledTuples :
    IsPullback (labelledTuples X hρ e) (tuplesDeRham X ι).proj (heckeTuples X).hom
      (atOperation k ρ) := by
  have := mono_labelledTuples X hρ e
  have hw : labelledTuples X hρ e ≫ (heckeTuples X).hom =
      (tuplesDeRham X ι).proj ≫ atOperation k ρ :=
    (pullback.lift_fst _ _ _).trans ((congrArg₂ lift (SSet.comp_const _ _).symm
      (Category.comp_id _).symm).trans (comp_lift _ _ _).symm)
  have key (s : PullbackCone (heckeTuples X).hom (atOperation k ρ)) :
      s.fst ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) := by
    have := congrArg (· ≫ fst _ _) s.condition
    rw [← Category.assoc]
    exact this.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (SSet.comp_const _ _)))
  choose l hl using fun s => exists_eq_labelledTuples X hρ e s.fst (key s)
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ l hl (fun s => ?_) fun s m h _ =>
    (cancel_mono (labelledTuples X hρ e)).1 (h.trans (hl s).symm)⟩⟩
  have h := congrArg (· ≫ snd _ _) s.condition
  simp only [Category.assoc, lift_snd, Category.comp_id] at h
  rw [← h, ← hl s, Category.assoc, ← labelledTuples_toAlgebras X hρ e]

variable (ρ) in
/-- The labels of the output. -/
abbrev OutputLabels : Type u :=
  ULift.{u} (Fin (outputSlot ρ).labels)

/-- The tuples with the labels of the output, over the operation. -/
abbrev outputTuples : (tuplesDeRham X (OutputLabels ρ)).points ⟶ (heckeTuples X).left :=
  labelledTuples X hρ Equiv.ulift.symm

end Tuples

section Support

variable {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (hs : SeesGraphs (outputSlot ρ))

/-- Maps of algebras are those over the identity of an operation. -/
instance : (withAlgebra (k := k) ρ).Faithful :=
  ⟨fun h => congrArg Prod.snd h⟩

/-- A tuple with a point in its graphs, over an operation that sees the graphs. -/
def incidentPairs : (incidenceFunctor X (OutputLabels ρ)).Elements ⥤
    (heckeSupportProperty X).FullSubcategory where
  obj x := ⟨⟨(ρ, x.1), ⟨(⟨fun i => x.2.down.1.1 ⟨i⟩, fun i j h => (h (hρ i j)).elim⟩,
    x.2.down.1.2)⟩⟩, (slotSupports_iff _ _ _).2 (.inr ⟨hs, fun t =>
      let ⟨i, hi⟩ := x.2.down.2 t; ⟨i.down, hi⟩⟩)⟩
  map {x _} f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ (𝟙 _, f.1)
    (congrArg ULift.up (Prod.ext (Subtype.ext (funext fun i =>
      (congrArg (fun l => (algSpec (CommRingCat.of k)).map f.1.op ≫ x.2.down.1.1 ⟨l⟩)
        (slotLabel_id _ _ i)).trans (congrFun (congrArg (fun z => z.down.1.1) f.2) ⟨i⟩)))
      (congrArg (fun z => z.down.1.2) f.2))))
  map_id _ := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
    (Prod.ext (Category.id_comp _).symm rfl))

/-- The incident pairs keep their algebras. -/
theorem incidentPairs_π :
    incidentPairs X hρ hs ⋙ (heckeSupportProperty X).ι ⋙
        CategoryOfElements.π (heckePairFunctor X) =
      CategoryOfElements.π (incidenceFunctor X (OutputLabels ρ)) ⋙ withAlgebra ρ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The pairs whose point counts, over the identity of the operation, are the incident ones. -/
theorem isPullback_incidentPairs :
    IsPullback (nerveMap (incidentPairs X hρ hs))
      (nerveMap (CategoryOfElements.π (incidenceFunctor X (OutputLabels ρ))))
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)))
      (nerveMap (withAlgebra ρ)) := by
  refine LanglandsTheory.RanTuples.isPullback_nerveMap (incidentPairs_π X hρ hs)
    (fun _ _ h => congrArg Prod.snd h) ?_ ?_ ?_
  · rintro ⟨R, ⟨x⟩⟩ ⟨R', ⟨x'⟩⟩ h
    obtain rfl : R = R' := congrArg (fun e => e.1.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj
      (congrArg (fun e : (heckeSupportProperty X).FullSubcategory => e.obj) h)).2
    exact congrArg (Sigma.mk R) (congrArg ULift.up (Subtype.ext (Prod.ext
      (funext fun i => congrFun (congrArg (fun z => z.down.1.1) h') i.down)
      (congrArg (fun z => z.down.2) h'))))
  · rintro ⟨⟨⟨ρ', R⟩, x⟩, hx⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ' = ρ ∧ R = R' := Prod.ext_iff.1 h
    have hx' := ((slotSupports_iff _ _ _).1 hx).resolve_left (by
      obtain ⟨a, ha, -⟩ := hs
      rw [ha]
      simp)
    exact ⟨⟨R, ⟨⟨(fun i => x.down.1.1 i.down, x.down.2),
      fun t => let ⟨i, hi⟩ := hx'.2 t; ⟨⟨i⟩, hi⟩⟩⟩⟩, rfl⟩
  · intro a b g f h
    refine ⟨⟨g, congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_) ?_))⟩, rfl⟩
    all_goals
      have h' : f.hom.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
      have e := (congrArg (fun q => (heckePairFunctor X).map q _) h').symm.trans f.hom.2
    · exact (congrArg (fun l => (algSpec (CommRingCat.of k)).map g.op ≫ a.2.down.1.1 ⟨l⟩)
        (slotLabel_id _ _ i.down)).symm.trans (congrFun (congrArg (fun z => z.down.1.1) e) i.down)
    · exact congrArg (fun z => z.down.2) e

/-- A point in the graphs of a tuple, as a point where a spectral point is defined. -/
def incidenceSupport : (incidenceDeRham X (OutputLabels ρ)).left ⟶ (heckeSupport X).left :=
  LanglandsTheory.RanTuples.chainsLift atOperation_reducedHeckeChains (incidentPairs_π X hρ hs)

/-- It keeps the tuple. -/
theorem incidenceSupport_hom :
    incidenceSupport X hρ hs ≫ (heckeSupport X).hom =
      (incidenceDeRham X (OutputLabels ρ)).hom ≫ outputTuples X hρ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (isPullback_labelledTuples X hρ Equiv.ulift.symm).w).symm
    exact (congrArg (· ≫ _) (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k)
      (incidenceTuple X (OutputLabels ρ))))).symm.trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
    rfl

/-- **At a Hecke colour with one cluster spectral points are defined on the incidences**: on the
formal neighbourhood of the tuple. -/
theorem isPullback_incidenceSupport :
    IsPullback (incidenceSupport X hρ hs) (incidenceDeRham X (OutputLabels ρ)).hom
      (heckeSupport X).hom (outputTuples X hρ) := by
  refine IsPullback.of_bot ?_ (incidenceSupport_hom X hρ hs) (isPullback_labelledTuples X hρ _)
  have e₁ : (incidenceDeRham X (OutputLabels ρ)).hom ≫ (tuplesDeRham X (OutputLabels ρ)).proj =
      pullback.fst (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (incidenceFunctor X (OutputLabels ρ)))) :=
    pullback.lift_fst _ _ _
  have e₂ : (heckeSupport X).hom ≫ (heckeTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  rw [e₁, e₂]
  exact LanglandsTheory.RanTuples.isPullback_chainsLift _ _ (isPullback_incidentPairs X hρ hs)

end Support

end LanglandsStatement.LocalSystemPoints

end
