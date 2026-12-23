import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.LanglandsTheory.RanTuples.FiniteSubsets
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Chains

/-!
# The power of the curve over the identity operation

Over the identity operation of a whole colour with labels `I` the tuples over the operations are
`(X^I)_dR` and their incidences are the de Rham incidence over it: both are base changes along
`A ↦ (id, A)` (Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1 and 4.2).

## Main results

* `LanglandsTheory.RanTuples.powerSection`, `isPullback_powerSection`: the tuples.
* `LanglandsTheory.RanTuples.powerIncidenceSection`, `isPullback_powerIncidenceSection`: the
  incidences.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- The labels of the colour with `n + 1` labels. -/
abbrev Labels : Type u :=
  ULift.{u} (Fin (n + 1))

/-- An algebra with the identity operation of a whole colour. -/
abbrev atWhole : CommAlgCat.{u} k ⥤ OperationWithAlgebra k :=
  Functor.prod' ((Functor.const _).obj (wholeOperation n)) (𝟭 _)

/-- An animated algebra with the identity operation of a whole colour. -/
abbrev atWholeChains :
    animatedAlgebras k ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
  CartesianMonoidalCategory.lift (SSet.const (ComposableArrows.mk₀ (wholeOperation n))) (𝟙 _)

/-- Its chains. -/
theorem atWholeChains_reducedChains :
    atWholeChains n ≫ reducedChains (k := k) =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (atWhole n) := by
  ext d z
  rfl

/-- The tuples of a power as tuples of the identity operation. -/
def powerTupleFunctor :
    (tupleFunctor X (Labels n)).Elements ⥤ (operationTupleFunctor X).Elements where
  obj e := ⟨(wholeOperation n, e.1), ⟨(wholeTupleEquiv X n e.1).symm fun i => e.2.down ⟨i⟩⟩⟩
  map f := ⟨(𝟙 _, f.1), congrArg ULift.up (Subtype.ext (funext fun i =>
    congrFun (congrArg ULift.down f.2) ⟨i⟩))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

theorem powerTupleFunctor_π :
    powerTupleFunctor X n ⋙ CategoryOfElements.π (operationTupleFunctor X) =
      CategoryOfElements.π (tupleFunctor X (Labels n)) ⋙ atWhole n :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The incidences of a power as incidences of the identity operation. -/
def powerIncidenceFunctor :
    (incidenceFunctor X (Labels n)).Elements ⥤ (operationIncidenceProperty X).FullSubcategory where
  obj e := ⟨⟨(wholeOperation n, e.1),
    ⟨((wholeTupleEquiv X n e.1).symm fun i => e.2.down.1.1 ⟨i⟩, e.2.down.1.2)⟩⟩,
    rfl, fun t => let ⟨i, hi⟩ := e.2.down.2 t; ⟨i.down, hi⟩⟩
  map f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ (𝟙 _, f.1)
    (congrArg ULift.up (Prod.ext
      (Subtype.ext (funext fun i => congrFun (congrArg (fun z => z.down.1.1) f.2) ⟨i⟩))
      (congrArg (fun z => z.down.1.2) f.2))))
  map_id _ := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _ rfl)
  map_comp f g := ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
    ((atWhole n).map_comp f.1 g.1))

theorem powerIncidenceFunctor_π :
    powerIncidenceFunctor X n ⋙ (operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X) =
      CategoryOfElements.π (incidenceFunctor X (Labels n)) ⋙ atWhole n :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

theorem atWhole_obj_injective : Function.Injective (atWhole (k := k) n).obj :=
  fun _ _ h => congrArg Prod.snd h

instance : (atWhole (k := k) n).Faithful where
  map_injective h := congrArg Prod.snd h

/-- The chains of tuples over the identity operation are those of the power. -/
theorem isPullback_powerTupleFunctor :
    IsPullback (nerveMap (powerTupleFunctor X n))
      (nerveMap (CategoryOfElements.π (tupleFunctor X (Labels n))))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) (nerveMap (atWhole n)) := by
  refine isPullback_nerveMap (powerTupleFunctor_π X n) (atWhole_obj_injective n) ?_ ?_ ?_
  · rintro ⟨R, ⟨x⟩⟩ ⟨R', ⟨x'⟩⟩ h
    obtain rfl : R = R' := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk R) (congrArg ULift.up (funext fun i =>
      congrFun (congrArg (fun z => z.down.1) h') i.down))
  · rintro ⟨⟨ρ, R⟩, x⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ = wholeOperation n ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, ⟨fun i => x.down.1 i.down⟩⟩, rfl⟩
  · intro a b g f h
    refine ⟨⟨g, congrArg ULift.up (funext fun i => ?_)⟩, rfl⟩
    have h' : f.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact congrFun (congrArg (fun z => z.down.1)
      ((congrArg (fun q => (operationTupleFunctor X).map q _) h').symm.trans f.2)) i.down

/-- The chains of incidences over the identity operation are those of the power. -/
theorem isPullback_powerIncidenceFunctor :
    IsPullback (nerveMap (powerIncidenceFunctor X n))
      (nerveMap (CategoryOfElements.π (incidenceFunctor X (Labels n))))
      (nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X))) (nerveMap (atWhole n)) := by
  refine isPullback_nerveMap (powerIncidenceFunctor_π X n) (atWhole_obj_injective n) ?_ ?_ ?_
  · rintro ⟨R, ⟨x⟩⟩ ⟨R', ⟨x'⟩⟩ h
    obtain rfl : R = R' := congrArg (fun e => e.1.1.2) h
    have h' := eq_of_heq (Sigma.mk.inj
      (congrArg (fun e : (operationIncidenceProperty X).FullSubcategory => e.obj) h)).2
    exact congrArg (Sigma.mk R) (congrArg ULift.up (Subtype.ext (Prod.ext
      (funext fun i => congrFun (congrArg (fun z => z.down.1.1) h') i.down)
      (congrArg (fun z => z.down.2) h'))))
  · rintro ⟨⟨⟨ρ, R⟩, x⟩, hx⟩ R' h
    obtain ⟨rfl, rfl⟩ : ρ = wholeOperation n ∧ R = R' := Prod.ext_iff.1 h
    exact ⟨⟨R, ⟨⟨(fun i => x.down.1.1 i.down, x.down.2),
      fun t => let ⟨i, hi⟩ := hx.2 t; ⟨⟨i⟩, hi⟩⟩⟩⟩, rfl⟩
  · intro a b g f h
    refine ⟨⟨g, congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_) ?_))⟩, rfl⟩
    all_goals
      have h' : f.hom.1 = (𝟙 _, g) := h.trans ((Category.id_comp _).trans (Category.comp_id _))
      have e := (congrArg (fun q => (operationPairFunctor X).map q _) h').symm.trans f.hom.2
    · exact congrFun (congrArg (fun z => z.down.1.1) e) i.down
    · exact congrArg (fun z => z.down.2) e

/-- The map of `(X^I)_dR` to the tuples over the identity operation. -/
def powerSection : (tuplesDeRham X (Labels n)).points ⟶ (operationTuples X).left :=
  chainsLift (atWholeChains_reducedChains n) (powerTupleFunctor_π X n)

/-- Over the identity operation of a whole colour the tuples are `(X^I)_dR`. -/
theorem isPullback_powerSection :
    IsPullback (powerSection X n) (tuplesDeRham X (Labels n)).proj (operationTuples X).hom
      (atWholeChains n) :=
  isPullback_chainsLift _ _ (isPullback_powerTupleFunctor X n)

/-- The map keeps the algebra. -/
theorem powerSection_toAlgebras :
    powerSection X n ≫ operationTuples.toAlgebras X = (tuplesDeRham X (Labels n)).proj := by
  rw [← Category.assoc, (isPullback_powerSection X n).w, Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.comp_id]

/-- The incidences over the power as incidences over the operations. -/
def powerIncidenceSection :
    (incidenceDeRham X (Labels n)).left ⟶ (operationIncidence X).left :=
  chainsLift (atWholeChains_reducedChains n) (powerIncidenceFunctor_π X n)

theorem powerIncidenceSection_comm :
    powerIncidenceSection X n ≫ (operationIncidence X).hom =
      (incidenceDeRham X (Labels n)).hom ≫ powerSection X n := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm
    exact (congrArg (· ≫ _) (Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k)
      (incidenceTuple X (Labels n))))).symm.trans (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (pullback.lift_snd_assoc _ _ _ _).symm
    rfl

/-- Over the identity operation of a whole colour the incidences are those of the power. -/
theorem isPullback_powerIncidenceSection :
    IsPullback (powerIncidenceSection X n) (incidenceDeRham X (Labels n)).hom
      (operationIncidence X).hom (powerSection X n) := by
  refine IsPullback.of_bot ?_ (powerIncidenceSection_comm X n) (isPullback_powerSection X n)
  have e₁ : (incidenceDeRham X (Labels n)).hom ≫ (tuplesDeRham X (Labels n)).proj =
      pullback.fst (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (incidenceFunctor X (Labels n)))) :=
    pullback.lift_fst _ _ _
  have e₂ : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  rw [e₁, e₂]
  exact isPullback_chainsLift _ _ (isPullback_powerIncidenceFunctor X n)

end LanglandsTheory.RanTuples

end
