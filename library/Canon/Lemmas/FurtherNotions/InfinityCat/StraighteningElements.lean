import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedSystems
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Straightening.Assembly
import Canon.Lemmas.InfinityCat.Straightening.StepA
import Canon.Lemmas.InfinityCat.Straightening.StepB

/-!
# Unstraightening is the fibration of elements

The functors from a simplicial set `S` to the infinity-category of infinity-categories form an
infinity-category that is equivalent to that of coCartesian fibrations over `S`, naturally in `S`.
Over a quasicategory `S` this equivalence takes a functor to the fibration of its elements.

The equivalence goes through the coCartesian systems over `S`, families of infinity-categories
with transports.  A diagram gives such a system, whose total object is the value of the equivalence
and is equivalent over `S` to the elements of the diagram.

## Main results

* `FurtherNotions.exists_straightening_elements`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open InfinityCat InfinityCat.LeftStraighten InfinityCat.Straightening
  InfinityCat.SystemTransports InfinityFoundations

namespace FurtherNotions

variable {S : SSet.{u}}

/-- The family over the base of a coCartesian system of dimension `0`. -/
noncomputable def baseFamily (r : (coCartesianSystems S) _⦋0⦌) : Family S :=
  r.1.family.pull (lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))

/-- The map from the total object of the family to the object of the system. -/
noncomputable def baseFamilyMap (r : (coCartesianSystems S) _⦋0⦌) :
    (baseFamily r).total ⟶ (r.1.obj 0).left :=
  r.1.family.pullMap _ ≫ objMap r.1

/-- The map from the total object of the family to the object of the system is a map over `S`. -/
theorem baseFamilyMap_hom (r : (coCartesianSystems S) _⦋0⦌) :
    baseFamilyMap r ≫ (r.1.obj 0).hom = (baseFamily r).proj :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t =>
    hom_objMap (r := r.1) ((r.1.family.pullMap _).app d t)

instance isIso_baseFamilyMap (r : (coCartesianSystems S) _⦋0⦌) : IsIso (baseFamilyMap r) := by
  have : ∀ d, IsIso ((baseFamilyMap r).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun t t' h => ?_, fun x => ?_⟩
    · have key := ((r.1.system.map_point 0 _ (snd_eq_const _)).symm.trans
        (congrArg (fun y => (r.1.system.map 0).app d (y, out.single 0 d)) h)).trans
          (r.1.system.map_point 0 _ (snd_eq_const _))
      exact r.1.family.pull_total_ext _ (congrArg (fun z : r.1.family.total.obj d => z.1.1) key) key
    · have hz : ((r.1.system.map 0).app d (x, out.single 0 d)).1 =
          (lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0))).app d
            ((r.1.obj 0).hom.app d x) :=
        (r.1.system.proj_app 0 x _).trans
          (Prod.ext rfl (out.stdSimplex_ext fun _ => Subsingleton.elim (α := Fin 1) _ _))
      exact ⟨⟨_, r.1.family.ofTotal _ hz⟩,
        r.1.system.point_eq 0 _ (snd_eq_const _) (r.1.family.mk_transport hz _).symm⟩
  exact NatIso.isIso_of_isIso_app _

/-- When the values of a diagram of systems are those of a system over `S`, its elements are
equivalent over `S` to the object of that system. -/
theorem exists_isEquivalenceOver_toOver [Quasicategory S]
    (q : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ coCartesianSystems (Δ[0] : SSet.{u}))
    (r : (coCartesianSystems S) _⦋0⦌)
    (h : (coCartesianSystemsToFunctors S).app _ r = SSet.unitHomEquiv _ (curry'
      (q ≫ coCartesianSystemsToFunctors (Δ[0] : SSet.{u}) ≫
        lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app _))) :
    ∃ f : catElements (q ≫ systemsToCatInfty) ⟶
        (coCartesianFibrationCategory.toOver ((coCartesianSystemsToNerve S).app _ r)).left,
      IsEquivalenceOver (catElements.proj (q ≫ systemsToCatInfty))
        (coCartesianFibrationCategory.toOver ((coCartesianSystemsToNerve S).app _ r)).hom f := by
  have hE : Straightening.IsCoCartesianFamily (baseFamily r) := r.2.family.pull _
  have hq : IsSystemsOn (baseFamily r) q := fun e b => by
    refine (family_eq_pull_baseMap q r h e b).trans ?_
    refine Eq.trans (congrArg r.1.family.pull ?_) (Family.pull_pull _ _ _).symm
    rw [Category.assoc, comp_lift, Category.comp_id, comp_const]
    rfl
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_ofSystems hE hq
  have hp := isCoCartesianFibration_catElementsProj (q ≫ systemsToCatInfty)
  have hX : IsCoCartesianFibration (r.1.obj 0).hom := r.2.obj 0
  have := hp.1
  have := hE.1
  have := hX.1
  have : Quasicategory (catElements (q ≫ systemsToCatInfty)) :=
    quasicategory_of_innerFibration (catElements.proj _)
  have : Quasicategory (baseFamily r).total := quasicategory_of_innerFibration (baseFamily r).proj
  have : Quasicategory (r.1.obj 0).left := quasicategory_of_innerFibration (r.1.obj 0).hom
  have key : IsEquivalenceOver (catElements.proj (q ≫ systemsToCatInfty)) (r.1.obj 0).hom
      (f ≫ baseFamilyMap r) :=
    (hf.2.isEquivalence.comp (isEquivalence_of_isIso (baseFamilyMap r))).isEquivalenceOver hp hX
      (by rw [Category.assoc, baseFamilyMap_hom]; exact hf.2.1)
  exact ⟨_, key⟩

/-- **Unstraightening is the fibration of elements**: the infinity-category of functors from `S` to
infinity-categories is equivalent to that of coCartesian fibrations over `S`, naturally in `S`, and
over a quasicategory `S` the equivalence takes a functor to its elements. -/
theorem exists_straightening_elements :
    ∃ e : ∀ S : SSet.{u}, (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj CatInfty.{u} ⟶
        coCartesianFibrationCategory S,
      (∀ S : SSet.{u}, IsEquivalence (e S)) ∧
      (∀ (S T : SSet.{u}) (f : T ⟶ S),
        AreEquivalentFunctors
          ((pre (SSet.uliftFunctor.{u + 1, u}.map f)).app CatInfty.{u} ≫ e T)
          (e S ≫ coCartesianFibrationPullback f)) ∧
      ∀ (S : SSet.{u}) [Quasicategory S] (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}),
        ∃ g : catElements F ⟶ (coCartesianFibrationCategory.toOver
            ((e S).app _ (SSet.unitHomEquiv _ (curry' F)))).left,
          IsEquivalenceOver (catElements.proj F) (coCartesianFibrationCategory.toOver
            ((e S).app _ (SSet.unitHomEquiv _ (curry' F)))).hom g := by
  have := isIso_pointCoCartesianFibrationsToCatInfty.{u}
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  let P : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})
  let pt : P _⦋0⦌ := ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hP : ∀ n, Subsingleton (P.obj n) := fun n =>
    (stdSimplex.objEquiv.injective.comp ULift.down_injective).subsingleton
  let U := coCartesianUniverse.{u}
  let ev : (ihom P).obj U ⟶ U := lift (SSet.const pt) (𝟙 _) ≫ (ihom.ev P).app U
  have hev : IsIso ev := isIso_lift_const_ev pt U
  let r₀ : coCartesianSystems (Δ[0] : SSet.{u}) ⟶ U := coCartesianSystemsToFunctors Δ[0] ≫ ev
  have hr₀ : trivialFibrations r₀ :=
    trivialFibrations_comp (trivialFibrations_coCartesianSystemsToFunctors _)
      (trivialFibrations_of_isIso _)
  have hp₀ := trivialFibrations_systemsToCatInfty.{u}
  have ha := fun S : SSet.{u} => trivialFibrations_coCartesianSystemsToFunctors S
  have hN := fun S : SSet.{u} => quasicategory_coCartesianFibrationCategory S
  refine ⟨fun S => functorSpanMap hp₀ r₀ (ha S) (coCartesianSystemsToNerve S), fun S =>
    isEquivalence_functorSpanMap hp₀ hr₀ (ha S) (trivialFibrations_coCartesianSystemsToNerve S),
    fun S T f => CobordismGeneral.Localisation.natEquiv_symm
      (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
        (areNaturallyEquivalent_functorSpanMap_square hp₀ (ha S) (ha T) _
          (coCartesianSystemsBaseChange_toFunctors f) (coCartesianSystemsBaseChange_toNerve f))),
    fun S _ F => ?_⟩
  -- the system over `S` and the functor to systems over a point that the span chooses
  let K : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj S
  let a : coCartesianSystems S ⟶ (ihom K).obj U := coCartesianSystemsToFunctors S
  obtain ⟨z, hz, hz'⟩ : ∃ z : (Limits.pullback ((ihom K).map r₀) a) _⦋0⦌,
      (functorSpanLeft systemsToCatInfty r₀ a).app _ z = SSet.unitHomEquiv _ (curry' F) ∧
        (functorSpanMap hp₀ r₀ (ha S) (coCartesianSystemsToNerve S)).app _
          (SSet.unitHomEquiv _ (curry' F)) =
            (coCartesianSystemsToNerve S).app _
              ((Limits.pullback.snd ((ihom K).map r₀) a).app _ z) :=
    ⟨(trivialFibrationSection (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ (ha S))).app _
        (SSet.unitHomEquiv _ (curry' F)),
      congrArg (fun φ : (ihom K).obj CatInfty.{u} ⟶ (ihom K).obj CatInfty.{u} => φ.app _
        (SSet.unitHomEquiv _ (curry' F))) (trivialFibrationSection_comp
          (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ (ha S))), rfl⟩
  let y : ((ihom K).obj (coCartesianSystems (Δ[0] : SSet.{u}))) _⦋0⦌ :=
    (Limits.pullback.fst ((ihom K).map r₀) a).app _ z
  let q : K ⟶ coCartesianSystems (Δ[0] : SSet.{u}) := uncurry' ((SSet.unitHomEquiv _).symm y)
  have hy : SSet.unitHomEquiv _ (curry' q) = y := by
    rw [curry'_uncurry', Equiv.apply_symm_apply]
  have hmap : ∀ {V : SSet.{u + 1}} (f : coCartesianSystems (Δ[0] : SSet.{u}) ⟶ V),
      SSet.unitHomEquiv _ (curry' (q ≫ f)) = ((ihom K).map f).app _ y := fun f => by
    rw [← hy, ← curry'_ihom_map]
    rfl
  have hF : q ≫ systemsToCatInfty = F := by
    refine curry'_injective ((SSet.unitHomEquiv _).injective ?_)
    rw [hmap]
    exact hz
  obtain ⟨g, hg⟩ := exists_isEquivalenceOver_toOver q
    ((Limits.pullback.snd ((ihom K).map r₀) a).app _ z) (by
      refine Eq.trans ?_ (hmap r₀).symm
      exact (congrArg (fun φ : Limits.pullback ((ihom K).map r₀) a ⟶ _ => φ.app _ z)
        Limits.pullback.condition).symm)
  subst hF
  rw [hz']
  exact ⟨g, hg⟩

end FurtherNotions
