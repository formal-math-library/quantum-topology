import Canon.HigherFusion.Condensation.Shape
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects
import Canon.Lemmas.FurtherTheory.Condensation.JuxtapositionDeloop

/-!
# A condensation with neither identity arrows nor invertible 2-arrows

In the delooping of monotone partial bijections under juxtaposition the arrows `g = 0` and `f = 1`
form a condensation: their composite `1` retracts onto `0`.  So they give a map out of the
presentation of the walking 2-condensation.  Its monad `g` after `f` is the arrow `1`, whose
square `2` is another arrow.

## Main definitions

* `FurtherTheory.Condensation.suspensionToDeloop`: maps out of a suspension into the delooping.
* `FurtherTheory.Condensation.unitRetraction`: the condensation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.Condensation

open PartialBij

variable {P : NUpleSimplicialSpace.{u} 1}

/-- The value of a map into the nerve at a simplex of the suspension: that of the suspended
simplex, or the string of identities of `0` when there is none. -/
noncomputable def suspensionValue (r : P ⟶ discreteSpace.obj (nerve PartialBij.{u}))
    {K : Fin 2 → SimplexCategory} {j : SimplexCategoryᵒᵖ} (p : SuspensionSimplex P K j) :
    ComposableArrows PartialBij.{u} (K 1).len :=
  (p.1.2.map ((r.app (op (restIndex K))).app j)).getD (JuxtapositionRow.zeroString _)

/-- The string of arrows of a simplex of a suspension: the value of the simplex on the steps that
cross from `0` to `1`, the identity on the others. -/
noncomputable def suspensionString (r : P ⟶ discreteSpace.obj (nerve PartialBij.{u}))
    {K : Fin 2 → SimplexCategory} {j : SimplexCategoryᵒᵖ} (p : SuspensionSimplex P K j) :
    ComposableArrows (JuxtapositionRow.{u} (K 1)) (K 0).len where
  obj _ := ⟨⟩
  map {i i'} _ := if p.1.1.down.toOrderHom i = p.1.1.down.toOrderHom i' then 𝟙 _
    else suspensionValue r p
  map_id _ := if_pos rfl
  map_comp {i i' i''} g g' := by
    have h₁ := p.1.1.down.toOrderHom.monotone (leOfHom g)
    have h₂ := p.1.1.down.toOrderHom.monotone (leOfHom g')
    generalize p.1.1.down.toOrderHom i = a, p.1.1.down.toOrderHom i' = b,
      p.1.1.down.toOrderHom i'' = c at h₁ h₂ ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
        | exact absurd h₁ (by decide)
        | exact absurd h₂ (by decide)
        | simp

/-- The map out of a suspension into the delooping given by a map into the nerve of the category
of arrows of the delooping. -/
noncomputable def suspensionToDeloop (r : P ⟶ discreteSpace.obj (nerve PartialBij.{u})) :
    suspension.obj P ⟶ juxtapositionDeloop.{u} where
  app K :=
    { app := fun j => ↾fun p => suspensionString r p
      naturality := fun j j' θ => by
        refine ConcreteCategory.hom_ext _ _ fun (p : SuspensionSimplex P K.unop j) => ?_
        have hv : suspensionValue r (SuspensionSimplex.mapSimplex θ p) = suspensionValue r p := by
          obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
          cases z with
          | none => rfl
          | some z => exact NatTrans.naturality_apply (r.app (op (restIndex K.unop))) θ z
        change suspensionString r (SuspensionSimplex.mapSimplex θ p) = suspensionString r p
        exact CategoryTheory.Functor.hext (fun _ => rfl) fun i i' _ => heq_of_eq (by
          change ite _ _ _ = ite _ _ _
          rw [hv]
          rfl) }
  naturality K K' φ := by
    refine NatTrans.ext (funext fun j =>
      ConcreteCategory.hom_ext _ _ fun (p : SuspensionSimplex P K.unop j) => ?_)
    change suspensionString r (SuspensionSimplex.mapIndex φ.unop p) =
      (SimplexCategory.toCat.map (φ.unop 0)).toFunctor ⋙ suspensionString r p ⋙
        juxtapositionRestrict (φ.unop 1).op
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i i' g => heq_of_eq ?_
    change ite _ _ _ = (juxtapositionRestrict (φ.unop 1).op).map
      (if p.1.1.down.toOrderHom ((φ.unop 0).toOrderHom i) =
        p.1.1.down.toOrderHom ((φ.unop 0).toOrderHom i') then 𝟙 _ else suspensionValue r p)
    by_cases h : p.1.1.down.toOrderHom ((φ.unop 0).toOrderHom i) =
        p.1.1.down.toOrderHom ((φ.unop 0).toOrderHom i')
    · refine (if_pos h).trans (Eq.trans ?_ (congrArg _ (if_pos h)).symm)
      exact ((juxtapositionRestrict (φ.unop 1).op).map_id _).symm
    · refine (if_neg h).trans (Eq.trans ?_ (congrArg _ (if_neg h)).symm)
      have hc : ¬ IsConstantMap (φ.unop 0 ≫ p.1.1.down) := fun hc => h (by
        have key : ∀ x, (φ.unop 0 ≫ p.1.1.down).toOrderHom x =
            (φ.unop 0 ≫ p.1.1.down).toOrderHom 0 := fun x =>
          le_antisymm (hc ▸ (φ.unop 0 ≫ p.1.1.down).toOrderHom.monotone (Fin.le_last x))
            ((φ.unop 0 ≫ p.1.1.down).toOrderHom.monotone (Fin.zero_le x))
        exact (key i).trans (key i').symm)
      obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
      change (Option.map _ (ite _ _ _)).getD _ = _
      rw [if_neg hc]
      cases z with
      | none => exact absurd ((hp.1 rfl).comp _) hc
      | some z => exact congrArg (fun t => t.app j z) (r.naturality (restHom φ.unop).op)

/-- The value of the map at a suspended object is the string of one arrow that is the value of
the object. -/
theorem suspensionToDeloop_suspendedPoint (r : P ⟶ discreteSpace.obj (nerve PartialBij.{u}))
    (p : P.Obj) :
    ((suspensionToDeloop r).app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint p) =
      ComposableArrows.mk₁ (C := JuxtapositionRow.{u} ⦋0⦌) (X₀ := ⟨⟩) (X₁ := ⟨⟩)
        ((r.app (op (zeroIndex 1))).app (op ⦋0⦌) p) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map of the presentation of the walking 1-condensation that exhibits `0` as a retract of
`1`. -/
noncomputable def zeroRetract :
    condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve PartialBij.{u}) :=
  toWalkingRetract.{u} ≫ discreteSpace.map (nerveMap
    (WalkingRetract.desc (empty ⟨1⟩ ⟨0⟩) (empty ⟨0⟩ ⟨1⟩) (empty_comp_empty ⟨1⟩)))

/-- The retraction sends `X` to `1`. -/
theorem objMap_zeroRetract_X :
    objMap zeroRetract.{u} (condensationPresentationX 1) = oneString.{u} := by
  refine (congrArg (objMap (discreteSpace.map (nerveMap
    (WalkingRetract.desc (empty ⟨1⟩ ⟨0⟩) (empty ⟨0⟩ ⟨1⟩) (empty_comp_empty.{u} ⟨1⟩)))))
    objMap_toWalkingRetract_X).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The retraction sends `Y` to `0`. -/
theorem objMap_zeroRetract_Y :
    objMap zeroRetract.{u} (condensationPresentationY 1) =
      JuxtapositionRow.zeroString.{u} 0 := by
  refine (congrArg (objMap (discreteSpace.map (nerveMap
    (WalkingRetract.desc (empty ⟨1⟩ ⟨0⟩) (empty ⟨0⟩ ⟨1⟩) (empty_comp_empty.{u} ⟨1⟩)))))
    objMap_toWalkingRetract_Y).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The chain `g = 0`, `f = 1` of the delooping. -/
noncomputable def unitChain : ComposableArrows (JuxtapositionRow.{u} ⦋0⦌) 2 :=
  ComposableArrows.mk₂ (X₀ := ⟨⟩) (X₁ := ⟨⟩) (X₂ := ⟨⟩) (JuxtapositionRow.zeroString 0) oneString

/-- The condensation `g = 0`, `f = 1`, as a map out of the presentation. -/
noncomputable def unitRetraction :
    condensationPresentation.{u} 2 ⟶ juxtapositionDeloop.{u} :=
  pushout.desc
    (pushout.desc (representable.desc (show (juxtapositionDeloop.{u}.obj
        (op (firstIndex 1 ⦋2⦌))) _⦋0⦌ from unitChain))
      (representable.desc (show juxtapositionDeloop.{u}.Obj from
        ComposableArrows.mk₀ (⟨⟩ : JuxtapositionRow.{u} ⦋0⦌))) (by
        refine coprod.hom_ext ?_ ?_ <;>
          simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp] <;>
          erw [representableMap_desc] <;>
          exact congrArg representable.desc (ComposableArrows.ext₀ rfl)))
    (suspensionToDeloop zeroRetract) (by
      have e : ∀ q : representable.{u} (zeroIndex 1) ⟶ condensationPresentation.{u} 1,
          generatorValue (suspendedArrow q ≫ suspensionToDeloop zeroRetract) =
            ComposableArrows.mk₁ (C := JuxtapositionRow.{u} ⦋0⦌) (X₀ := ⟨⟩) (X₁ := ⟨⟩)
              ((zeroRetract.app (op (zeroIndex 1))).app (op ⦋0⦌) (generatorValue q)) := fun q =>
        (congrArg (((suspensionToDeloop zeroRetract).app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌))
          (generatorValue_desc _)).trans (suspensionToDeloop_suspendedPoint _ _)
      refine pushout.hom_ext ?_ ?_ <;>
        simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc,
          pushout.inr_desc_assoc, Category.assoc, pushout.inl_desc, loopTriangleY,
          pushout.inr_desc]
      all_goals refine representable_hom_ext ?_
      all_goals refine Eq.trans ?_ (e _).symm
      all_goals erw [generatorValue_representableMap_comp, generatorValue_desc]
      · refine ComposableArrows.ext₁ rfl rfl ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        refine Eq.trans ?_ objMap_zeroRetract_X.symm
        exact ComposableArrows.ext₀ (PartialBij.ext rfl)
      · refine ComposableArrows.ext₁ rfl rfl ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact objMap_zeroRetract_Y.symm)

end FurtherTheory.Condensation
