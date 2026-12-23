import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.FreeAction
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Functorial equivariant Kan replacement
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Limits HomotopicalAlgebra
open MorphismProperty

open scoped SSet.modelCategoryQuillen

universe u

namespace FurtherProofs

namespace ActionSimplex

variable (G : SSet.{u}) [MonObj G]

/-- The free inclusions of horns. -/
def freeHorns : MorphismProperty ((ActionSimplex G)ᵒᵖ ⥤ Type u) :=
  MorphismProperty.ofHoms.{u} fun x : (n : ℕ) × Fin (n + 2) => (free G).map Λ[x.1 + 1, x.2].ι

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

instance : MorphismProperty.IsSmall.{u} (freeHorns G) := isSmall_ofHoms ..

instance : IsCardinalForSmallObjectArgument (freeHorns G) Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    obtain ⟨x⟩ := hi
    let e : underlying G ⋙ coyoneda.obj (op (Λ[x.1 + 1, x.2] : SSet.{u})) ≅
        coyoneda.obj (op ((free G).obj Λ[x.1 + 1, x.2])) :=
      NatIso.ofComponents (fun P => ((freeAdjunction G).homEquiv _ P).symm.toIso) fun g => by
        ext h
        exact (freeAdjunction G).homEquiv_naturality_right_symm h g
    exact preservesColimit_of_natIso _ e

/-- The underlying simplicial set of the free one with an action is the product. -/
def freeUnderlyingIso : free G ⋙ underlying G ≅ tensorLeft G :=
  NatIso.ofComponents fun A =>
    { hom := { app := fun n => ↾fun x => x
               naturality := fun m n θ => by
                ext x
                exact Prod.ext (oneApp_mulApp G (G.map θ x.1)) rfl }
      inv := { app := fun n => ↾fun x => x
               naturality := fun m n θ => by
                ext x
                exact Prod.ext (oneApp_mulApp G (G.map θ x.1)).symm rfl } }

/-- The forgetful functor carries maps with the left lifting property against the maps that lift
free horns to anodyne extensions. -/
theorem anodyneExtensions_underlying_map {P Q : (ActionSimplex G)ᵒᵖ ⥤ Type u} {i : P ⟶ Q}
    (hi : (freeHorns G).rlp.llp i) : SSet.anodyneExtensions ((underlying G).map i) := by
  intro X Y p hp
  rw [((inclusion G).op.ranAdjunction (Type u)).hasLiftingProperty_iff]
  refine hi _ fun A B j hj => ?_
  obtain ⟨x⟩ := hj
  rw [← ((inclusion G).op.ranAdjunction (Type u)).hasLiftingProperty_iff]
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    (freeUnderlyingIso G)).app (Arrow.mk Λ[x.1 + 1, x.2].ι))).2
    ((SSet.anodyneExtensions.horn_ι x.2).whiskerLeft G) p hp

/-- There is a functor on presheaves with a natural map to it that is an anodyne extension of
underlying simplicial sets into a Kan complex. -/
theorem exists_functor_anodyneExtensions_underlying :
    ∃ (R : ((ActionSimplex G)ᵒᵖ ⥤ Type u) ⥤ (ActionSimplex G)ᵒᵖ ⥤ Type u) (η : 𝟭 _ ⟶ R),
      (∀ P, SSet.KanComplex ((underlying G).obj (R.obj P))) ∧
        ∀ P, SSet.anodyneExtensions ((underlying G).map (η.app P)) := by
  have : HasSmallObjectArgument.{u} (freeHorns G) :=
    ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩
  let data := functorialFactorizationData (freeHorns G).rlp.llp (freeHorns G).rlp
  let F : ((ActionSimplex G)ᵒᵖ ⥤ Type u) ⥤ Arrow ((ActionSimplex G)ᵒᵖ ⥤ Type u) :=
    { obj := fun X => Arrow.mk (terminal.from X)
      map := fun f => Arrow.homMk f (𝟙 _) }
  refine ⟨F ⋙ data.Z, Functor.whiskerLeft F data.i, fun P => ?_, fun P =>
    anodyneExtensions_underlying_map G (data.hi (F.obj P))⟩
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  have h : HasLiftingProperty ((free G).map Λ[n + 1, i].ι) (data.p.app (F.obj P)) :=
    data.hp (F.obj P) _ (ofHoms.mk (⟨n, i⟩ : (n : ℕ) × Fin (n + 2)))
  refine ⟨fun {t b} _ => ?_⟩
  let t' : (free G).obj Λ[n + 1, i] ⟶ data.Z.obj (F.obj P) :=
    ((freeAdjunction G).homEquiv _ _).symm t
  have sq : CommSq t' ((free G).map Λ[n + 1, i].ι) (data.p.app (F.obj P)) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have : sq.HasLift := h.sq_hasLift sq
  refine ⟨⟨{
    l := (freeAdjunction G).homEquiv _ _ sq.lift
    fac_left := ?_
    fac_right := by subsingleton }⟩⟩
  rw [← (freeAdjunction G).homEquiv_naturality_left, sq.fac_left]
  exact Equiv.apply_symm_apply _ t

/-- There is a functor on simplicial sets with an action with a natural equivariant map to it that
is an anodyne extension into a Kan complex. -/
theorem exists_functor_mod_anodyneExtensions :
    ∃ (R : Mod SSet.{u} G ⥤ Mod SSet.{u} G) (η : 𝟭 _ ⟶ R),
      (∀ X, SSet.KanComplex (R.obj X).X) ∧ ∀ X, SSet.anodyneExtensions (η.app X).hom := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_underlying G
  refine ⟨toPresheaf G ⋙ R ⋙ toMod G, (toPresheafToModIso G).inv ≫
    Functor.whiskerLeft (toPresheaf G) (Functor.whiskerRight η (toMod G)),
    fun X => hR ((toPresheaf G).obj X), fun X => ?_⟩
  exact (SSet.anodyneExtensions.cancel_left_of_respectsIso
    ((Mod.forget G).map ((toPresheafToModIso G).inv.app X)) _).2 (hη ((toPresheaf G).obj X))

end ActionSimplex

end FurtherProofs
