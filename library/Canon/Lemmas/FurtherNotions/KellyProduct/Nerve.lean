/-
Presheaves of morphisms out of the values of a functor.
-/
import Canon.Lemmas.PrOperad.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The nerve of a functor from a small category

Let `Φ : D ⥤ L` be a functor from a small category to a `k`-linear category.  Its nerve
`nerve k Φ` sends an object `l` to the presheaf `d ↦ Hom (Φ d, l)` of `k`-modules on `D`.

* `FurtherNotions.KellyProduct.nerveFreeYonedaIso`: for the free presheaves on the representable ones
  the nerve is the identity.
* `FurtherNotions.KellyProduct.isRightAdjoint_nerve`: when `L` is cocomplete the nerve is a right
  adjoint.
* `FurtherNotions.KellyProduct.isStrongGenerator_ofObj`: when the nerve is fully faithful the values of
  `Φ` are a strong generator.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace FurtherNotions.KellyProduct

/-- A property of objects that is closed under small colimits is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms {C : Type (u + 1)} [Category.{u} C] {Q : ObjectProperty C}
    (hQ : ∀ (J : Type u) [SmallCategory J], Q.IsClosedUnderColimitsOfShape J) :
    Q.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    let c : Cocone ((Functor.const (Discrete PUnit.{u + 1})).obj X) :=
      { pt := Y
        ι := { app := fun _ => e.hom } }
    have hc : IsColimit c :=
      { desc := fun s => e.inv ≫ s.ι.app ⟨⟨⟩⟩
        fac := fun s _ => e.hom_inv_id_assoc _
        uniq := fun s m hm => by rw [← hm ⟨⟨⟩⟩]; exact (e.inv_hom_id_assoc m).symm }
    have := hQ (Discrete PUnit.{u + 1})
    exact ObjectProperty.prop_of_isColimit _ hc fun _ => hX

/-- A property of objects that is closed under small colimits and holds on a small strong generator
of presentable objects holds everywhere. -/
theorem eq_top_of_isStrongGenerator {C : Type (u + 1)} [Category.{u} C]
    [HasColimitsOfSize.{u, u} C] {κ : Cardinal.{u}} [Fact κ.IsRegular] {P : ObjectProperty C}
    [ObjectProperty.Small.{u} P] (hP : P.IsStrongGenerator) (hκ : P ≤ isCardinalPresentable C κ)
    {Q : ObjectProperty C}
    (hQ : ∀ (J : Type u) [SmallCategory J], Q.IsClosedUnderColimitsOfShape J) (h : P ≤ Q) :
    Q = ⊤ := by
  refine top_le_iff.1 fun X _ => ?_
  have := hP.isDense_colimitsCardinalClosure_ι hκ
  have := isClosedUnderIsomorphisms hQ
  have hcl : P.colimitsCardinalClosure κ ≤ Q :=
    P.colimitsCardinalClosure_le κ (fun J _ _ => hQ J) h
  let e := equivSmallModel.{u} (CostructuredArrow (P.colimitsCardinalClosure κ).ι X)
  have := hQ (SmallModel.{u} (CostructuredArrow (P.colimitsCardinalClosure κ).ι X))
  exact ObjectProperty.prop_of_isColimit _
    (((P.colimitsCardinalClosure κ).ι.denseAt X).whiskerEquivalence e.symm)
    fun j => hcl _ (e.inverse.obj j).left.property

variable (k : Type u) [Field k] {D : Type u} [SmallCategory D] {L : Type (u + 1)} [Category.{u} L]
  [Preadditive L] [Linear k L]

/-- The presheaves of morphisms out of the values of a functor `Φ`: it takes `l` to
`d ↦ Hom (Φ d, l)`. -/
abbrev nerve (Φ : D ⥤ L) : L ⥤ Dᵒᵖ ⥤ ModuleCat.{u} k :=
  linearYoneda k L ⋙ (Functor.whiskeringLeft Dᵒᵖ Lᵒᵖ (ModuleCat.{u} k)).obj Φ.op

instance (Φ : D ⥤ L) : (nerve k Φ).Additive where
  map_add {_ _ f g} := by
    ext d φ
    exact Preadditive.comp_add _ _ _ φ f g

instance (Φ : D ⥤ L) : (nerve k Φ).Linear k where
  map_smul f r := by
    ext d φ
    exact Linear.comp_smul _ _ _ φ r f

variable (D) in
/-- The free presheaves of modules on the representable presheaves. -/
noncomputable abbrev freeYoneda : D ⥤ Dᵒᵖ ⥤ ModuleCat.{u} k :=
  yoneda ⋙ (Functor.whiskeringRight Dᵒᵖ (Type u) (ModuleCat.{u} k)).obj (ModuleCat.free k)

/-- The Yoneda lemma: morphisms out of the free presheaf on `d` are the elements at `d`. -/
noncomputable def freeYonedaEquiv (F : Dᵒᵖ ⥤ ModuleCat.{u} k) (d : D) :
    ((freeYoneda k D).obj d ⟶ F) ≃ₗ[k] F.obj (op d) where
  toFun φ := φ.app (op d) (ModuleCat.freeMk (𝟙 d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s :=
    { app := fun e => ModuleCat.freeDesc (↾fun f => F.map f.op s)
      naturality := fun e e' f => by
        refine ModuleCat.free_hom_ext fun g => ?_
        simp }
  left_inv φ := by
    refine NatTrans.ext (funext fun e => ModuleCat.free_hom_ext fun g => ?_)
    have h := congrArg (fun t => t (ModuleCat.freeMk (𝟙 d))) (φ.naturality g.op)
    simpa using h.symm
  right_inv s := by simp

/-- The nerve of the free presheaves is the identity. -/
noncomputable def nerveFreeYonedaIso : nerve k (freeYoneda k D) ≅ 𝟭 (Dᵒᵖ ⥤ ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun d => (freeYonedaEquiv k F d.unop).toModuleIso)
      (fun {d e} f => by
        ext φ
        have h := congrArg (fun t => t (ModuleCat.freeMk (𝟙 d.unop))) (φ.naturality f)
        change φ.app e ((ModuleCat.free k).map ((yoneda.map f.unop).app e)
          (ModuleCat.freeMk (𝟙 e.unop))) = F.map f (φ.app d (ModuleCat.freeMk (𝟙 d.unop)))
        simpa using h))
    (fun {F G} α => by
      ext d φ
      rfl)

/-- A functor with fully faithful nerve has a strong generator as its values. -/
theorem isStrongGenerator_ofObj (V : D ⥤ L) [(nerve k V).Full] [(nerve k V).Faithful] :
    (ObjectProperty.ofObj V.obj).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun l l' f g h => (nerve k V).map_injective ?_, fun l l' i _ hi => ?_⟩
  · ext d φ
    exact h _ ⟨d.unop⟩ φ
  · have (d : Dᵒᵖ) : IsIso (((nerve k V).map i).app d) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun φ ψ h => (cancel_mono i).1 h, hi _ ⟨d.unop⟩⟩
    have : IsIso ((nerve k V).map i) := NatIso.isIso_of_isIso_app _
    exact isIso_of_fully_faithful (nerve k V) i

/-- The values of a functor with `κ`-accessible nerve are `κ`-presentable. -/
theorem isCardinalPresentable_obj (κ : Cardinal.{u}) [Fact κ.IsRegular] (V : D ⥤ L)
    [(nerve k V).IsCardinalAccessible κ] (d : D) : IsCardinalPresentable (V.obj d) κ := by
  constructor
  intro J _ _
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  have := (nerve k V).preservesColimitsOfShape_of_isCardinalAccessible κ J
  exact inferInstanceAs (PreservesColimitsOfShape J (nerve k V ⋙
    (evaluation Dᵒᵖ (ModuleCat.{u} k)).obj (op d) ⋙ forget (ModuleCat.{u} k)))

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The nerve of a functor to a cocomplete category is a right adjoint. -/
theorem isRightAdjoint_nerve [HasColimitsOfSize.{u, u} L] (Φ : D ⥤ L) :
    (nerve k Φ).IsRightAdjoint := by
  have := Functor.Full.of_iso (nerveFreeYonedaIso k (D := D)).symm
  have := Functor.Faithful.of_iso (nerveFreeYonedaIso k (D := D)).symm
  have : (nerve k (freeYoneda k D)).IsCardinalAccessible Cardinal.aleph0 :=
    ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (nerveFreeYonedaIso k (D := D)).symm⟩
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  refine eq_top_of_isStrongGenerator (κ := Cardinal.aleph0)
    (isStrongGenerator_ofObj k (freeYoneda k D)) ?_ (fun J _ => ⟨?_⟩) ?_
  · rintro _ ⟨d⟩
    exact isCardinalPresentable_obj k _ (freeYoneda k D) d
  · rintro _ ⟨p⟩
    exact Functor.leftAdjointObjIsDefined_of_isColimit p.isColimit p.prop_diag_obj
  · rintro _ ⟨d⟩
    exact Functor.CorepresentableBy.isCorepresentable (X := Φ.obj d)
      { homEquiv := fun {l} => (freeYonedaEquiv k ((nerve k Φ).obj l) d).symm.toEquiv
        homEquiv_comp := fun {l l'} g f => by
          apply (freeYonedaEquiv k ((nerve k Φ).obj l') d).injective
          refine (LinearEquiv.apply_symm_apply _ _).trans ?_
          exact congrArg (fun t : Φ.obj d ⟶ l => t ≫ g)
            (LinearEquiv.apply_symm_apply (freeYonedaEquiv k ((nerve k Φ).obj l) d) f).symm }

end FurtherNotions.KellyProduct
