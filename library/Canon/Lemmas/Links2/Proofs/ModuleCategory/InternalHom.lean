/-
Internal morphisms out of an object, as a module functor to right modules.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Algebra
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Internal morphisms out of an object as a module functor

For an object `m` of a module category over a rigid monoidal category, a right adjoint `U` of acting
on `m` is a module functor to the right modules over the algebra `U m`. The official version takes
the chosen right adjoint, the internal Hom `Hom(m, -)`, and the right modules over `Hom(m, m)`.

## Main results

* `Published2.Links.ModuleCategory.changeAlgebra`: right modules in the two senses, over isomorphic
  algebras, are the same; this is an equivalence of module categories.
* `Published2.Links.ModuleCategory.toModulesIso`: through it `U` is the official functor.
* `Published2.Links.ModuleCategory.isLeftModuleTransformation_toModulesIso`: the structures of
  module functors agree.
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonObj RightMod

noncomputable section

namespace Published2.Links.ModuleCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism of objects that commutes with the actions is one of right modules. -/
def rightModIsoMk {B : C} [MonObj B] {P Q : RightMod C B} (e : P.X ≅ Q.X)
    (h : P.act ≫ e.hom = e.hom ▷ B ≫ Q.act) : P ≅ Q where
  hom := RightMod.homMk e.hom h
  inv := RightMod.homMk e.inv (by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, h, Iso.inv_hom_id, Category.comp_id,
      inv_hom_whiskerRight_assoc])
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

section ChangeAlgebra

variable {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom]

/-- A right module over `A` as an official right module over an isomorphic algebra `B`. -/
def changeAlgebra : Canon.RightModule A ⥤ RightMod C B where
  obj N :=
    { X := N.X
      mod :=
        { smul := N.X ◁ e.inv ≫ N.act
          one_smul := by
            change N.X ◁ η[B] ≫ N.X ◁ e.inv ≫ N.act = (ρ_ N.X).hom
            rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, N.act_one]
          mul_smul := by
            refine (Iso.eq_inv_comp (α_ N.X B B)).2 ?_
            change (α_ N.X B B).hom ≫ N.X ◁ μ[B] ≫ N.X ◁ e.inv ≫ N.act =
              (N.X ◁ e.inv ≫ N.act) ▷ B ≫ N.X ◁ e.inv ≫ N.act
            rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def]
            simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
            rw [← associator_naturality_middle_assoc, ← whisker_exchange_assoc, ← N.act_mul,
              associator_naturality_right_assoc] } }
  map g := RightMod.homMk g.hom (by
    change (_ ◁ e.inv ≫ _) ≫ g.hom = g.hom ▷ B ≫ _ ◁ e.inv ≫ _
    rw [Category.assoc, g.act_hom, whisker_exchange_assoc])
  map_id N := Mod.hom_ext _ _ rfl
  map_comp g h := Mod.hom_ext _ _ rfl

/-- The change of algebra commutes with the actions of `C`, which tensor on the left. -/
instance : (changeAlgebra e).LeftLinear C :=
  have h (c : C) (N : Canon.RightModule A) : RightMod.act (c ⊙ₗ (changeAlgebra e).obj N) =
      RightMod.act ((changeAlgebra e).obj (c ⊙ₗ N)) := by
    change (α_ c N.X B).hom ≫ c ◁ (N.X ◁ e.inv ≫ N.act) =
      (c ⊗ N.X) ◁ e.inv ≫ (α_ c N.X A).hom ≫ c ◁ N.act
    rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
  Canon.leftLinearOfIso
    (fun c N => rightModIsoMk (Iso.refl (c ⊗ N.X)) ((Category.comp_id _).trans
      ((h c N).trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm)))
    (fun _ _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ _ _ _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun c c' N => Mod.hom_ext _ _ (by
      change 𝟙 _ ≫ (α_ c c' N.X).hom = (α_ c c' N.X).hom ≫ c ◁ 𝟙 (c' ⊗ N.X) ≫ 𝟙 _
      simp))
    (fun _ => Mod.hom_ext _ _ (Category.id_comp _).symm)

/-- The change of algebra is an equivalence: the right modules over an algebra in the two senses
are the same. -/
instance isEquivalence_changeAlgebra : (changeAlgebra e).IsEquivalence where
  faithful := ⟨fun h => Canon.RightModule.hom_ext _ _ (congrArg (fun g => g.hom) h)⟩
  full := ⟨fun {N N'} g =>
    let φ : N.X ⟶ N'.X := g.hom
    ⟨⟨φ, by
      have h : (N.X ◁ e.inv ≫ N.act) ≫ φ = φ ▷ B ≫ N'.X ◁ e.inv ≫ N'.act := RightMod.act_hom g
      rw [← cancel_epi (N.X ◁ e.inv), ← Category.assoc, h, whisker_exchange_assoc]⟩, rfl⟩⟩
  essSurj := ⟨fun P =>
    have h : P.X ◁ e.inv ≫ P.X ◁ e.hom ≫ P.act = P.act := by simp
    ⟨{  X := P.X
        act := P.X ◁ e.hom ≫ P.act
        act_one := by
          rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom]
          exact P.one_act
        act_mul := by
          rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def]
          simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
            RightMod.mul_act]
          rw [← associator_naturality_middle_assoc, ← associator_naturality_right_assoc,
            Iso.hom_inv_id_assoc, whisker_exchange_assoc] },
      ⟨rightModIsoMk (Iso.refl P.X) ((Category.comp_id _).trans
        (h.trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm))⟩⟩⟩

end ChangeAlgebra

section Comp

variable {M N P : Type*} [Category M] [Category N] [Category P] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N] [MonoidalLeftAction C P]

/-- A composite of module functors is a module functor. -/
@[instance_reducible]
def compLeftLinear (F : M ⥤ N) (K : N ⥤ P) [F.LeftLinear C] [K.LeftLinear C] :
    (F ⋙ K).LeftLinear C :=
  Canon.leftLinearOfIso
    (fun c m => Functor.LeftLinear.μₗIso K c (F.obj m) ≪≫ K.mapIso (Functor.LeftLinear.μₗIso F c m))
    (fun f m => by simp [← Functor.map_comp])
    (fun c _ _ g => by simp [← Functor.map_comp])
    (fun c c' m => by
      change (μₗ K (c ⊗ c') (F.obj m) ≫ K.map (μₗ F (c ⊗ c') m)) ≫ K.map (F.map (αₗ c c' m).hom) = _
      rw [Category.assoc, ← K.map_comp, μₗ_associativity, K.map_comp, K.map_comp,
        μₗ_associativity_assoc]
      simp)
    (fun m => by simp [← Functor.map_comp])

/-- A natural transformation that respects the comparisons `c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` is one of module
functors. -/
theorem isLeftModuleTransformation_of_μₗ {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C]
    (t : F ⟶ G) (h : ∀ (c : C) (m : M), c ⊴ₗ t.app m ≫ μₗ G c m = μₗ F c m ≫ t.app (c ⊙ₗ m)) :
    NatTrans.IsLeftModuleTransformation C t := fun c m => by
  rw [← cancel_mono (μₗ G c m), Category.assoc, Category.assoc, h,
    Functor.LeftLinear.δₗ_comp_μₗ_assoc, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]

end Comp

section InternalHom

open Canon.InternalEnd

variable {M : Type u₁} [Category.{v₁} M] [MonoidalLeftAction C M] {m : M}

section Uniqueness

variable {U U' : M ⥤ C} (adj : actionRight C m ⊣ U) (adj' : actionRight C m ⊣ U')

/-- The comparison of two right adjoints respects the evaluations. -/
@[reassoc]
theorem rightAdjointUniq_ev (n : M) :
    (adj.rightAdjointUniq adj').hom.app n ⊵ₗ m ≫ ev adj' n = ev adj n :=
  Adjunction.rightAdjointUniq_hom_app_counit adj adj' n

/-- The comparison of two right adjoints respects the units of the algebras. -/
theorem one_rightAdjointUniq :
    one adj ≫ (adj.rightAdjointUniq adj').hom.app m = one adj' :=
  ext adj' (by rw [comp_actionHomLeft, Category.assoc, rightAdjointUniq_ev, one_ev, one_ev])

/-- The comparison of two right adjoints respects the comparisons with the action. -/
theorem tau_rightAdjointUniq (c : C) (n : M) :
    tau adj c n ≫ (adj.rightAdjointUniq adj').hom.app (c ⊙ₗ n) =
      c ◁ (adj.rightAdjointUniq adj').hom.app n ≫ tau adj' c n :=
  ext adj' (by
    rw [comp_actionHomLeft, Category.assoc, rightAdjointUniq_ev, tau_ev, comp_actionHomLeft,
      Category.assoc, tau_ev, whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp, rightAdjointUniq_ev])

/-- The comparison of two right adjoints respects the actions of the algebras. -/
theorem act_rightAdjointUniq (n : M) :
    act adj n ≫ (adj.rightAdjointUniq adj').hom.app n =
      ((adj.rightAdjointUniq adj').hom.app n ⊗ₘ (adj.rightAdjointUniq adj').hom.app m) ≫
        act adj' n :=
  ext adj' (by
    rw [comp_actionHomLeft, Category.assoc, rightAdjointUniq_ev, act_ev, comp_actionHomLeft,
      Category.assoc, act_ev, MonoidalCategory.tensorHom_def, comp_actionHomLeft, Category.assoc,
      whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp_assoc, rightAdjointUniq_ev, ← action_exchange_assoc,
      rightAdjointUniq_ev])

end Uniqueness

variable [HasInternalHom C M] {U : M ⥤ C} (adj : actionRight C m ⊣ U)

/-- The action of the internal endomorphisms of `m` on the internal Hom is the official
composition. -/
theorem act_internalHomAdjunction (n : M) :
    act (internalHomAdjunction C m) n = internalHomMul C m m n :=
  ext (internalHomAdjunction C m) ((act_ev _ n).trans (transpose_ev (internalHomAdjunction C m)
    (a := (internalHomFunctor C m).obj n ⊗ (internalHomFunctor C m).obj m) _).symm)

/-- The official comparison of the internal Hom with the action is the one of the proofs. -/
theorem μₗ_internalHomFunctor (c : C) (n : M) :
    μₗ (internalHomFunctor C m) c n = tau (internalHomAdjunction C m) c n :=
  ext (internalHomAdjunction C m) ((transpose_ev (internalHomAdjunction C m)
    (a := c ⊗ (internalHomFunctor C m).obj n) _).trans (tau_ev _ c n).symm)

/-- The algebra `U m` is isomorphic to the official algebra `Hom(m, m)`. -/
def algIso : (alg adj).X ≅ (internalHomFunctor C m).obj m :=
  (adj.rightAdjointUniq (internalHomAdjunction C m)).app m

instance : IsMonHom (algIso adj).hom where
  one_hom := one_rightAdjointUniq adj (internalHomAdjunction C m)
  mul_hom := (act_rightAdjointUniq adj (internalHomAdjunction C m) m).trans
    (congrArg (_ ≫ ·) (act_internalHomAdjunction m))

/-- **The functor `U` to right modules is the official functor `Hom(m, -)`**, for every right
adjoint `U` of acting on `m`. -/
def toModulesIso : toModules adj ⋙ changeAlgebra (algIso adj) ≅ internalHomModFunctor C m :=
  let φ := adj.rightAdjointUniq (internalHomAdjunction C m)
  NatIso.ofComponents
    (fun n => rightModIsoMk (φ.app n) (by
      change (U.obj n ◁ φ.inv.app m ≫ act adj n) ≫ φ.hom.app n =
        φ.hom.app n ▷ (internalHomFunctor C m).obj m ≫ internalHomMul C m m n
      rw [Category.assoc, act_rightAdjointUniq, act_internalHomAdjunction,
        MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
        ← whiskerLeft_comp_assoc, Iso.inv_hom_id_app, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]))
    fun g => Mod.hom_ext _ _ (φ.hom.naturality g)

variable [RigidCategory C]

/-- **The structures of module functors agree**: the isomorphism of `U` with the official functor
`Hom(m, -)` is one of module functors. -/
theorem isLeftModuleTransformation_toModulesIso :
    letI := toModulesLeftLinear adj
    letI := compLeftLinear (C := C) (toModules adj) (changeAlgebra (algIso adj))
    letI := internalHomModFunctorLeftLinear C m
    NatTrans.IsLeftModuleTransformation C (toModulesIso adj).hom := by
  let := toModulesLeftLinear adj
  let := compLeftLinear (C := C) (toModules adj) (changeAlgebra (algIso adj))
  let := internalHomModFunctorLeftLinear C m
  refine isLeftModuleTransformation_of_μₗ _ fun c n => Mod.hom_ext _ _ ?_
  change c ◁ (adj.rightAdjointUniq (internalHomAdjunction C m)).hom.app n ≫
      μₗ (internalHomFunctor C m) c n =
    (𝟙 _ ≫ (lineator adj c n).hom) ≫
      (adj.rightAdjointUniq (internalHomAdjunction C m)).hom.app (c ⊙ₗ n)
  rw [Category.id_comp, lineator_hom, tau_rightAdjointUniq, μₗ_internalHomFunctor]

end InternalHom

end Published2.Links.ModuleCategory

end
