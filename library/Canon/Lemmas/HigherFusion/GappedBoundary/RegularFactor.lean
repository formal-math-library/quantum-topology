/-
A bimodule category out of the endomorphisms of a module category.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.RegularHom
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.SecondEnd
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# A module category through a regular one

Let `Φ` be a finite tensor category and `G` a monoidal functor from `Φ` to the endomorphisms of a
`Vect`–`Ξ` bimodule category `N`, the first factor acting last, right exact linear at every object.
Then `N` with `c ⊙ₗ n = G c n` is a `Φ`–`Ξ` bimodule category `M`, and `N` is a composite of the
regular module category with `M` on which the functor induced by an endomorphism `f` of the
regular module category is `G (f 1)`.

* `HigherFusion.RegularFactor.bimodule`: the bimodule category.
* `HigherFusion.RegularFactor.exists_composite_regular`: the factorisation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory FusionFieldTheory.Dualizable
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace HigherFusion.RegularFactor

universe w

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [Field k] {Φ Ξ : FinTensorCat.{w, w, w + 1} k}
  {N : FinBimodCat k (FinTensorCat.vect k) Ξ}

variable (N) in
/-- The functor underlying an endomorphism, as a functor to endofunctors. -/
def underlying : (EndMonoidal N)ᴹᵒᵖ ⥤ (N.carrier ⥤ N.carrier)ᴹᵒᵖ where
  obj f := .mop (MonoidalOpposite.unmop f).toFunctor
  map η := Quiver.Hom.mop (Quiver.Hom.unmop η).1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of endomorphisms is composition of their functors. -/
instance monoidal_underlying : (underlying N).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
      μIso_hom_natural_right := fun Z f => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n =>
        (Category.comp_id _).trans (Category.id_comp _).symm))
      associativity := fun X Y Z => by
        apply MonoidalOpposite.hom_ext
        ext n
        simp [underlying, Bicategory.associator]
        erw [NatTrans.comp_app]
        repeat erw [MonoidalCategory.whiskerLeft_id]
        repeat erw [MonoidalCategory.id_whiskerRight]
        repeat erw [Category.id_comp]
        rfl
      left_unitality := fun X => by
        apply MonoidalOpposite.hom_ext
        ext n
        simp [underlying, Bicategory.rightUnitor]
        erw [MonoidalCategory.id_whiskerRight]
        repeat erw [Category.id_comp]
        rfl
      right_unitality := fun X => by
        apply MonoidalOpposite.hom_ext
        ext n
        simp [underlying, Bicategory.leftUnitor]
        erw [MonoidalCategory.whiskerLeft_id]
        repeat erw [Category.id_comp]
        rfl }

variable (G : Φ.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ) [G.Monoidal]

/-- The action `c ⊙ₗ n = G c n`. -/
@[reducible]
def action : MonoidalLeftAction Φ.carrier N.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (G ⋙ underlying N)

/-- The endomorphism by which an object acts. -/
abbrev actBy (c : Φ.carrier) : N ⟶ N :=
  MonoidalOpposite.unmop (G.obj c)

/-- A transformation of endomorphisms commutes with the lineators from the right. -/
theorem app_μᵣ {A B : N ⟶ N} (η : A ⟶ B) (m : N.carrier) (d : Ξ.carrier) :
    η.1.app m ⊵ᵣ d ≫ μᵣ B.toFunctor m d = μᵣ A.toFunctor m d ≫ η.1.app (m ⊙ᵣ d) := by
  rw [← cancel_epi (δᵣ A.toFunctor m d), ← Category.assoc, η.2.2 m d]
  simp

/-- The associator of the action is the comparison of `G`. -/
theorem action_assoc_hom (c c' : Φ.carrier) (m : N.carrier) :
    letI := action G
    (αₗ c c' m).hom = (Functor.OplaxMonoidal.δ G c c').unmop.1.app m := by
  exact Category.comp_id _

/-- The unitor of the action is the comparison of `G`. -/
theorem action_unit_hom (m : N.carrier) :
    letI := action G
    (MonoidalLeftAction.actionUnitIso (C := Φ.carrier) m).hom =
      (Functor.OplaxMonoidal.η G).unmop.1.app m := by
  exact Category.comp_id _

/-- The action commutes with the action from the right. -/
@[reducible]
def middle : @BimoduleCategory Φ.carrier _ _ Ξ.carrier _ _ N.carrier _ (action G) _ :=
  letI := action G
  { middleAssocIso := fun c n d =>
      { hom := μᵣ (actBy G c).toFunctor n d
        inv := δᵣ (actBy G c).toFunctor n d
        hom_inv_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _
        inv_hom_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _ }
    middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
      dsimp [MonoidalLeftAction.actionHom_def, action, underlying, actBy]
      rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
        μᵣ_naturality_right, μᵣ_naturality_left_assoc,
        ← Functor.map_comp]
      simp only [← Category.assoc]
      exact congrArg (· ≫ _) (app_μᵣ (MonoidalOpposite.unmop (G.map f)) m d)
    pentagon_left := fun c c' m d => by
      rw [action_assoc_hom, action_assoc_hom]
      exact app_μᵣ (Functor.OplaxMonoidal.δ G c c').unmop m d
    pentagon_right := fun c m d d' => μᵣ_associativity (actBy G c).toFunctor m d d'
    triangle_left := fun m d => by
      rw [action_unit_hom, action_unit_hom]
      exact (app_μᵣ (Functor.OplaxMonoidal.η G).unmop m d).symm.trans (Category.comp_id _)
    triangle_right := fun c m => (μᵣ_unitality (actBy G c).toFunctor m).symm }

/-- The evaluation of `G` at an object of `N`, as a functor of the acting object. -/
abbrev orbitAt (n : N.carrier) : Φ.carrier ⥤ N.carrier :=
  letI := action G
  (MonoidalLeftAction.curriedAction Φ.carrier N.carrier).flip.obj n

variable (hG : ∀ n : N.carrier, IsRightExactLinear k (orbitAt G n))

/-- `N` as a `Φ`–`Ξ` bimodule category through `G`. -/
@[reducible]
def bimodule : FinBimodCat k Φ Ξ :=
  letI := action G
  letI := middle G
  { carrier := N.carrier
    isFiniteAbelian := N.isFiniteAbelian
    leftAction_bilinear := ⟨fun c => (actBy G c).isRightExactLinear, hG⟩
    rightAction_bilinear := N.rightAction_bilinear }

/-- If `f m ≅ m' ⊙ᵣ β`, a functor induced by `f` and the identity sends `m ⊠ n` to
`m' ⊠ (β ⊙ₗ n)`, naturally and compatibly with the lineators from the right. -/
theorem exists_iso_of_isInduced {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
    {M₂ : FinBimodCat k B C} {Q : FinBimodCat k A C} (c : Composite M M₂ Q) {f : M ⟶ M}
    {H : Q ⟶ Q} (hH : c.IsInduced c f (𝟙 M₂) H) {m m' : M.carrier} {β : B.carrier}
    (ι : f.toFunctor.obj m ≅ m' ⊙ᵣ β) :
    ∃ θ : ∀ n : M₂.carrier, H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c.functor.functor.obj m').obj (β ⊙ₗ n),
      (∀ {n n' : M₂.carrier} (g : n ⟶ n'),
        H.toFunctor.map ((c.functor.functor.obj m).map g) ≫ (θ n').hom =
          (θ n).hom ≫ (c.functor.functor.obj m').map (β ⊴ₗ g)) ∧
      ∀ (n : M₂.carrier) (γ : C.carrier),
        H.toFunctor.map (δᵣ (c.functor.functor.obj m) n γ) ≫
            δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) γ ≫ (θ n).hom ⊵ᵣ γ =
          (θ (n ⊙ᵣ γ)).hom ≫
            (c.functor.functor.obj m').map (BimoduleCategory.middleAssocIso β n γ).inv ≫
              δᵣ (c.functor.functor.obj m') (β ⊙ₗ n) γ := by
  obtain ⟨eI, hnat, -, -, hright⟩ := hH
  let eI' : ∀ n : M₂.carrier, H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj (f.toFunctor.obj m)).obj n := fun n => eI m n
  refine ⟨fun n => eI' n ≪≫ (c.functor.functor.mapIso ι).app n ≪≫ c.functor.balancing m' β n,
    fun {n n'} g => ?_, fun n γ => ?_⟩
  · have h₁ : H.toFunctor.map ((c.functor.functor.obj m).map g) ≫ (eI' n').hom =
        (eI' n).hom ≫ (c.functor.functor.obj (f.toFunctor.obj m)).map g := by
      have h := hnat (𝟙 m) g
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp,
        Category.id_comp] at h
      exact h
    have h₂ := ((c.functor.functor.map ι.hom).naturality g).symm
    have h₃ : (c.functor.functor.obj (m' ⊙ᵣ β)).map g ≫ (c.functor.balancing m' β n').hom =
        (c.functor.balancing m' β n).hom ≫ (c.functor.functor.obj m').map (β ⊴ₗ g) := by
      have h := c.functor.balancing_naturality (𝟙 m') (𝟙 β) g
      rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def] at h
      simp only [MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.actionHomRight_id,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp, CategoryTheory.Functor.map_id,
        NatTrans.id_app] at h
      exact h
    exact ((CommSq.mk h₁.symm).horiz_comp
      ((CommSq.mk h₂).horiz_comp (CommSq.mk h₃.symm))).w.symm
  · have h₁ : H.toFunctor.map (δᵣ (c.functor.functor.obj m) n γ) ≫
          δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) γ ≫ (eI' n).hom ⊵ᵣ γ =
        (eI' (n ⊙ᵣ γ)).hom ≫ δᵣ (c.functor.functor.obj (f.toFunctor.obj m)) n γ := by
      refine (hright m n γ).trans (congrArg ((eI m (n ⊙ᵣ γ)).hom ≫ ·) ?_)
      exact (congrArg (· ≫ δᵣ (c.functor.functor.obj (f.toFunctor.obj m)) n γ)
        (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
    have h₂ := c.isBimoduleBalanced.2.1 ι.hom n γ
    have h₃ := c.isBimoduleBalanced.2.2.2.2 m' β n γ
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% h₁, ← reassoc_of% h₂, h₃]

/-- `N` is a composite of the regular module category with `bimodule G hG`, and an endomorphism
`f` of the regular module category acts on it as `G (f 1)`. -/
theorem exists_composite_regular :
    ∃ c : Composite (vectRegular Φ) (bimodule G hG) N,
      ∀ (f : vectRegular Φ ⟶ vectRegular Φ) (H : N ⟶ N), c.IsInduced c f (𝟙 _) H →
        Nonempty (H ≅ actBy G (f.toFunctor.obj (𝟙_ Φ.carrier))) := by
  obtain ⟨Q, ⟨c₀⟩⟩ := FinBimodCat.exists_composite (vectRegular Φ) (bimodule G hG)
  let u : Φ.carrier := 𝟙_ Φ.carrier
  let _ : Functor.RightLinear (c₀.functor.functor.obj u : N.carrier ⥤ Q.carrier) Ξ.carrier :=
    c₀.rightLinear u
  let e₀ : N ⟶ Q := ArrowModule.homOfRightLinear
    (c₀.functor.functor.obj u : N.carrier ⥤ Q.carrier) (c₀.functor.isRightExactBilinear.1 u)
  have he₀ : e₀.toFunctor.IsEquivalence := by
    obtain ⟨Φe, hΦe, ⟨ψ⟩⟩ := (isRelativeDeligneProduct_ofLeftAction
      (bimodule G hG).leftAction_bilinear N.isFiniteAbelian.abelian).exists_equivalence
        c₀.isRelativeDeligneProduct
    have i : Φe.functor ≅ e₀.toFunctor :=
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (MonoidalLeftAction.actionUnitNatIso Φ.carrier
          (bimodule G hG).carrier).symm Φe.functor ≪≫
        (BalancedFunctor.functorIso ψ).app u
    exact Functor.isEquivalence_of_iso i
  obtain ⟨U, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence e₀ he₀
  have hU : U.toFunctor.IsEquivalence :=
    isEquivalence_of_equivalence (Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η)
  let c := c₀.postcomp U hU
  let T := c.functor.functor
  let _ : Functor.RightLinear (T.obj u : N.carrier ⥤ N.carrier) Ξ.carrier := c.rightLinear u
  let e : N ⟶ N := ArrowModule.homOfRightLinear (T.obj u : N.carrier ⥤ N.carrier)
    (c.functor.isRightExactBilinear.1 u)
  -- the comparison of `c` at the unit is the one of `c₀` followed by `U`
  let κ : e.toFunctor ≅ (e₀ ≫ U).toFunctor := Iso.refl _
  have hκ : IsBimoduleTransformation (FinTensorCat.vect k).carrier Ξ.carrier κ.hom := by
    refine HigherFusion.ArrowModule.isBimoduleTransformation_of_right κ.hom fun n γ => ?_
    erw [MonoidalRightAction.id_actionHomLeft, Category.comp_id, Category.id_comp]
    rfl
  let ie : e ≅ 𝟙 N :=
    { hom := ⟨κ.hom, hκ⟩
      inv := ⟨κ.inv, IsBimoduleTransformation.of_hom_inv_id hκ κ.hom_inv_id κ.inv_hom_id⟩
      hom_inv_id := BimoduleFunctor.hom_ext κ.hom_inv_id
      inv_hom_id := BimoduleFunctor.hom_ext κ.inv_hom_id } ≪≫ η
  refine ⟨c, fun f H hH => ?_⟩
  let β : Φ.carrier := f.toFunctor.obj u
  obtain ⟨θ₀, hnat, hright⟩ := exists_iso_of_isInduced c hH (m := u) (m' := u) (β := β) (λ_ β).symm
  let θ : (e ≫ H).toFunctor ≅ (actBy G β ≫ e).toFunctor :=
    NatIso.ofComponents θ₀ fun {n n'} g => hnat g
  have hθ : IsBimoduleTransformation (FinTensorCat.vect k).carrier Ξ.carrier θ.hom := by
    refine HigherFusion.ArrowModule.isBimoduleTransformation_of_right θ.hom fun n γ => ?_
    exact (Category.assoc _ _ _).trans (hright n γ)
  let j : e ≫ H ≅ actBy G β ≫ e :=
    { hom := ⟨θ.hom, hθ⟩
      inv := ⟨θ.inv, IsBimoduleTransformation.of_hom_inv_id hθ θ.hom_inv_id θ.inv_hom_id⟩
      hom_inv_id := BimoduleFunctor.hom_ext θ.hom_inv_id
      inv_hom_id := BimoduleFunctor.hom_ext θ.inv_hom_id }
  exact ⟨(λ_ H).symm ≪≫ Bicategory.whiskerRightIso ie.symm H ≪≫ j ≪≫
    Bicategory.whiskerLeftIso (actBy G β) ie ≪≫ ρ_ (actBy G β)⟩

end HigherFusion.RegularFactor

end
