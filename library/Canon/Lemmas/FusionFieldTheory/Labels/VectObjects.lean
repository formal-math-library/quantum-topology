/-
Bimodule functors out of the regular bimodule category of vector spaces are objects.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Vect

/-!
# Objects of bimodule categories over vector spaces

For a finite bimodule category `M` over `Vect` on both sides, a bimodule functor from `Vect` to
`M` is determined by its value at the one-dimensional space, and every object of `M` is such a
value.  So the bimodule functors `Vect ⟶ M` are the objects of `M`.

* `FusionFieldTheory.δₗ_natTrans_vect`: natural transformations of bimodule functors commute
  with an action of `Vect` from the left.
* `FusionFieldTheory.isBimoduleTransformation_vect`: between bimodule functors of bimodule
  categories over `Vect`, every natural transformation is a bimodule transformation.
* `FusionFieldTheory.exists_swap_vect`: the two actions of `Vect` on one object agree, by exactly
  one natural isomorphism compatible with the units; it is compatible with the associators.
* `FusionFieldTheory.evalUnit`, `FusionFieldTheory.isEquivalence_evalUnit_vect`: evaluation at
  the unit object, an equivalence from the bimodule functors `Vect ⟶ M` to `M`.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.FinTensorCat (vect)
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- The value at the unit object, on the bimodule functors out of a regular bimodule category. -/
def evalUnit {C : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C C) :
    (FinBimodCat.regular C ⟶ M) ⥤ M.carrier where
  obj f := f.toFunctor.obj (𝟙_ C.carrier)
  map η := η.1.app (𝟙_ C.carrier)

section OverVect

section Unit

variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
  {G G' : (vect k).carrier ⥤ L}

/-- Families natural in a vector space, out of a right exact linear functor, agree if they agree
at the one-dimensional space. -/
theorem eq_of_naturality_vect (hG : IsRightExactLinear k G)
    {a b : ∀ V : (vect k).carrier, G.obj V ⟶ G'.obj V}
    (ha : ∀ {V V' : (vect k).carrier} (g : V ⟶ V'), G.map g ≫ a V' = a V ≫ G'.map g)
    (hb : ∀ {V V' : (vect k).carrier} (g : V ⟶ V'), G.map g ≫ b V' = b V ≫ G'.map g)
    (h : a (𝟙_ (vect k).carrier) = b (𝟙_ (vect k).carrier)) (V : (vect k).carrier) :
    a V = b V :=
  FiniteModules.eq_of_naturality_of_unit hG ha hb h V

/-- A morphism between the values at the one-dimensional space of right exact linear functors
extends to a natural transformation. -/
theorem exists_natTrans_vect (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (φ : G.obj (𝟙_ (vect k).carrier) ⟶ G'.obj (𝟙_ (vect k).carrier)) :
    ∃ θ : G ⟶ G', θ.app (𝟙_ (vect k).carrier) = φ :=
  FiniteModules.exists_natTrans_app_unit hG hG' φ

/-- A natural transformation out of a right exact linear functor of vector spaces is determined
by its value at the one-dimensional space. -/
theorem natTrans_ext_vect (hG : IsRightExactLinear k G) {θ θ' : G ⟶ G'}
    (h : θ.app (𝟙_ (vect k).carrier) = θ'.app (𝟙_ (vect k).carrier)) : θ = θ' :=
  NatTrans.ext (funext (eq_of_naturality_vect hG (fun g => θ.naturality g)
    (fun g => θ'.naturality g) h))

end Unit

/-- Every natural transformation between functors of bimodule categories from `Vect` commutes
with the action of vector spaces. -/
theorem δₗ_natTrans_vect {D : FinTensorCat.{w, w, w + 1} k} {N M : FinBimodCat k (vect k) D}
    {f g : N ⟶ M} (θ : f.toFunctor ⟶ g.toFunctor) (c : (vect k).carrier) (m : N.carrier) :
    δₗ f.toFunctor c m ≫ c ⊴ₗ θ.app m = θ.app (c ⊙ₗ m) ≫ δₗ g.toFunctor c m := by
  refine eq_of_naturality_vect
    (G := (MonoidalLeftAction.curriedAction (vect k).carrier N.carrier).flip.obj m ⋙
      f.toFunctor)
    (G' := (MonoidalLeftAction.curriedAction (vect k).carrier M.carrier).flip.obj
      (g.toFunctor.obj m))
    ((N.leftAction_bilinear.2 m).comp f.isRightExactLinear)
    (a := fun c => δₗ f.toFunctor c m ≫ c ⊴ₗ θ.app m)
    (b := fun c => θ.app (c ⊙ₗ m) ≫ δₗ g.toFunctor c m)
    (fun {c c'} h => ?_) (fun {c c'} h => ?_) ?_ c
  · change f.toFunctor.map (h ⊵ₗ m) ≫ δₗ f.toFunctor c' m ≫ c' ⊴ₗ θ.app m =
      (δₗ f.toFunctor c m ≫ c ⊴ₗ θ.app m) ≫ h ⊵ₗ g.toFunctor.obj m
    rw [δₗ_naturality_left_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · change f.toFunctor.map (h ⊵ₗ m) ≫ θ.app (c' ⊙ₗ m) ≫ δₗ g.toFunctor c' m =
      (θ.app (c ⊙ₗ m) ≫ δₗ g.toFunctor c m) ≫ h ⊵ₗ g.toFunctor.obj m
    rw [θ.naturality_assoc, δₗ_naturality_left, Category.assoc]
  · change δₗ f.toFunctor (𝟙_ (vect k).carrier) m ≫
        (𝟙_ (vect k).carrier) ⊴ₗ θ.app m =
      θ.app ((𝟙_ (vect k).carrier) ⊙ₗ m) ≫ δₗ g.toFunctor (𝟙_ (vect k).carrier) m
    rw [← cancel_mono (λₗ[(vect k).carrier] (g.toFunctor.obj m)).hom]
    simp

/-- Every natural transformation between bimodule functors of bimodule categories over `Vect` is
a bimodule transformation. -/
theorem isBimoduleTransformation_vect {N M : FinBimodCat k (vect k) (vect k)} {f g : N ⟶ M}
    (θ : f.toFunctor ⟶ g.toFunctor) :
    IsBimoduleTransformation (vect k).carrier (vect k).carrier θ := by
  constructor
  · exact fun c m => δₗ_natTrans_vect θ c m
  · intro m c
    refine eq_of_naturality_vect
      (G := (MonoidalRightAction.curriedAction (vect k).carrier N.carrier).flip.obj m ⋙
        f.toFunctor)
      (G' := (MonoidalRightAction.curriedAction (vect k).carrier M.carrier).flip.obj
        (g.toFunctor.obj m))
      ((N.rightAction_bilinear.2 m).comp f.isRightExactLinear)
      (a := fun c => δᵣ f.toFunctor m c ≫ θ.app m ⊵ᵣ c)
      (b := fun c => θ.app (m ⊙ᵣ c) ≫ δᵣ g.toFunctor m c)
      (fun {c c'} h => ?_) (fun {c c'} h => ?_) ?_ c
    · change f.toFunctor.map (m ⊴ᵣ h) ≫ δᵣ f.toFunctor m c' ≫ θ.app m ⊵ᵣ c' =
        (δᵣ f.toFunctor m c ≫ θ.app m ⊵ᵣ c) ≫ g.toFunctor.obj m ⊴ᵣ h
      rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange, Category.assoc]
    · change f.toFunctor.map (m ⊴ᵣ h) ≫ θ.app (m ⊙ᵣ c') ≫ δᵣ g.toFunctor m c' =
        (θ.app (m ⊙ᵣ c) ≫ δᵣ g.toFunctor m c) ≫ g.toFunctor.obj m ⊴ᵣ h
      rw [θ.naturality_assoc, δᵣ_naturality_right, Category.assoc]
    · change δᵣ f.toFunctor m (𝟙_ (vect k).carrier) ≫
          θ.app m ⊵ᵣ (𝟙_ (vect k).carrier) =
        θ.app (m ⊙ᵣ 𝟙_ (vect k).carrier) ≫ δᵣ g.toFunctor m (𝟙_ (vect k).carrier)
      rw [← cancel_mono (ρᵣ[(vect k).carrier] (g.toFunctor.obj m)).hom]
      simp

/-- The two actions of `Vect` on one object of a bimodule category over `Vect` agree, by a natural
isomorphism that is the comparison of the unit isomorphisms at the one-dimensional space and is
compatible with the associators. -/
theorem exists_swap_vect (M : FinBimodCat k (vect k) (vect k))
    (m : M.carrier) :
    ∃ σ : ∀ d : (vect k).carrier, d ⊙ₗ m ≅ m ⊙ᵣ d,
      (σ (𝟙_ (vect k).carrier)).hom =
          (λₗ[(vect k).carrier] m).hom ≫ (ρᵣ[(vect k).carrier] m).inv ∧
      (∀ {d d' : (vect k).carrier} (h : d ⟶ d'),
          h ⊵ₗ m ≫ (σ d').hom = (σ d).hom ≫ m ⊴ᵣ h) ∧
        ∀ d d' : (vect k).carrier, (σ (d ⊗ d')).hom ≫ (αᵣ m d d').hom =
          (αₗ d d' m).hom ≫ d ⊴ₗ (σ d').hom ≫
            (BimoduleCategory.middleAssocIso d m d').inv ≫ (σ d).hom ⊵ᵣ d' := by
  obtain ⟨θ, hθ⟩ := exists_natTrans_vect (M.leftAction_bilinear.2 m)
    (M.rightAction_bilinear.2 m)
    ((λₗ[(vect k).carrier] m).hom ≫ (ρᵣ[(vect k).carrier] m).inv)
  obtain ⟨θ', hθ'⟩ := exists_natTrans_vect (M.rightAction_bilinear.2 m)
    (M.leftAction_bilinear.2 m)
    ((ρᵣ[(vect k).carrier] m).hom ≫ (λₗ[(vect k).carrier] m).inv)
  let t : ∀ d : (vect k).carrier, d ⊙ₗ m ⟶ m ⊙ᵣ d := fun d => θ.app d
  let t' : ∀ d : (vect k).carrier, m ⊙ᵣ d ⟶ d ⊙ₗ m := fun d => θ'.app d
  have ht : t (𝟙_ (vect k).carrier) =
      (λₗ[(vect k).carrier] m).hom ≫ (ρᵣ[(vect k).carrier] m).inv := hθ
  have ht' : t' (𝟙_ (vect k).carrier) =
      (ρᵣ[(vect k).carrier] m).hom ≫ (λₗ[(vect k).carrier] m).inv := hθ'
  have hn : ∀ {d d' : (vect k).carrier} (h : d ⟶ d'),
      h ⊵ₗ m ≫ t d' = t d ≫ m ⊴ᵣ h :=
    fun h => θ.naturality h
  have hn' : ∀ {d d' : (vect k).carrier} (h : d ⟶ d'),
      m ⊴ᵣ h ≫ t' d' = t' d ≫ h ⊵ₗ m :=
    fun h => θ'.naturality h
  clear_value t t'
  have i₁ : ∀ d, t d ≫ t' d = 𝟙 _ := eq_of_naturality_vect (M.leftAction_bilinear.2 m)
    (G' := (MonoidalLeftAction.curriedAction (vect k).carrier M.carrier).flip.obj m)
    (a := fun d => t d ≫ t' d) (b := fun d => 𝟙 (d ⊙ₗ m))
    (fun h => show h ⊵ₗ m ≫ t _ ≫ t' _ = (t _ ≫ t' _) ≫ h ⊵ₗ m by
      rw [reassoc_of% (hn h), hn', Category.assoc])
    (fun h => (Category.comp_id _).trans (Category.id_comp _).symm)
    (show t (𝟙_ (vect k).carrier) ≫ t' (𝟙_ (vect k).carrier) = 𝟙 _ by simp [ht, ht'])
  have i₂ : ∀ d, t' d ≫ t d = 𝟙 _ := eq_of_naturality_vect (M.rightAction_bilinear.2 m)
    (G' := (MonoidalRightAction.curriedAction (vect k).carrier M.carrier).flip.obj m)
    (a := fun d => t' d ≫ t d) (b := fun d => 𝟙 (m ⊙ᵣ d))
    (fun h => show m ⊴ᵣ h ≫ t' _ ≫ t _ = (t' _ ≫ t _) ≫ m ⊴ᵣ h by
      rw [reassoc_of% (hn' h), hn, Category.assoc])
    (fun h => (Category.comp_id _).trans (Category.id_comp _).symm)
    (show t' (𝟙_ (vect k).carrier) ≫ t (𝟙_ (vect k).carrier) = 𝟙 _ by simp [ht, ht'])
  refine ⟨fun d => ⟨t d, t' d, i₁ d, i₂ d⟩, ht, hn, fun d d' => ?_⟩
  refine eq_of_naturality_vect
    (((vect k).tensor_bilinear.1 d).comp (M.leftAction_bilinear.2 m))
    (G' := (MonoidalRightAction.curriedAction (vect k).carrier M.carrier).flip.obj (m ⊙ᵣ d))
    (a := fun d' => t (d ⊗ d') ≫ (αᵣ m d d').hom)
    (b := fun d' => (αₗ d d' m).hom ≫ d ⊴ₗ t d' ≫
      (BimoduleCategory.middleAssocIso d m d').inv ≫ t d ⊵ᵣ d')
    (fun {W W'} h => ?_) (fun {W W'} h => ?_) ?_ d'
  · change (d ◁ h) ⊵ₗ m ≫ t (d ⊗ W') ≫ (αᵣ m d W').hom =
      (t (d ⊗ W) ≫ (αᵣ m d W).hom) ≫ (m ⊙ᵣ d) ⊴ᵣ h
    rw [reassoc_of% (hn (d ◁ h))]
    simp
  · change (d ◁ h) ⊵ₗ m ≫ (αₗ d W' m).hom ≫ d ⊴ₗ t W' ≫
        (BimoduleCategory.middleAssocIso d m W').inv ≫ t d ⊵ᵣ W' =
      ((αₗ d W m).hom ≫ d ⊴ₗ t W ≫ (BimoduleCategory.middleAssocIso d m W).inv ≫
        t d ⊵ᵣ W) ≫ (m ⊙ᵣ d) ⊴ᵣ h
    have hmid : d ⊴ₗ (m ⊴ᵣ h) ≫ (BimoduleCategory.middleAssocIso d m W').inv =
        (BimoduleCategory.middleAssocIso d m W).inv ≫ (d ⊙ₗ m) ⊴ᵣ h := by
      have hh := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 d) (𝟙 m) h
      simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom] at hh
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hh]
    have hα : (d ◁ h) ⊵ₗ m ≫ (αₗ d W' m).hom = (αₗ d W m).hom ≫ d ⊴ₗ (h ⊵ₗ m) := by
      simp
    rw [reassoc_of% hα, ← MonoidalLeftAction.actionHomRight_comp_assoc, hn,
      MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% hmid,
      MonoidalRightAction.action_exchange]
    simp only [Category.assoc]
  · change t (d ⊗ 𝟙_ (vect k).carrier) ≫ (αᵣ m d (𝟙_ (vect k).carrier)).hom =
      (αₗ d (𝟙_ (vect k).carrier) m).hom ≫ d ⊴ₗ t (𝟙_ (vect k).carrier) ≫
        (BimoduleCategory.middleAssocIso d m (𝟙_ (vect k).carrier)).inv ≫
          t d ⊵ᵣ (𝟙_ (vect k).carrier)
    have htri := BimoduleCategory.triangle_right (D := (vect k).carrier) d m
    rw [ht, ← cancel_mono (ρᵣ (m ⊙ᵣ d)).hom]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← MonoidalRightAction.actionUnitIso_hom_naturality, ← reassoc_of% htri,
      Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc,
      ← MonoidalRightAction.actionHom_rightUnitor, ← hn,
      ← MonoidalLeftAction.rightUnitor_actionHom_assoc]

/-- The bimodule functors from `Vect` to a bimodule category `M` over `Vect` are the objects of
`M`, by evaluation at the one-dimensional space. -/
theorem isEquivalence_evalUnit_vect (M : FinBimodCat k (vect k) (vect k)) :
    (evalUnit M).IsEquivalence where
  faithful := ⟨fun {f g} η θ h => by
    apply BimoduleFunctor.hom_ext
    exact natTrans_ext_vect f.isRightExactLinear h⟩
  full := ⟨fun {f g} φ => by
    obtain ⟨θ, hθ⟩ := exists_natTrans_vect f.isRightExactLinear
      g.isRightExactLinear φ
    exact ⟨⟨θ, isBimoduleTransformation_vect θ⟩, hθ⟩⟩
  essSurj := ⟨fun m => by
    obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ := exists_swap_vect M m
    let e : ∀ U d : (vect k).carrier, (U ⊗ d) ⊙ₗ m ≅ (U ⊙ₗ m) ⊙ᵣ d := fun U d =>
      αₗ U d m ≪≫
        ((MonoidalLeftAction.curriedAction (vect k).carrier M.carrier).obj U).mapIso
          (σ d) ≪≫
        (BimoduleCategory.middleAssocIso U m d).symm
    have he : ∀ U d, (e U d).hom = (αₗ U d m).hom ≫ U ⊴ₗ (σ d).hom ≫
        (BimoduleCategory.middleAssocIso U m d).inv := fun U d => rfl
    clear_value e
    let F : (FinBimodCat.regular (vect k)).carrier ⥤ M.carrier :=
      MonoidalLeftAction.actionRight (vect k).carrier m
    let l : F.LeftLinear (vect k).carrier :=
      actionRightLinear (vect k).carrier m
    let r : F.RightLinear (vect k).carrier :=
      rightLinearOfLineator F e ?_ ?_ ?_ ?_
    refine ⟨{ toFunctor := F, leftLinear := l, rightLinear := r,
              isRightExactLinear := M.leftAction_bilinear.2 m, middle := ?_ },
      ⟨λₗ[(vect k).carrier] m⟩⟩
    · intro (c : (vect k).carrier) (U : (vect k).carrier) (d : (vect k).carrier)
      change (α_ c U d).hom ⊵ₗ m ≫ (αₗ c (U ⊗ d) m).hom ≫ c ⊴ₗ (e U d).hom =
        (e (c ⊗ U) d).hom ≫ (αₗ c U m).hom ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso c (U ⊙ₗ m) d).hom
      have hq := BimoduleCategory.pentagon_left (C := (vect k).carrier) c U m d
      rw [he, he, ← cancel_mono (c ⊴ₗ (BimoduleCategory.middleAssocIso U m d).hom)]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [hq]
      simp
    · intro (U : (vect k).carrier) (d : (vect k).carrier) (d' : (vect k).carrier) h
      change (U ◁ h) ⊵ₗ m ≫ (e U d').hom = (e U d).hom ≫ (U ⊙ₗ m) ⊴ᵣ h
      have hmid : U ⊴ₗ (m ⊴ᵣ h) ≫ (BimoduleCategory.middleAssocIso U m d').inv =
          (BimoduleCategory.middleAssocIso U m d).inv ≫ (U ⊙ₗ m) ⊴ᵣ h := by
        have hh := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 U) (𝟙 m) h
        simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
          MonoidalRightAction.id_actionHom] at hh
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hh]
      have hα : (U ◁ h) ⊵ₗ m ≫ (αₗ U d' m).hom = (αₗ U d m).hom ≫ U ⊴ₗ (h ⊵ₗ m) := by
        simp
      rw [he, he, reassoc_of% hα, ← MonoidalLeftAction.actionHomRight_comp_assoc, hσ₂,
        MonoidalLeftAction.actionHomRight_comp_assoc, hmid]
      simp only [Category.assoc]
    · intro (U : (vect k).carrier) (U' : (vect k).carrier) (h : U ⟶ U')
        (d : (vect k).carrier)
      change (h ▷ d) ⊵ₗ m ≫ (e U' d).hom = (e U d).hom ≫ (h ⊵ₗ m) ⊵ᵣ d
      have hh := BimoduleCategory.middleAssocIso_hom_naturality h (𝟙 m) (𝟙 d)
      simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.id_actionHomLeft] at hh
      have hmid : h ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso U' m d).inv =
          (BimoduleCategory.middleAssocIso U m d).inv ≫ (h ⊵ₗ m) ⊵ᵣ d := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hh]
      have hα : (h ▷ d) ⊵ₗ m ≫ (αₗ U' d m).hom = (αₗ U d m).hom ≫ h ⊵ₗ (d ⊙ₗ m) := by
        simp
      rw [he, he, reassoc_of% hα, ← MonoidalLeftAction.action_exchange_assoc, hmid]
      simp only [Category.assoc]
    · intro (U : (vect k).carrier) (d : (vect k).carrier) (d' : (vect k).carrier)
      change (e U (d ⊗ d')).hom ≫ (αᵣ (U ⊙ₗ m) d d').hom =
        (α_ U d d').inv ⊵ₗ m ≫ (e (U ⊗ d) d').hom ≫ (e U d).hom ⊵ᵣ d'
      have hp := BimoduleCategory.pentagon_right (D := (vect k).carrier) U m d d'
      have hq := BimoduleCategory.pentagon_left (C := (vect k).carrier) U d m d'
      have hs := MonoidalLeftAction.associator_actionHom (C := (vect k).carrier) U d d' m
      have hn := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 U) (σ d).hom (𝟙 d')
      simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at hn
      -- the inverses of the middle associator
      have hp' : (BimoduleCategory.middleAssocIso U m (d ⊗ d')).inv ≫
          (αᵣ (U ⊙ₗ m) d d').hom = U ⊴ₗ (αᵣ m d d').hom ≫
            (BimoduleCategory.middleAssocIso U (m ⊙ᵣ d) d').inv ≫
              (BimoduleCategory.middleAssocIso U m d).inv ⊵ᵣ d' := by
        rw [Iso.inv_comp_eq, reassoc_of% hp]
        simp
      have hq' : (BimoduleCategory.middleAssocIso (U ⊗ d) m d').inv ≫
          (αₗ U d m).hom ⊵ᵣ d' = (αₗ U d (m ⊙ᵣ d')).hom ≫
            U ⊴ₗ (BimoduleCategory.middleAssocIso d m d').inv ≫
              (BimoduleCategory.middleAssocIso U (d ⊙ₗ m) d').inv := by
        rw [Iso.inv_comp_eq, ← reassoc_of% hq]
        simp
      have hn' : U ⊴ₗ ((σ d).hom ⊵ᵣ d') ≫
            (BimoduleCategory.middleAssocIso U (m ⊙ᵣ d) d').inv =
          (BimoduleCategory.middleAssocIso U (d ⊙ₗ m) d').inv ≫
            (U ⊴ₗ (σ d).hom) ⊵ᵣ d' := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hn]
      rw [he, he, he]
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [hp', ← MonoidalLeftAction.actionHomRight_comp_assoc, hσ₃, reassoc_of% hq',
        ← reassoc_of% hn']
      simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
        MonoidalLeftAction.tensor_actionHomRight]
      rw [← reassoc_of% hs, MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
      simp
    · intro (U : (vect k).carrier)
      change (e U (𝟙_ (vect k).carrier)).hom ≫ (ρᵣ (U ⊙ₗ m)).hom = (ρ_ U).hom ⊵ₗ m
      have htri := BimoduleCategory.triangle_right (D := (vect k).carrier) U m
      rw [he, hσ₁, MonoidalLeftAction.rightUnitor_actionHom, ← htri]
      simp⟩

end OverVect

end FusionFieldTheory
