import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleMap

/-!
# Cyclic multimodules over isomorphic algebras

Cyclic multimodules over families of isomorphic algebras correspond to each other, also when the
duals of the ribbon category are chosen in another way
(`FurtherTheory.RTDefect.CyclicMultimodule.bijective_map_id`).
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect.CyclicMultimodule

variable {k : Type u} [CommRing k] {Obj : Type v} [Category.{w} Obj] [Preadditive Obj]
  [Linear k Obj] [MonoidalCategory Obj] [MonoidalPreadditive Obj] [MonoidalLinear k Obj]
  [BraidedCategory Obj] {θ : 𝟭 Obj ≅ 𝟭 Obj} {R R' : RightRigidCategory Obj}
  {h : @IsRibbon Obj _ _ _ R θ} {h' : @IsRibbon Obj _ _ _ R' θ}

variable (k R h) in
/-- A ribbon category with given duals. -/
abbrev withDuals : LinearRibbonCat.{v, w} k :=
  { Obj := Obj
    rightRigid := R
    twist := θ
    isRibbon := h }

variable {L : Type t} {alg alg' : L → Mon Obj} {n : ℕ} {list : Fin n → L × ℤˣ}

/-- Inverse morphisms of algebras are inverse to each other on the signed algebras. -/
theorem hom_signedMap_comp {e : ∀ x, alg' x ⟶ (𝟭 Obj).mapMon.obj (alg x)}
    {e' : ∀ x, alg x ⟶ (𝟭 Obj).mapMon.obj (alg' x)}
    (he : ∀ x, (e x).hom ≫ (e' x).hom = 𝟙 (alg' x).X) (a : L × ℤˣ) :
    (signedMap (B := withDuals k R h) (B' := withDuals k R' h') (𝟭 Obj) e a).hom ≫
      (signedMap (B := withDuals k R' h') (B' := withDuals k R h) (𝟭 Obj) e' a).hom =
        𝟙 (signedAlgebra (withDuals k R' h') alg' a).X := by
  obtain ⟨x, s⟩ := a
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact he x
  · exact he x

/-- The actions along a morphism of algebras and then along its inverse are the given ones. -/
theorem map_id_map_id {hθ hθ' : ∀ X, θ.hom.app ((𝟭 Obj).obj X) = (𝟭 Obj).map (θ.hom.app X)}
    {e : ∀ x, alg' x ⟶ (𝟭 Obj).mapMon.obj (alg x)} {e' : ∀ x, alg x ⟶ (𝟭 Obj).mapMon.obj (alg' x)}
    (he : ∀ x, (e x).hom ≫ (e' x).hom = 𝟙 (alg' x).X)
    (M : CyclicMultimodule (withDuals k R' h') alg' list) :
    ((M.map (B' := withDuals k R h) (𝟭 Obj) hθ e').map (B' := withDuals k R' h') (𝟭 Obj) hθ' e :
      CyclicMultimodule (withDuals k R' h') alg' list) = M := by
  refine ext' rfl (heq_of_eq (funext fun i => funext fun a => funext fun ha =>
    ModObj.ext _ _ ?_)) (heq_of_eq rfl)
  subst ha
  let A : Obj := (signedAlgebra (withDuals k R h) alg (list i)).X
  let A' : Obj := (signedAlgebra (withDuals k R' h') alg' (list i)).X
  let X : Obj := M.obj
  let f : A' ⟶ A :=
    (signedMap (B := withDuals k R h) (B' := withDuals k R' h') (𝟭 Obj) e (list i)).hom
  let f' : A ⟶ A' :=
    (signedMap (B := withDuals k R' h') (B' := withDuals k R h) (𝟭 Obj) e' (list i)).hom
  let a : A' ⊗ X ⟶ X := (M.act i rfl).smul
  have hf : f ≫ f' = 𝟙 A' := hom_signedMap_comp he (list i)
  change f ▷ X ≫ 𝟙 (A ⊗ X) ≫ f' ▷ X ≫ 𝟙 (A' ⊗ X) ≫ a = a
  rw [Category.id_comp, Category.id_comp, ← comp_whiskerRight_assoc, hf, id_whiskerRight,
    Category.id_comp]

/-- **Multimodules over isomorphic algebras** correspond to each other. -/
theorem bijective_map_id {hθ : ∀ X, θ.hom.app ((𝟭 Obj).obj X) = (𝟭 Obj).map (θ.hom.app X)}
    (e : ∀ x, alg' x ≅ (𝟭 Obj).mapMon.obj (alg x)) :
    Function.Bijective fun M : CyclicMultimodule (withDuals k R h) alg list =>
      (M.map (B' := withDuals k R' h') (𝟭 Obj) hθ fun x => (e x).hom :
        CyclicMultimodule (withDuals k R' h') alg' list) := by
  let e' (x : L) : alg x ⟶ (𝟭 Obj).mapMon.obj (alg' x) :=
    Functor.mapMonIdIso.inv.app _ ≫ (e x).inv ≫ Functor.mapMonIdIso.inv.app _
  have he' (x : L) : (e' x).hom = (e x).inv.hom :=
    (Category.id_comp _).trans (Category.comp_id _)
  have h₁ (x : L) : (e' x).hom ≫ (e x).hom.hom = 𝟙 (alg x).X :=
    (congrArg (· ≫ (e x).hom.hom) (he' x)).trans (congrArg Mon.Hom.hom (e x).inv_hom_id)
  have h₂ (x : L) : (e x).hom.hom ≫ (e' x).hom = 𝟙 (alg' x).X :=
    (congrArg ((e x).hom.hom ≫ ·) (he' x)).trans (congrArg Mon.Hom.hom (e x).hom_inv_id)
  exact Function.bijective_iff_has_inverse.2 ⟨fun N => N.map (B' := withDuals k R h) (𝟭 Obj) hθ e',
    fun M => map_id_map_id (h := h') (h' := h) (hθ' := hθ) h₁ M, fun N => map_id_map_id h₂ N⟩

end FurtherTheory.RTDefect.CyclicMultimodule

end
