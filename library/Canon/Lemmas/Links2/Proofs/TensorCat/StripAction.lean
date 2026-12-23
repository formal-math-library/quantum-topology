import Canon.Lemmas.TensorCat.BoundaryStrip.Profunctor
import Canon.Published2.TambaraStructure.HomProfunctor

/-!
# Strip actions are linear Tambara modules

The proofs let a tensor category `C` act on a profunctor with values in vector spaces, by a linear
map for every object of `C`. These actions are the official structures of a Tambara module on the
profunctor of the underlying sets for which `C` acts by linear maps. The action that belongs to a
lax module functor, and the lax module functor that belongs to an action, are the official ones.

## Main results

* `Published2.Links.StripAction.tambaraEquiv`: strip actions are the linear Tambara modules.
* `Published2.Links.StripAction.tambaraEquiv_homAction`: the action of a lax module functor.
* `Published2.Links.StripAction.toLax_eq`: the lax module functor of an action.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite TensorCat.BoundaryStrip

universe w v u v' u'

namespace Published2.Links.StripAction

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The profunctor of the underlying sets of a profunctor with values in vector spaces. -/
abbrev sets (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) : Mᵒᵖ ⥤ M ⥤ Type v :=
  P.flip ⋙ (Functor.whiskeringRight M _ _).obj (forget (ModuleCat.{v} k))

/-- **The strip actions of the proofs are the linear Tambara modules**: an action on a profunctor
`P` with values in vector spaces is an official structure of a Tambara module on the profunctor of
the underlying sets for which every object of `C` acts by linear maps. -/
def tambaraEquiv (P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k) :
    StripAction k C P ≃ {T : TambaraStructure C (sets P) // ∀ (x : C) (a b : M),
      IsLinearMap k (M := (P.obj a).obj (op b)) (M₂ := (P.obj (x ⊙ₗ a)).obj (op (x ⊙ₗ b)))
        (T.act x (a := b) (b := a))} where
  toFun S := ⟨{ act x b a e := S.σ x a b e
                act_map_left x _ _ f a e := S.σ_right x a f e
                act_map_right x b _ _ g e := S.σ_left x g b e
                act_slide h b a e := S.σ_slide h a b e
                act_tensor x y b a e := S.σ_tensor x y a b e
                act_unit {b a} e := S.σ_unit a b e }, fun x a b => (S.σ x a b).isLinear⟩
  invFun T :=
    { σ x a b := (T.2 x a b).mk' _
      σ_left x _ _ f _ e := T.1.act_map_right x f e
      σ_right x _ _ _ f e := T.1.act_map_left x f e
      σ_slide h _ _ e := T.1.act_slide h e
      σ_tensor x y _ _ e := T.1.act_tensor x y e
      σ_unit _ _ e := T.1.act_unit e }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The profunctor of a functor `F` is the official one. -/
theorem sets_comp_linearYoneda (F : M ⥤ M) :
    sets (F ⋙ linearYoneda k M) = TambaraStructure.homProfunctor F :=
  rfl

variable [Preadditive C] [Linear k C] [TensorCat.ActionLinear k C M]

/-- **The strip action of a lax module functor** in the proofs is its official Tambara module. -/
theorem tambaraEquiv_homAction (F : M ⥤ M) [F.LaxLeftLinear C] :
    (tambaraEquiv (F ⋙ linearYoneda k M) (homAction (C := C) F)).1 =
      TambaraStructure.ofLaxLeftLinear F :=
  rfl

omit [Preadditive C] [Linear k C] [TensorCat.ActionLinear k C M] in
/-- **The lax module functor of a strip action** in the proofs is the official one of its Tambara
module. -/
theorem toLax_eq {F : M ⥤ M} (S : StripAction k C (F ⋙ linearYoneda k M)) :
    S.toLax = TambaraStructure.toLaxLeftLinear (tambaraEquiv (F ⋙ linearYoneda k M) S).1 :=
  rfl

end Published2.Links.StripAction
