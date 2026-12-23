import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.UnionBases

/-!
# The inverse of a twist

The linear forms on the bimodules of an invertible twist form a twist.

## Main definitions

* `FurtherNotions.FlatTwist.inverse hT`: the twist of linear forms on the bimodules of the invertible
  twist `T`.
-/

open TopologicalSpace TensorProduct

noncomputable section

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

section

universe u

variable {T : FlatTwist.{u}} {S'' S' S : Supermanifold.{u}} {f : Hom S' S} {g : Hom S'' S'}
  {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
  {B'' : LineBordism Y₀'' Y₁''} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}

theorem mapForms_comp {φ : LineBordism.Map f B' B} {ψ : LineBordism.Map g B'' B'}
    (hφ : φ.IsFibrewise) (hψ : ψ.IsFibrewise) (h : (φ.comp ψ).IsFibrewise) (t : S''.space)
    (α : (T.forms B).fibre (f (g t))) :
    (T.mapForms h).app t α = (T.mapForms hψ).app t ((T.mapForms hφ).app (g t) α) := by
  refine ev_ext ((T.bijective_map h t).2.forall.2 fun x => (T.ev_map h t x α).trans ?_)
  refine Eq.trans ?_ (congrArg ((T.ev B'').app t · _) (T.map_comp hφ hψ h t x)).symm
  refine Eq.trans ?_ ((T.ev_map hψ t _ _).trans
    (congrArg ((T.onTarget hψ).app t) (T.ev_map hφ (g t) x α))).symm
  have e : Map.ofObject (φ.comp ψ).onTarget =
      (Map.ofObject φ.onTarget).comp (Map.ofObject ψ.onTarget) := Map.eq_of_onSource rfl
  exact T.map_map e (Map.isFibrewise_ofObject hφ.2.1)
    (Map.isFibrewise_ofObject hψ.2.1) (Map.isFibrewise_ofObject h.2.1) t
      ((T.ev B).app (f (g t)) x α)

theorem mapForms_flip (h : B.flip.IsFibrewise) (s : S.space) (α : (T.forms B).fibre s) :
    (T.mapForms h).app s α = (T.forms B).parity s α := by
  refine ev_ext ((T.bijective_map h s).2.forall.2 fun x => (T.ev_map h s x α).trans ?_)
  refine Eq.trans ?_ (congrArg ((T.ev B).app s · _) (T.map_flip h s x)).symm
  refine Eq.trans ?_ ((T.ev B).app_parity s x α)
  have e : Map.ofObject B.flip.onTarget = Y₁.refl.flip := Map.eq_of_onSource rfl
  exact (T.map_eq_map e (Map.isFibrewise_ofObject h.2.1)
    (isFibrewise_flip Y₁.refl) s ((T.ev B).app s x α)).trans
    (T.map_flip (isFibrewise_flip Y₁.refl) s ((T.ev B).app s x α))

end

/-- The twist of linear forms on the bimodules of an invertible twist. -/
def inverse {T : FlatTwist.{0}} (hT : T.IsInvertible) : FlatTwist.{0} where
  obj B := T.forms B
  map h := T.mapForms h
  bijective_map h t := (Map.dualEquiv (T.bijective_map h)
    (T.bijective_map (Map.isFibrewise_ofObject h.2.1)) (T.map_left h)
    (T.map_left (Map.isFibrewise_ofObject h.2.1)) t).bijective
  map_comp := mapForms_comp
  map_flip := mapForms_flip
  glue g := T.glueForms g
  surjective_glue g s := hT.surjective_glueForms g s
  ker_glue g s := hT.ker_glueForms g s
  glue_assoc a b c d h h' h'' _ := glueForms_assoc a b c d h h' h''
  map_glue g' g h₁ h₂ h e e' := T.map_glueForms g' g h₁ h₂ h e e'
  one Y := T.oneForms Y
  map_one h t := map_oneForms h t
  one_glue B _ := one_glueForms B
  glue_one B _ := glueForms_one B
  union w := T.unionForms w
  isTensorProduct_union w s := hT.isTensorProduct_unionForms w s
  union_comm w w' _ _ _ _ _ := unionForms_comm w w'
  union_assoc a b c d h h' h'' _ := unionForms_assoc a b c d h h' h''
  map_union w' w hφ hψ hχ h h' := map_unionForms w' w hφ hψ hχ h h'
  glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ _ α₂ _ _ β₁ _ _ :=
    glueForms_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ α₂ β₁
  existsUnique_smul_one hY _ := existsUnique_smul_oneForms hY
  one_union w h hY _ := one_unionForms w h hY

end FurtherNotions.FlatTwist

end
