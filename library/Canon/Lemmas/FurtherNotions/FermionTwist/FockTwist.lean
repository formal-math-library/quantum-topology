import Canon.Lemmas.FurtherNotions.FermionTwist.CommonEnds
import Canon.Lemmas.FurtherNotions.FermionTwist.FlatTwist
import Canon.Lemmas.FurtherNotions.FermionTwist.FockSystem

/-!
# The twist of Fock spaces

## Main definitions

* `FurtherNotions.fockTwist`: the twist whose values are the Fock spaces of bordisms.
-/

open TopologicalSpace Set Filter Topology Supermanifold TensorProduct

noncomputable section

namespace FurtherNotions

open EndValues LineBordism

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S} {Y₀ Y₁ Y₂ : LineObject S}

section Gluing

variable {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

/-- The spinors on a glued bordism. -/
theorem isGlued (g : LineBordism.IsGluing g₁ g₂) (s : S.space) : IsGlued (endValues B₂ s)
    (endValues B₁ s) (endValues B s) (pullSpinors g.1.2 s) (pullSpinors g.1.1 s) where
  outgoing x := pullSpinors_comp g.1.2 B₂.isIsometricGerm_outgoing B.isIsometricGerm_outgoing
    g.2.1.2.1 s x
  middle x := pullSpinors_comm g.1.2 B₂.isIsometricGerm_incoming g.1.1 B₁.isIsometricGerm_outgoing
    g.2.1.2.2.symm s x
  incoming x := pullSpinors_comp g.1.1 B₁.isIsometricGerm_incoming B.isIsometricGerm_incoming
    g.2.1.1 s x
  existsUnique _ _ := existsUnique_glued g s

/-- The product of Fock spaces that belongs to a gluing. -/
def fockGlue (g : LineBordism.IsGluing g₁ g₂) :
    LocalSystem.Mul (fockSystem B₂) (fockSystem B₁) (fockSystem B) where
  app s := (isGlued g s).mul
  app_parity s x y := (isGlued g s).parity_mul x y
  app_move s := by
    filter_upwards [eventually_isIso_moveHom B₂ s, eventually_isIso_moveHom B₁ s,
      eventually_isIso_moveHom B s, eventually_move_pull g.1.1 s, eventually_move_pull g.1.2 s]
      with t h₂ h₁ h e₁ e₂ x y
    exact (isGlued g s).move_mul (isGlued g t) h₂ h₁ h rfl rfl rfl
      (LinearMap.ext fun x => (e₂ x).symm) (LinearMap.ext fun x => (e₁ x).symm) x y

end Gluing

section Union

variable {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
  {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D}

/-- The spinors on a disjoint union. -/
theorem isUnion_pullHom (w : φ.IsUnion ψ) (s : S.space) : (pullHom φ s).IsUnion (pullHom ψ s) where
  existsUnique := existsUnique_union w s
  existsUnique_outgoing := existsUnique_objectUnion w.2.1 s
  existsUnique_incoming := existsUnique_objectUnion w.1 s
  form_outgoing := pairing_union w.2.1 s
  form_incoming := pairing_union w.1 s
  outgoing_left := outgoingValue_pull φ s
  outgoing_right := outgoingValue_pull ψ s
  incoming_left := incomingValue_pull φ s
  incoming_right := incomingValue_pull ψ s

/-- The product of Fock spaces that belongs to a disjoint union. -/
def fockUnion (w : φ.IsUnion ψ) :
    LocalSystem.Mul (fockSystem B) (fockSystem C) (fockSystem D) where
  app s := (isUnion_pullHom w s).mul
  app_parity s x y := (isUnion_pullHom w s).parity_mul x y
  app_move s := by
    filter_upwards [eventually_isIso_moveHom B s, eventually_isIso_moveHom C s,
      eventually_isIso_moveHom D s, eventually_moveHom_pullHom φ s, eventually_moveHom_pullHom ψ s]
      with t h₁ h₂ h e₁ e₂ x y
    exact (isUnion_pullHom w s).move_mul (isUnion_pullHom w t) h₁ h₂ h e₁.symm e₂.symm x y

end Union

section Pull

variable {S'' : Supermanifold.{0}} {g : Supermanifold.Hom S'' S'} {Y₀' Y₁' Z₀' Z₁' : LineObject S'}
  {Y₀'' Y₁'' : LineObject S''} {Z₀ Z₁ : LineObject S} {B'' : LineBordism Y₀'' Y₁''}
  {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {C' : LineBordism Z₀' Z₁'}
  {C : LineBordism Z₀ Z₁}

theorem pullHom_comp {φ : LineBordism.Map f B' B} {ψ : LineBordism.Map g B'' B'}
    {χ : LineBordism.Map (f.comp g) B'' B} (e : φ.comp ψ = χ) (t : S''.space) :
    (pullHom ψ t).comp (pullHom φ (g t)) = pullHom χ t := by
  subst e
  exact Hom.ext
    (LinearMap.ext (pullSpinors_comp φ.isIsometric ψ.isIsometric (φ.comp ψ).isIsometric rfl t))
    (LinearMap.ext (pullSpinors_comp φ.onTarget.isIsometric ψ.onTarget.isIsometric
      (φ.comp ψ).onTarget.isIsometric rfl t))
    (LinearMap.ext (pullSpinors_comp φ.onSource.isIsometric ψ.onSource.isIsometric
      (φ.comp ψ).onSource.isIsometric rfl t))

theorem pullHom_comm {χ : LineBordism.Map f C' C} {a' : LineBordism.Map (.id S') B' C'}
    {a : LineBordism.Map (.id S) B C} {φ : LineBordism.Map f B' B} (e : χ.comp a' = a.comp φ)
    (t : S'.space) : (pullHom a' t).comp (pullHom χ t) = (pullHom φ t).comp (pullHom a (f t)) :=
  Hom.ext
    (LinearMap.ext (pullSpinors_comm χ.isIsometric a'.isIsometric a.isIsometric φ.isIsometric
      (congrArg LineBordism.Map.onFamily e) t))
    (LinearMap.ext (pullSpinors_comm χ.onTarget.isIsometric a'.onTarget.isIsometric
      a.onTarget.isIsometric φ.onTarget.isIsometric (congrArg (fun φ => φ.onTarget.germ) e) t))
    (LinearMap.ext (pullSpinors_comm χ.onSource.isIsometric a'.onSource.isIsometric
      a.onSource.isIsometric φ.onSource.isIsometric (congrArg (fun φ => φ.onSource.germ) e) t))

end Pull

theorem subsingleton_spinors {Y : LineFamily S} {A : Set Y.total.space} (h : A = ∅) (s : S.space) :
    Subsingleton (Spinors Y A s) :=
  ⟨fun _ _ => Subtype.ext (funext fun x => (h.subset x.1.2).elim)⟩

/-- The twist whose values are the Fock spaces of bordisms. -/
def fockTwist : FlatTwist.{0} where
  obj := fockSystem
  map := fockMap
  bijective_map h t := (isIso_pullHom h t).bijective_move
  map_comp hφ hψ _ t x :=
    ((isIso_pullHom hφ _).move_move (isIso_pullHom hψ t) (pullHom_comp rfl t) x).symm
  map_flip {_ _ _ B} _ s _ := Hom.move_neg (pullSpinors_flip B.flip.isIsometric s)
    (pullSpinors_flip B.flip.onTarget.isIsometric s)
    (pullSpinors_flip B.flip.onSource.isIsometric s) _
  glue := fockGlue
  surjective_glue g s := (isGlued g s).surjective_mul
  ker_glue g s := (isGlued g s).ker_mul (isGlued (isGluing_reflLeft _) s)
    (isGlued (isGluing_reflRight _) s) rfl
    (LinearMap.ext (pullSpinors_id (isGluing_reflLeft _).1.2 s))
    (LinearMap.ext (pullSpinors_id (isGluing_reflRight _).1.1 s))
  glue_assoc a b c d h₁ h₂ h₃ s x y z := (isGlued a s).mul_assoc (isGlued b s) (isGlued c s)
    (isGlued d s)
    (LinearMap.ext (pullSpinors_comp b.1.1 a.1.1 d.1.1 h₁ s))
    (LinearMap.ext (pullSpinors_comm b.1.1 a.1.2 d.1.2 c.1.1 h₂ s))
    (LinearMap.ext (pullSpinors_comp d.1.2 c.1.2 b.1.2 h₃.symm s)).symm z y x
  map_glue {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ₁ φ₂ φ} g' g h₁ h₂ h e₁ e₂ t x y :=
    (isGlued g _).move_mul (isGlued g' t) (isIso_pullHom h₂ t) (isIso_pullHom h₁ t)
      (isIso_pullHom h t) (congrArg (pullObject · t) (g'.onTarget_eq_onTarget g e₂))
      (congrArg (pullObject · t) (g'.onTarget_eq_onSource g e₁ e₂).symm)
      (congrArg (pullObject · t) (g'.onSource_eq_onSource g e₁))
      (LinearMap.ext (pullSpinors_comm φ.isIsometric g'.1.2 g.1.2 φ₂.isIsometric e₂ t))
      (LinearMap.ext (pullSpinors_comm φ.isIsometric g'.1.1 g.1.1 φ₁.isIsometric e₁ t)) x y
  one Y := ⟨fun _ => Fock.one _, fun s => continuous_subtype_val.continuousAt.eventually
    ((eventually_isIso_moveHom Y.refl s).mono fun _ h => h.move_one)⟩
  map_one h t := (isIso_pullHom h t).move_one
  one_glue B s x := (isGlued (isGluing_reflRight B) s).one_mul rfl
    (LinearMap.ext (pullSpinors_id (isGluing_reflRight _).1.1 s)) x
  glue_one B s x := (isGlued (isGluing_reflLeft B) s).mul_one rfl
    (LinearMap.ext (pullSpinors_id (isGluing_reflLeft _).1.2 s)) x
  union := fockUnion
  isTensorProduct_union w s := (isUnion_pullHom w s).isTensorProduct_mul
  union_comm w w' s _ _ _ _ := (isUnion_pullHom w s).mul_comm (isUnion_pullHom w' s)
  union_assoc a b c d h₁ h₂ h₃ s x y z := (isUnion_pullHom a s).mul_assoc (isUnion_pullHom b s)
    (isUnion_pullHom c s) (isUnion_pullHom d s) (pullHom_comp h₁ s) (pullHom_comm h₂ s)
    (pullHom_comp h₃.symm s).symm x y z
  map_union w' w hφ hψ hχ e e' t x y := (isUnion_pullHom w _).move_mul (isUnion_pullHom w' t)
    (isIso_pullHom hφ t) (isIso_pullHom hψ t) (isIso_pullHom hχ t) (pullHom_comm e t)
    (pullHom_comm e' t) x y
  glue_union {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a₁ b₁ a₂ b₂ a b} g g' k w₁ w₂ w e₁
      e₂ e₁' e₂' s x₂ _ _ y₁ _ _ hx hy := (isGlued g s).mul_union
    (isGlued g' s) (isGlued k s) (isUnion_pullHom w₁ s) (isUnion_pullHom w₂ s) (isUnion_pullHom w s)
    (congrArg (pullObject · s) (g.onTarget_eq_onTarget k e₂).symm)
    (congrArg (pullObject · s) (g.onTarget_eq_onSource k e₁ e₂).symm)
    (congrArg (pullObject · s) (g.onSource_eq_onSource k e₁))
    (congrArg (pullObject · s) (g'.onTarget_eq_onTarget k e₂').symm)
    (congrArg (pullObject · s) (g'.onTarget_eq_onSource k e₁' e₂').symm)
    (congrArg (pullObject · s) (g'.onSource_eq_onSource k e₁'))
    (LinearMap.ext (pullSpinors_comm a.isIsometric g.1.2 k.1.2 a₂.isIsometric e₂ s))
    (LinearMap.ext (pullSpinors_comm a.isIsometric g.1.1 k.1.1 a₁.isIsometric e₁ s))
    (LinearMap.ext (pullSpinors_comm b.isIsometric g'.1.2 k.1.2 b₂.isIsometric e₂' s))
    (LinearMap.ext (pullSpinors_comm b.isIsometric g'.1.1 k.1.1 b₁.isIsometric e₁' s))
    x₂ y₁ hx hy
  existsUnique_smul_one {_ Y} _ s x :=
    haveI := subsingleton_spinors ((core_refl Y).trans (range_eq_empty _)) s
    existsUnique_smul_one x
  one_union {_ Y _ _ _ _ _ _ _ _} w h _ s x :=
    haveI : Subsingleton (ObjectSpinors Y s) := subsingleton_spinors (range_eq_empty _) s
    (isUnion_pullHom w s).move_one_mul (isIso_pullHom h s) x

end FurtherNotions

end
