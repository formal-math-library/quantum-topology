import Canon.Lemmas.TensorCat.Suspension.RegularHom

/-!
# The regular module category is free on the unit

A module functor out of the regular module category is the same as an object of the target: the
value at the unit is an equivalence, an object `t` coming from the module functor `a ↦ t ⊙ a`. No
braiding is needed for this.

## Main results

* `FurtherTheory.DeloopingInclusion.actOn`: the module functor `a ↦ t ⊙ a`.
* `FurtherTheory.DeloopingInclusion.exists_app_one`: transformations are the morphisms of the
  values at the unit.
* `FurtherTheory.DeloopingInclusion.exists_isEquivalence_value`: the value at the unit is an
  equivalence.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction

open scoped MonoidalRightAction

open Functor.OplaxRightLinear

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherTheory.DeloopingInclusion

open TensorCat TensorCat.Suspension CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A] {T : CategoryTheory.SemisimpleModuleCat.{v, u} k A}

/-- The module functor `a ↦ t ⊙ a` out of the regular module category. -/
def actOn (t : T.carrier) : regular k A ⟶ T :=
  homMk ((curriedAction A T.carrier).flip.obj t) (fun (m c : A) => αᵣ t m c)
    (fun (m : A) {c c'} f => by
      change t ⊴ᵣ (m ◁ f) ≫ (αᵣ t m c').hom = (αᵣ t m c).hom ≫ (t ⊙ᵣ m) ⊴ᵣ f
      simp)
    (fun {m m' : A} f c => by
      change t ⊴ᵣ (f ▷ c) ≫ (αᵣ t m' c).hom = (αᵣ t m c).hom ≫ (t ⊴ᵣ f) ⊵ᵣ c
      simp)
    (fun (m c c' : A) => by
      change (αᵣ t m (c ⊗ c')).hom ≫ (αᵣ (t ⊙ᵣ m) c c').hom =
        t ⊴ᵣ (α_ m c c').inv ≫ (αᵣ t (m ⊗ c) c').hom ≫ (αᵣ t m c).hom ⊵ᵣ c'
      rw [← actionHom_associator]
      simp only [← Category.assoc]
      congr 1
      simp [← id_actionHom, ← actionHom_comp])
    (fun (m : A) => by
      change (αᵣ t m (𝟙_ A)).hom ≫ (ρᵣ (t ⊙ᵣ m)).hom = t ⊴ᵣ (ρ_ m).hom
      simp)
    (fun {a b : A} f g r => by
      change t ⊴ᵣ (f + r • g) = t ⊴ᵣ f + r • t ⊴ᵣ g
      rw [IsLinearRightAction.actionHomRight_add (k := k), IsLinearRightAction.actionHomRight_smul])

/-- Its value at the unit is `t`. -/
def actOnOne (t : T.carrier) : (actOn (k := k) (A := A) t).functor.obj (𝟙_ A) ≅ t :=
  ρᵣ t

/-- The comparison of a value with the value at the unit is, at the unit itself, the unit of the
action. -/
theorem regularHomAt_one (F : regular k A ⟶ T) :
    (regularHomAt F (𝟙_ A)).hom ≫ (ρᵣ (F.functor.obj (𝟙_ A))).hom = 𝟙 _ := by
  have h : δᵣ F.functor (𝟙_ A : A) (𝟙_ A) ≫ (ρᵣ (F.functor.obj (𝟙_ A))).hom =
      F.functor.map (ρ_ (𝟙_ A)).hom :=
    δᵣ_unitality_hom F.functor (𝟙_ A : A)
  change (F.functor.map (λ_ (𝟙_ A)).inv ≫ δᵣ F.functor (𝟙_ A : A) (𝟙_ A)) ≫ _ = _
  rw [Category.assoc, h, ← F.functor.map_comp, ← unitors_equal, Iso.inv_hom_id, F.functor.map_id]

/-- A morphism of the values at the unit is the component of a transformation. -/
theorem exists_app_one {F G : regular k A ⟶ T}
    (g : F.functor.obj (𝟙_ A) ⟶ G.functor.obj (𝟙_ A)) : ∃ η : F ⟶ G, η.1.app (𝟙_ A) = g := by
  refine ⟨hom₂Mk
    { app := fun a => (regularHomAt F a).hom ≫ g ⊵ᵣ a ≫ (regularHomAt G a).inv
      naturality := fun a b f => by
        rw [← cancel_mono (regularHomAt G b).hom, reassoc_of% regularHomAt_natural F f]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, regularHomAt_natural G f,
          Iso.inv_hom_id_assoc, action_exchange] }
    fun (a : A) c => ?_, ?_⟩
  · change ((regularHomAt F (a ⊗ c)).hom ≫ g ⊵ᵣ (a ⊗ c) ≫ (regularHomAt G (a ⊗ c)).inv) ≫
        δᵣ G.functor (a : A) c =
      δᵣ F.functor (a : A) c ≫
        ((regularHomAt F a).hom ≫ g ⊵ᵣ a ≫ (regularHomAt G a).inv) ⊵ᵣ c
    rw [← cancel_mono ((regularHomAt G a).hom ⊵ᵣ c)]
    simp only [Category.assoc, ← comp_actionHomLeft, Iso.inv_hom_id, Category.comp_id]
    rw [regularHomAt_tensor, Iso.inv_hom_id_assoc, comp_actionHomLeft,
      reassoc_of% regularHomAt_tensor F a c]
    simp
  · change (regularHomAt F (𝟙_ A)).hom ≫ g ⊵ᵣ 𝟙_ A ≫ (regularHomAt G (𝟙_ A)).inv = g
    have hG : (regularHomAt G (𝟙_ A)).inv = (ρᵣ (G.functor.obj (𝟙_ A))).hom := by
      rw [← cancel_epi (regularHomAt G (𝟙_ A)).hom, Iso.hom_inv_id, regularHomAt_one]
    rw [hG, ← actionUnitIso_hom_naturality, reassoc_of% regularHomAt_one F]

variable (T) in
/-- Module functors out of the regular module category are the objects of the target. -/
theorem exists_isEquivalence_value :
    ∃ E : (regular k A ⟶ T) ⥤ T.carrier, E.IsEquivalence ∧
      ∀ F, E.obj F = F.functor.obj (𝟙_ A) :=
  ⟨{ obj := fun F => F.functor.obj (𝟙_ A), map := fun η => η.1.app (𝟙_ A) },
    { faithful := ⟨fun h => regularHom_ext h⟩
      full := ⟨fun g => exists_app_one g⟩
      essSurj := ⟨fun t => ⟨actOn t, ⟨actOnOne t⟩⟩⟩ }, fun _ => rfl⟩

end FurtherTheory.DeloopingInclusion

end
