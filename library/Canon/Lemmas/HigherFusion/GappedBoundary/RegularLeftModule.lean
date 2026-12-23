import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The regular left module

Freed and Teleman take a `B`-`A` bimodule category for a 1-morphism from `A` to `B`, so that a
1-morphism from the unit to a finite tensor category `Φ` is a left module category. Here a
1-morphism from `A` to `B` is an `A`-`B` bimodule category. The monoidal opposite carries one
convention to the other: a left module category over `Φ` is a right module category over the
monoidal opposite of `Φ`.

## Main results

* `HigherFusion.isRegularModule_mop_iff`: in this way the regular left module goes to the regular
  module.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

universe w v u v' u'

namespace HigherFusion

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u'} [Category.{v'} M]
  [MonoidalRightAction Cᴹᵒᵖ M]

attribute [local instance] MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction

/-- A functor of right module categories over the monoidal opposite of `C` to the monoidal opposite
is a functor of left module categories over `C` to `C`. -/
@[reducible]
def leftLinearUnmop (e : M ⥤ Cᴹᵒᵖ) [e.RightLinear Cᴹᵒᵖ] :
    (e ⋙ unmopFunctor C).LeftLinear C where
  μₗ c d := (Functor.LaxRightLinear.μᵣ e d (mop c)).unmop
  δₗ c d := (Functor.OplaxRightLinear.δᵣ e d (mop c)).unmop
  μₗ_naturality_left f d :=
    congrArg Quiver.Hom.unmop (Functor.LaxRightLinear.μᵣ_naturality_right e d f.mop)
  μₗ_naturality_right c _ _ f :=
    congrArg Quiver.Hom.unmop (Functor.LaxRightLinear.μᵣ_naturality_left e f (mop c))
  μₗ_associativity c c' d :=
    congrArg Quiver.Hom.unmop (Functor.LaxRightLinear.μᵣ_associativity e d (mop c') (mop c))
  μₗ_unitality d :=
    congrArg Quiver.Hom.unmop (Functor.LaxRightLinear.μᵣ_unitality (C := Cᴹᵒᵖ) e d)
  δₗ_naturality_left f d :=
    congrArg Quiver.Hom.unmop (Functor.OplaxRightLinear.δᵣ_naturality_right e d f.mop)
  δₗ_naturality_right c _ _ f :=
    congrArg Quiver.Hom.unmop (Functor.OplaxRightLinear.δᵣ_naturality_left e f (mop c))
  δₗ_associativity c c' d :=
    congrArg Quiver.Hom.unmop (Functor.OplaxRightLinear.δᵣ_associativity e d (mop c') (mop c))
  δₗ_unitality_inv d :=
    congrArg Quiver.Hom.unmop (Functor.OplaxRightLinear.δᵣ_unitality_inv (C := Cᴹᵒᵖ) e d)
  μₗ_comp_δₗ c d :=
    congrArg Quiver.Hom.unmop (Functor.RightLinear.μᵣ_comp_δᵣ (F := e) d (mop c))
  δₗ_comp_μₗ c d :=
    congrArg Quiver.Hom.unmop (Functor.RightLinear.δᵣ_comp_μᵣ (F := e) d (mop c))

/-- A functor of left module categories over `C` to `C` is a functor of right module categories
over the monoidal opposite of `C` to the monoidal opposite. -/
@[reducible]
def rightLinearMop (e : M ⥤ C) [e.LeftLinear C] : (e ⋙ mopFunctor C).RightLinear Cᴹᵒᵖ where
  μᵣ d c := (Functor.LaxLeftLinear.μₗ e (unmop c) d).mop
  δᵣ d c := (Functor.OplaxLeftLinear.δₗ e (unmop c) d).mop
  μᵣ_naturality_right d _ _ f :=
    congrArg Quiver.Hom.mop (Functor.LaxLeftLinear.μₗ_naturality_left e f.unmop d)
  μᵣ_naturality_left f c :=
    congrArg Quiver.Hom.mop (Functor.LaxLeftLinear.μₗ_naturality_right e (unmop c) f)
  μᵣ_associativity d c c' :=
    congrArg Quiver.Hom.mop (Functor.LaxLeftLinear.μₗ_associativity e (unmop c') (unmop c) d)
  μᵣ_unitality d := congrArg Quiver.Hom.mop (Functor.LaxLeftLinear.μₗ_unitality (C := C) e d)
  δᵣ_naturality_right d _ _ f :=
    congrArg Quiver.Hom.mop (Functor.OplaxLeftLinear.δₗ_naturality_left e f.unmop d)
  δᵣ_naturality_left f c :=
    congrArg Quiver.Hom.mop (Functor.OplaxLeftLinear.δₗ_naturality_right e (unmop c) f)
  δᵣ_associativity d c c' :=
    congrArg Quiver.Hom.mop (Functor.OplaxLeftLinear.δₗ_associativity e (unmop c') (unmop c) d)
  δᵣ_unitality_inv d :=
    congrArg Quiver.Hom.mop (Functor.OplaxLeftLinear.δₗ_unitality_inv (C := C) e d)
  μᵣ_comp_δᵣ d c :=
    congrArg Quiver.Hom.mop (Functor.LeftLinear.μₗ_comp_δₗ (F := e) (unmop c) d)
  δᵣ_comp_μᵣ d c :=
    congrArg Quiver.Hom.mop (Functor.LeftLinear.δₗ_comp_μₗ (F := e) (unmop c) d)

end Linear

variable {k : Type w} [Field k] {Φ : FinTensorCat.{w, w, w + 1} k}

/-- The left action of `Φ` on a right module category over the monoidal opposite of `Φ`. -/
@[reducible]
noncomputable def leftAction (M : FinBimodCat k (FinTensorCat.vect k) Φ.mop) :
    MonoidalLeftAction Φ.carrier M.carrier :=
  let _ : MonoidalRightAction Φ.carrierᴹᵒᵖ M.carrier :=
    (inferInstance : MonoidalRightAction Φ.mop.carrier M.carrier)
  MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction Φ.carrier M.carrier

attribute [local instance] leftAction

/-- **The regular left module.** A 1-morphism from the unit to the monoidal opposite of `Φ` is a
left module category over `Φ`. It is the regular module exactly when it is equivalent, as a left
module category, to `Φ` with the multiplication from the left. -/
theorem isRegularModule_mop_iff (M : FinBimodCat k (FinTensorCat.vect k) Φ.mop) :
    IsRegularModule M ↔ ∃ (e : M.carrier ⥤ Φ.carrier) (_ : e.LeftLinear Φ.carrier),
      e.IsEquivalence ∧ IsRightExactLinear k e := by
  let _ : MonoidalRightAction Φ.carrierᴹᵒᵖ M.carrier :=
    (inferInstance : MonoidalRightAction Φ.mop.carrier M.carrier)
  let _ := mopPreadditiveStructure Φ.carrier
  let _ := mopLinearStructure Φ.carrier k
  constructor
  · rintro ⟨e, he, h, hr⟩
    let e' : M.carrier ⥤ Φ.carrierᴹᵒᵖ := e
    let _ : e'.RightLinear Φ.carrierᴹᵒᵖ := he
    have : e'.IsEquivalence := h
    have : (unmopFunctor Φ.carrier).IsEquivalence := (unmopEquiv Φ.carrier).isEquivalence_functor
    have hr' : IsRightExactLinear k e' := hr
    exact ⟨e' ⋙ unmopFunctor Φ.carrier, leftLinearUnmop e', inferInstance,
      hr'.comp (isRightExactLinear_unmopFunctor Φ.carrier)⟩
  · rintro ⟨e, _, h, hr⟩
    have : (mopFunctor Φ.carrier).IsEquivalence := (mopEquiv Φ.carrier).isEquivalence_functor
    exact ⟨e ⋙ mopFunctor Φ.carrier, rightLinearMop e,
      (inferInstance : (e ⋙ mopFunctor Φ.carrier).IsEquivalence),
      hr.comp (isRightExactLinear_mopFunctor Φ.carrier)⟩

end HigherFusion
