import Canon.Lemmas.TensorCat.Dual.CohomPairingDualOp
import Canon.Published.ModuleCategory.InternalCohom
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The internal co-Homs of a finite bimodule category

A finite bimodule category `M` has a right action of a tensor category `B`, and
`TensorCat.FinBimodCat.dualOpCohomAdj'` makes the functor `⟨m, -⟩` from `M` to `B` left adjoint to
`b ↦ m ⊙ᵣ b`. An internal co-Hom `Published.ModuleCategory.InternalCohom` is such an adjunction for
a left action. A right action of `B` is a left action of the monoidal opposite of `B`, and for this
action the two notions agree.

## Main results

* `Published.Links.InternalCohom.equiv`: the left adjoints of `b ↦ m ⊙ᵣ b` are the internal co-Homs
  of `m` for the left action of the monoidal opposite.
* `Published.Links.InternalCohom.existsUnique_iso`: the functor `⟨m, -⟩` is isomorphic to every
  internal co-Hom of `m` by exactly one isomorphism that respects the adjunctions.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite Published.ModuleCategory

open scoped MonoidalRightAction

universe v₁ u₁ v₂ u₂ v u

namespace Published.Links.InternalCohom

attribute [local instance] monoidalOppositeLeftAction

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- For a right action of `B` the left adjoints of the functor `b ↦ m ⊙ᵣ b` are the internal co-Homs
of `m` for the left action of the monoidal opposite of `B`. -/
def equiv (m : M) :
    (Σ F : M ⥤ B, F ⊣ MonoidalRightAction.actionLeft B m) ≃ InternalCohom Bᴹᵒᵖ m where
  toFun F :=
    { functor := F.1 ⋙ mopFunctor B
      adj :=
        { unit := { app := F.2.unit.app, naturality := fun _ _ f => F.2.unit.naturality f }
          counit :=
            { app := fun X => (F.2.counit.app X.unmop).mop
              naturality := fun _ _ f => congrArg Quiver.Hom.mop (F.2.counit.naturality f.unmop) }
          left_triangle_components := fun n =>
            congrArg Quiver.Hom.mop (F.2.left_triangle_components n)
          right_triangle_components := fun X => F.2.right_triangle_components X.unmop } }
  invFun h :=
    ⟨h.functor ⋙ unmopFunctor B,
      { unit := { app := h.adj.unit.app, naturality := fun _ _ f => h.adj.unit.naturality f }
        counit :=
          { app := fun b => (h.adj.counit.app (.mop b)).unmop
            naturality := fun _ _ f => congrArg Quiver.Hom.unmop (h.adj.counit.naturality f.mop) }
        left_triangle_components := fun n =>
          congrArg Quiver.Hom.unmop (h.adj.left_triangle_components n)
        right_triangle_components := fun b => h.adj.right_triangle_components (.mop b) }⟩
  left_inv _ := rfl
  right_inv _ := rfl

end General

section FinBimodCat

open TensorCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

/-- The functor `⟨m, -⟩` of a finite bimodule category is an internal co-Hom of `m`. -/
noncomputable def internalCohom (m : M.carrier) : InternalCohom B.carrierᴹᵒᵖ m :=
  equiv m ⟨_, M.dualOpCohomAdj' m⟩

/-- For every internal co-Hom `h : Published.ModuleCategory.InternalCohom B.carrierᴹᵒᵖ m` of an
object `m` of a finite bimodule category, exactly one isomorphism of the functor `⟨m, -⟩` with
`h.functor` respects the adjunctions `TensorCat.FinBimodCat.dualOpCohomAdj'` and `h.adj`. -/
theorem existsUnique_iso (m : M.carrier) (h : InternalCohom B.carrierᴹᵒᵖ m) :
    ∃! e : M.dualOpCohom.functor.obj (op m) ⋙ mopFunctor B.carrier ≅ h.functor,
      ∀ (n : M.carrier) (b : B.carrier) (f : h.functor.obj n ⟶ .mop b),
        (M.dualOpCohomAdj' m).homEquiv n b (e.hom.app n ≫ f).unmop =
          h.adj.homEquiv n (.mop b) f := by
  refine ⟨(internalCohom M m).adj.leftAdjointUniq h.adj, fun n b f => ?_, fun e he => ?_⟩
  · refine ((internalCohom M m).adj.homEquiv_naturality_right _ f).trans ?_
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  · ext n
    apply ((internalCohom M m).adj.homEquiv n _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, ← h.adj.homEquiv_id]
    have h1 := he n _ (𝟙 (h.functor.obj n))
    rwa [Category.comp_id] at h1

end FinBimodCat

end Published.Links.InternalCohom
