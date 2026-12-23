/-
Internal endomorphisms for a right action, in the proofs and officially.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.InternalEnd
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The algebra of internal endomorphisms

The proofs describe a right action of a monoidal category by a monoidal functor to the
endofunctors, and attach an algebra to an object and a right adjoint of acting on it. The official
notion starts from a right action in the sense of Mathlib and takes the right adjoint that Mathlib
chooses. Mathlib turns the two descriptions of an action into each other.

## Main results

* `Published2.Links.InternalEnd.algebra_ofIsLeftAdjoint`: for a right action and the chosen right
  adjoint the two algebras are equal.
* `Published2.Links.InternalEnd.existsUnique_iso`: for every monoidal functor to endofunctors and
  every right adjoint there is exactly one isomorphism of the two algebras that respects the
  evaluations.
-/

universe v u u'

noncomputable section

open CategoryTheory MonoidalCategory MonoidalRightAction
open Canon

namespace Published2.Links.InternalEnd

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]

/-- The products of the two algebras of internal endomorphisms are the same. -/
theorem mon_algebra [MonoidalRightAction A M] (m : M) [(actionLeft A m).IsLeftAdjoint] :
    (RightActionEnd.algebra (act := curriedAction A M)
      (Adjunction.ofIsLeftAdjoint (actionLeft A m))).mon = monObjInternalEnd m := by
  refine MonObj.ext _ _ (RightActionEnd.hom_ext (act := curriedAction A M)
    (Adjunction.ofIsLeftAdjoint (actionLeft A m)) ?_)
  refine (RightActionEnd.actOn_ev (act := curriedAction A M) _ m).trans ?_
  exact (RightActionEnd.transpose_ev (act := curriedAction A M) _ _).symm

/-- **The two algebras of internal endomorphisms are equal**: for a right action on `M` and an
object `m` on which acting has a right adjoint, the algebra of the proofs for the functor to
endofunctors that belongs to the action is the official algebra of internal endomorphisms. -/
theorem algebra_ofIsLeftAdjoint [MonoidalRightAction A M] (m : M)
    [(actionLeft A m).IsLeftAdjoint] :
    RightActionEnd.algebra (act := curriedAction A M)
      (Adjunction.ofIsLeftAdjoint (actionLeft A m)) = internalEnd m :=
  congrArg (fun s => @Mon.mk A _ _ _ s) (mon_algebra m)

variable {act : A ⥤ M ⥤ M} [act.Monoidal] {m : M} {G G' : M ⥤ A}

open Functor.OplaxMonoidal

/-- The algebras for two right adjoints of acting on an object are isomorphic by exactly one
isomorphism that respects the evaluations. -/
theorem existsUnique_algebraIso (adj : act.flip.obj m ⊣ G) (adj' : act.flip.obj m ⊣ G') :
    ∃! φ : RightActionEnd.algebra adj ≅ RightActionEnd.algebra adj',
      (act.map φ.hom.hom).app m ≫ RightActionEnd.ev adj' m = RightActionEnd.ev adj m := by
  let e : G.obj m ≅ G'.obj m := (adj.rightAdjointUniq adj').app m
  have he : (act.map e.hom).app m ≫ RightActionEnd.ev adj' m = RightActionEnd.ev adj m :=
    adj.rightAdjointUniq_hom_app_counit adj' m
  refine ⟨Mon.mkIso e ?_ ?_, he, fun ψ hψ => ?_⟩
  · refine RightActionEnd.hom_ext adj' ?_
    show (act.map (RightActionEnd.one adj ≫ e.hom)).app m ≫ _ =
      (act.map (RightActionEnd.one adj')).app m ≫ _
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, he, RightActionEnd.one,
      RightActionEnd.one, RightActionEnd.transpose_ev, RightActionEnd.transpose_ev]
  · refine RightActionEnd.hom_ext adj' ?_
    show (act.map (RightActionEnd.actOn adj m ≫ e.hom)).app m ≫ _ =
      (act.map ((e.hom ⊗ₘ e.hom) ≫ RightActionEnd.actOn adj' m)).app m ≫ _
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, he, RightActionEnd.actOn_ev]
    rw [tensorHom_def, Functor.map_comp, NatTrans.comp_app, Category.assoc, ← δ_naturalityᵣ_assoc,
      ← NatTrans.naturality_assoc, he, ← δ_naturalityₗ_assoc, ← Functor.map_comp_assoc, he]
  · refine Iso.ext (Mon.Hom.ext (RightActionEnd.hom_ext adj' (hψ.trans he.symm)))

/-- **The algebras of internal endomorphisms agree for every monoidal functor to endofunctors**:
for the right action that belongs to the functor, and every right adjoint of acting on the object
`m`, exactly one isomorphism from the algebra of the proofs to the official one respects the
evaluations on `m`. -/
theorem existsUnique_iso (adj : act.flip.obj m ⊣ G) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    haveI : (actionLeft A m).IsLeftAdjoint := adj.isLeftAdjoint
    ∃! φ : RightActionEnd.algebra adj ≅ internalEnd m,
      m ⊴ᵣ φ.hom.hom ≫ internalHomEv m m = RightActionEnd.ev adj m := by
  let := actionOfMonoidalFunctorToEndofunctor act
  have : (actionLeft A m).IsLeftAdjoint := adj.isLeftAdjoint
  have key {N : Mon A} {X : A} {s s' : MonObj X} (h : s = s') {P : (N.X ⟶ X) → Prop}
      (h' : ∃! φ : N ≅ @Mon.mk _ _ _ X s, P φ.hom.hom) :
      ∃! φ : N ≅ @Mon.mk _ _ _ X s', P φ.hom.hom := h ▸ h'
  exact key (N := RightActionEnd.algebra adj) (mon_algebra m)
    (P := fun f => m ⊴ᵣ f ≫ internalHomEv m m = RightActionEnd.ev adj m)
    (existsUnique_algebraIso adj (Adjunction.ofIsLeftAdjoint (actionLeft A m)))

end Published2.Links.InternalEnd

end
