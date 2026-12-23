import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict linear 2-functors are strict pseudofunctors

The strict 2-functors between strict linear 2-categories that are linear on 2-morphisms are
Mathlib's strict pseudofunctors whose functors on the categories of 1-morphisms are linear.

## Main definitions

* `HigherFusion.LinearTwoFun.toStrict`: the strict pseudofunctor of a strict linear 2-functor.

## Main results

* `HigherFusion.LinearTwoFun.bijective_toStrict`: every linear strict pseudofunctor is one.
-/

open CategoryTheory

universe w u

namespace HigherFusion.LinearTwoFun

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k}

/-- The strict pseudofunctor of a strict linear 2-functor: it has the same values. -/
def toStrict {f : B → C} (F : LinearTwoFun B C f) : StrictPseudofunctor B C :=
  .mk''
    { obj := f
      map := (F.map _ _).obj
      map₂ := (F.map _ _).map
      map_id := F.map_id
      map_comp := F.map_comp
      map₂_whisker_left := fun p _ _ θ => F.map_whiskerLeft p θ
      map₂_whisker_right := F.map_whiskerRight }

/-- A strict pseudofunctor is determined by its values, as its coherence isomorphisms are
identities. -/
theorem _root_.CategoryTheory.StrictPseudofunctor.eq_of_toPrelaxFunctor_eq {B C : Type*}
    [Bicategory B] [Bicategory C] {G H : StrictPseudofunctor B C}
    (h : G.toPrelaxFunctor = H.toPrelaxFunctor) : G = H := by
  rcases G with ⟨⟨⟨P, i, c⟩, _, hi⟩, _, hc⟩
  rcases H with ⟨⟨⟨Q, j, d⟩, _, hj⟩, _, hd⟩
  cases h
  have hij : i = j := funext fun x => (hi x).trans (hj x).symm
  have hcd : @c = @d := by
    ext x y z p q : 5
    exact (hc p q).trans (hd p q).symm
  cases hij
  cases hcd
  rfl

/-- **Strict linear 2-functors are Mathlib's strict pseudofunctors** whose functors on the
categories of 1-morphisms are linear. -/
theorem bijective_toStrict : Function.Bijective fun F : Σ f : B → C, LinearTwoFun B C f =>
    (⟨F.2.toStrict, F.2.linear⟩ : {G : StrictPseudofunctor B C //
      ∀ x y, (G.mapFunctor x y).Additive ∧ (G.mapFunctor x y).Linear k}) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun G => ⟨G.1.obj, G.1.mapFunctor, G.2, G.1.map_id,
    G.1.map_comp, fun p _ _ θ => ?_, fun η q => ?_⟩, fun _ => rfl,
    fun G => Subtype.ext (StrictPseudofunctor.eq_of_toPrelaxFunctor_eq rfl)⟩
  · have := G.1.map₂_whisker_left p θ
    rwa [G.1.mapComp_eq_eqToIso, G.1.mapComp_eq_eqToIso] at this
  · have := G.1.map₂_whisker_right η q
    rwa [G.1.mapComp_eq_eqToIso, G.1.mapComp_eq_eqToIso] at this

end HigherFusion.LinearTwoFun
