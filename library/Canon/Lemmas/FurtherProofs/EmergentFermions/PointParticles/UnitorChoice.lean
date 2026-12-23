import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwapChoice
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.SuperRepresentations

/-!
# Point particles and the identification of the unitors

The endomorphisms of the unit object of a monoidal 2-category are braided by interchange, through an
identification of the left and the right unitor at the unit object.  The point particles do not
depend on it.

## Main results

* `HigherFusion.hasPointParticles_iff_endSwap`
-/

universe w w' v u

open CategoryTheory Bicategory MonoidalCategory Functor.LaxMonoidal

namespace HigherFusion

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

local instance (a : B) : Preadditive (EndMonoidal a) :=
  inferInstanceAs (Preadditive (a ⟶ a))

local instance (a : B) : Linear k (EndMonoidal a) :=
  inferInstanceAs (Linear k (a ⟶ a))

/-- **Point particles are the super representations of `(G, ε)`**, for every identification `θ` of
the two unitors at the unit object: the endomorphisms of this object, braided by interchange, are
the symmetric category of the super representations. -/
theorem hasPointParticles_iff_endSwap [IsAlgClosed k] [CharZero k] {MB : MonoidalBicategory B}
    {S : FiniteSupergroup.{w}}
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit) :
    HasPointParticles k MB S ↔
      ∃ (e : EndMonoidal MB.tensorUnit.unit ≌ (superRepresentations k S).FullSubcategory)
        (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : EndMonoidal MB.tensorUnit.unit,
          μ e.functor X Y ≫ e.functor.map (MB.tensorUnit.endSwap θ X Y).hom =
            (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫ μ e.functor Y X := by
  refine (hasPointParticles_iff k MB S).trans
    ⟨fun ⟨θ', e, he, hl, h⟩ => ⟨e, he, hl, fun X Y => ?_⟩, fun h => ⟨θ, h⟩⟩
  rw [← UnitBraiding.endSwap_eq_endSwap MB.tensorUnit θ θ']
  exact h X Y

end HigherFusion
