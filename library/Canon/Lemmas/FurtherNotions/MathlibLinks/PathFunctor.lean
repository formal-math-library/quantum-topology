import Canon.Topology.PathTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Path transports and functors on Mathlib's fundamental groupoid

A path transport is the same as a functor from the fundamental groupoid to the group, a groupoid
with one object: `FurtherNotions.exists_equiv_functor_fundamentalGroupoid`.
-/

open CategoryTheory MulOpposite

namespace FurtherNotions

universe u v

/-- Agreement with Mathlib. The path transports on a space with values in a group are the functors
from the fundamental groupoid of the space to the group. Mathlib composes the morphisms of a group
from right to left, so the opposite group stands for the product in the order of the paths. -/
theorem exists_equiv_functor_fundamentalGroupoid (X : Type u) [TopologicalSpace X] (G : Type v)
    [Group G] :
    ∃ e : PathTransport X G ≃ (FundamentalGroupoid X ⥤ SingleObj Gᵐᵒᵖ),
      ∀ (T : PathTransport X G) (x y : X) (γ : Path x y),
        (e T).map (FundamentalGroupoid.fromPath (.mk γ)) = op (T.toFun γ) := by
  have hone : ∀ (T : PathTransport X G) (x : X), T.toFun (Path.refl x) = 1 := fun T x => by
    have h := T.map_trans (Path.refl x) (Path.refl x)
    rwa [Path.refl_trans_refl, right_eq_mul] at h
  refine ⟨{
    toFun := fun T =>
      { obj := fun _ => SingleObj.star _
        map := fun {x y} p => Quotient.lift (fun γ => op (T.toFun γ))
          (fun γ γ' h => congrArg op (T.map_homotopic h)) p
        map_id := fun x => congrArg op (hone T x.as)
        map_comp := by
          rintro x y z ⟨γ⟩ ⟨γ'⟩
          exact congrArg op (T.map_trans γ γ') }
    invFun := fun F =>
      { toFun := fun {x y} γ => unop (F.map (FundamentalGroupoid.fromPath (.mk γ)))
        map_trans := fun γ γ' => congrArg unop (F.map_comp
          (FundamentalGroupoid.fromPath (.mk γ)) (FundamentalGroupoid.fromPath (.mk γ')))
        map_homotopic := fun h => congrArg (fun p => unop (F.map p))
          ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 h) }
    left_inv := fun T => rfl
    right_inv := fun F => ?_ }, fun _ _ _ _ => rfl⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro x y ⟨γ⟩
  simp
  rfl

end FurtherNotions
