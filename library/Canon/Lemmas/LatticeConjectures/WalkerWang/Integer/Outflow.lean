import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk

/-!
# The phases of a walk in the flows out of the vertices

Lifted labels are written along the orientation of the edges; the integer calculation wants the
flow out of the vertex at each dart, `flow Γ dir d (ℓ d)`. In these flows a slide moves the flow
`s` from its dart to the next one whatever the orientation, and every swing costs the bicharacter
of one flow with `s`, less the monodromy in the upper sheet. The flow is that of the far segment,
except for an end that swings, without turning back, on an edge that comes in: there `s` is added.

## Main results

* `LatticeConjectures.PointedLift.ofMul_swingPhase`: the phase of a swing in flows.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F) (dir : E → D) (s : A)

/-- The bicharacter of a lift as a biadditive map to the circle written additively. -/
noncomputable def bichar : A →+ A →+ Additive Circle :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (K.c x y))
      fun y z => by rw [K.c_add_right, ofMul_mul])
    fun x y => by
      ext z
      simp [K.c_add_left]

/-- The biadditive bicharacter by its definition. -/
theorem bichar_apply (x y : A) : K.bichar x y = Additive.ofMul (K.c x y) :=
  rfl

/-- The phase of a swing in flows: the bicharacter of the flow of the far segment with `s`, less
both orders of the bicharacter in the upper sheet; on an edge that comes in, an end that does not
turn back sees that flow plus `s`. -/
theorem ofMul_swingPhase (d : D) (top back : Bool) (n : A) :
    Additive.ofMul (K.swingPhase Γ dir d top back s n) =
      let g := flow Γ dir d n - if dir (Γ.edge d) = d ∨ back = true then s else 0
      K.bichar g s - if top then K.bichar g s + K.bichar s g else 0 := by
  by_cases ho : dir (Γ.edge d) = d <;> cases back <;> cases top <;>
    simp only [swingPhase, flow, ho, if_true, if_false, cond_true, cond_false, or_true, or_false,
      Bool.false_eq_true, ofMul_mul, ofMul_inv, mul_one, sub_zero, ← bichar_apply, map_sub,
      map_neg, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply] <;> abel

end LatticeConjectures.PointedLift
