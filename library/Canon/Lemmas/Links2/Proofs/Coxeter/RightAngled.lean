import Canon.Lemmas.GroupTheory.RFRS.Coxeter
import Canon.Published2.RightAngledCoxeter
import Mathlib.Data.ZMod.IntUnitsPower

/-!
# Right-angled Coxeter groups in two versions

`SimpleGraph.coxeterMatrix` and `Published2.RightAngledCoxeter.coxeterMatrix` are the same Coxeter
matrix of a graph. The even subgroup of a colouring of the vertices is the kernel of signs, one for
each colour, in the first version, and the kernel of parities in the second.

## Main results

* `Published2.Links.RightAngledCoxeter.coxeterMatrix_eq`: the Coxeter matrices are equal.
* `Published2.Links.RightAngledCoxeter.evenSubgroup_eq`: the even subgroups are equal.
-/

namespace Published2.Links.RightAngledCoxeter

variable {V ι : Type*} (G : SimpleGraph V)

/-- **The Coxeter matrices of a graph agree.** For every graph `SimpleGraph.coxeterMatrix` is the
Coxeter matrix `Published2.RightAngledCoxeter.coxeterMatrix`. -/
theorem coxeterMatrix_eq : G.coxeterMatrix = Published2.RightAngledCoxeter.coxeterMatrix G :=
  rfl

/-- The sign of an element at a colour is `-1` to the power of its parity. -/
theorem colourSign_eq (c : V → ι) (k : ι) (w : G.coxeterMatrix.Group) :
    G.colourSign c k w =
      (-1) ^ Multiplicative.toAdd (Published2.RightAngledCoxeter.parity G c w k) := by
  classical
  let φ : (Published2.RightAngledCoxeter.coxeterMatrix G).Group →* ℤˣ :=
    { toFun w := (-1) ^ Multiplicative.toAdd (Published2.RightAngledCoxeter.parity G c w k)
      map_one' := uzpow_zero _
      map_mul' v w := by rw [map_mul, Pi.mul_apply, toAdd_mul, uzpow_add] }
  refine DFunLike.congr_fun (G.cox.ext_simple (φ₂ := φ) fun v => ?_) w
  refine (G.coxeterLift_simple _ _ _ v).trans ?_
  have h : Published2.RightAngledCoxeter.parity G c (G.cox.simple v) =
      Pi.mulSingle (c v) (Multiplicative.ofAdd 1) :=
    CoxeterSystem.lift_apply_simple _ _ v
  change _ = (-1 : ℤˣ) ^ Multiplicative.toAdd (Published2.RightAngledCoxeter.parity G c _ k)
  rw [h]
  split_ifs with hk
  · subst hk
    simp
  · rw [Pi.mulSingle_eq_of_ne (Ne.symm hk)]
    exact (uzpow_zero _).symm

/-- **The even subgroups agree.** For every graph and every colouring of its vertices the subgroup
`SimpleGraph.evenSubgroup` of the right-angled Coxeter group is
`Published2.RightAngledCoxeter.evenSubgroup`. -/
theorem evenSubgroup_eq (c : V → ι) :
    G.evenSubgroup c = Published2.RightAngledCoxeter.evenSubgroup G c := by
  ext w
  rw [SimpleGraph.mem_evenSubgroup]
  refine Iff.trans (forall_congr' fun k => ?_) funext_iff.symm
  rw [colourSign_eq]
  exact (by decide : ∀ x : ZMod 2, (-1 : ℤˣ) ^ x = 1 ↔ x = 0) _

end Published2.Links.RightAngledCoxeter
