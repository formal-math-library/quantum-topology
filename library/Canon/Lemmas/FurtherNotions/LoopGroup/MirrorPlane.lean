/-
The plane with the reflection in a line.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotation

/-!
# The plane with the reflection in a line

The cyclic group of order four acts smoothly on the plane with the reflection in a line as
generator. The reflection reverses the area.

## Main results

* `FurtherNotions.pullback_mirror_ne`: the area form is not invariant.
-/

open LieGroup.PlaneRotation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

attribute [local instance] rotCharts lieGroup_rot

/-- The reflection in the first axis. -/
def mirror : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

@[simp] theorem mirror_apply_zero (v : Plane) : mirror v 0 = v 0 := rfl

@[simp] theorem mirror_apply_one (v : Plane) : mirror v 1 = -v 1 := rfl

theorem orderOf_mirror_dvd : orderOf mirror ∣ 4 :=
  orderOf_dvd_of_pow_eq_one <| by
    ext v i
    fin_cases i <;> simp [pow_succ]

/-- The action whose generator is the reflection. -/
@[instance_reducible]
def mirrorAction : MulAction Rot Plane where
  smul g v := (mirror ^ (Multiplicative.toAdd g).val) v
  one_smul v := rfl
  mul_smul g h v := by
    show (mirror ^ (Multiplicative.toAdd (g * h)).val) v =
      (mirror ^ (Multiplicative.toAdd g).val * mirror ^ (Multiplicative.toAdd h).val) v
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_mod_orderOf mirror,
      ← pow_mod_orderOf mirror (_ + _), Nat.mod_mod_of_dvd _ orderOf_mirror_dvd]

attribute [local instance] mirrorAction

/-- The generator acts as the reflection. -/
theorem gen_smul (v : Plane) : (Multiplicative.ofAdd 1 : Rot) • v = mirror v :=
  congrArg (fun L : Plane →L[ℝ] Plane => L v) (pow_one mirror)

/-- The action is smooth. -/
theorem contMDiff_mirrorAction :
    ContMDiff ((𝓡 0).prod (𝓡 2)) (𝓡 2) ∞ fun p : Rot × Plane => p.1 • p.2 := fun p => by
  have h : {q : Rot × Plane | q.1 = p.1} ∈ nhds p :=
    ((isOpen_discrete ({p.1} : Set Rot)).preimage continuous_fst).mem_nhds rfl
  refine (((mirror ^ (Multiplicative.toAdd p.1).val).contMDiff.comp contMDiff_snd) p)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [h] with q hq
  rw [hq]
  rfl

/-- The reflection does not keep the area form. -/
theorem pullback_mirror_ne :
    Manifold.pullback (𝓡 2) (𝓡 2) (fun v : Plane => (Multiplicative.ofAdd 1 : Rot) • v) (area 1) ≠
      area 1 := fun h => by
  have hm : Manifold.pullback (𝓡 2) (𝓡 2) mirror (area 1) = area (-1) :=
    pullback_area_of_forall fun x u v => by
      rw [mirror.fderiv]
      simp only [mirror_apply_zero, mirror_apply_one]
      ring
  rw [show (fun v : Plane => (Multiplicative.ofAdd 1 : Rot) • v) = mirror from funext gen_smul,
    hm] at h
  have h1 : area (-1) 0 ![!₂[1, 0], !₂[0, 1]] = area 1 0 ![!₂[1, 0], !₂[0, 1]] := by rw [h]
  have h2 := (area_apply (-1) 0 !₂[1, 0] !₂[0, 1]).symm.trans (h1.trans (area_apply ..))
  norm_num at h2

end FurtherNotions
