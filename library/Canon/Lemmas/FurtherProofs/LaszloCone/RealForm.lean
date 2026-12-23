/-
The two-form of the relator as the real part of a cup product.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.RealPart

/-!
# The two-form of the relator and the cup product

## Main results

* `LaszloCone.variation_movedHom`: the variations of the moved tuples are the cocycles.
* `LaszloCone.cupForm_eq`: the two-form of the relator as the real part of the cup product.
-/

open Matrix FlatConnection FurtherTheory.Faithful
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n}

/-- The variation of the moved tuples along a velocity is the cocycle of the velocity. -/
theorem variation_movedHom (u : Fin g × Fin 2 → suAlgebra n) (x : FreeGroup (Fin g × Fin 2)) :
    variation (movedHom a) 0 u x = freeCocycle a (fun s => (u s).1) x := by
  have hd : ∀ x, DifferentiableAt ℝ (fun X => movedHom a X x) 0 := fun x =>
    (contDiffAt_lift (U := moved a) (fun x => (contDiff_moved a x).contDiffAt)
      x).differentiableAt (by simp)
  have h0 : ∀ x, movedHom a 0 x = (FreeGroup.lift a x).1 := fun x => by
    show (FreeGroup.lift (moved a 0) x).1 = _
    rw [moved_zero]
  have h1 := eq_freeCocycle (a := a) (u := variation (movedHom a) 0 u) fun x y => by
    rw [variation_mul u (hd x) (hd y), h0, h0, map_inv]
    rfl
  refine (congrFun h1 x).trans (congrFun (congrArg (freeCocycle a) (funext fun s => ?_)) x)
  rw [variation, h0, map_inv, FreeGroup.lift_apply_of]
  have h2 := hasFDerivAt_moved a s u
  have h3 : (fun X => movedHom a X (FreeGroup.of s)) = fun X => (moved a X s).1 :=
    funext fun X => congrArg Subtype.val FreeGroup.lift_apply_of
  rw [h3, h2, mul_assoc]
  exact (congrArg ((u s).1 * ·) (su_mul_star (a s))).trans (mul_one _)

/-- The alternating pairing of two cocycles along the letters of the relator is twice their cup
product. -/
theorem prefixSum_pairing {u v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ cocycles a) :
    prefixSum (fun x y => traceForm n (freeCocycle a u x) (freeCocycle a v (x * y)) -
      traceForm n (freeCocycle a v x) (freeCocycle a u (x * y))) (surfaceWord g) =
        2 * cup a u v := by
  have h : ∀ u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ, freeCocycle a u 1 = 0 := fun u =>
    Goldman.cocycle_one (freeCocycle_mul u)
  have h1 : ∀ x y, traceForm n (freeCocycle a u x) (freeCocycle a v (x * y)) -
      traceForm n (freeCocycle a v x) (freeCocycle a u (x * y)) =
        traceForm n (freeCocycle a u x) (wordAd a x (freeCocycle a v y)) -
          traceForm n (freeCocycle a v x) (wordAd a x (freeCocycle a u y)) := fun x y => by
    rw [freeCocycle_mul, freeCocycle_mul, map_add, map_add, traceForm_comm (freeCocycle a v x)]
    ring
  rw [prefixSum_surfaceWord]
  simp only [mul_inv_cancel, h, map_zero, sub_self, add_zero, Finset.sum_const_zero]
  have h2 := cup_swap (v := v) hu
  rw [cup_apply, cup_apply] at h2
  rw [cup_apply, two_mul, ← sub_neg_eq_add, ← h2]
  simp only [h1, Goldman.handleSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The two-form of the relator** on velocities that keep it to first order is minus the real part
of their cup product. -/
theorem cupForm_eq {u v : Fin g × Fin 2 → suAlgebra n} (hu : relatorMap a u = 0) :
    cupForm a u v = -(cup a (fun x => (u x).1) fun x => (v x).1).re := by
  have h := congrArg Complex.re (prefixSum_pairing (a := a) (v := fun x => (v x).1)
    ((freeCocycle_coe u).trans (congrArg Subtype.val hu)))
  rw [prefixSum, Complex.re_sum] at h
  simp only [mul_inv_cancel_left, Complex.sub_re] at h
  rw [cupForm, wordForm]
  simp only [variation_movedHom]
  rw [neg_inj, div_eq_iff two_ne_zero, mul_comm]
  refine Eq.trans h ?_
  simp

end LaszloCone

end
