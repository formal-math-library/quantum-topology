/-
The graded commutator of the derivations of two linear vector fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# The graded commutator of two derivations

The derivations of linear vector fields `L` and `L'` are closed under the graded commutator, which
is the derivation of the graded commutator of `L` and `L'`.

## Main results

* `FurtherNotions.BVBFV.derivation_derivation_sub`
-/

universe u w

noncomputable section

namespace FurtherNotions.BVBFV

open _root_.BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R] {s s' : ℤ}

/-- A derivation passes a sum over a list of functions. -/
theorem derivation_sum_map {α : Type*} (L : GradedMap W W s) (xs : List α)
    (f : α → List W.Point → R) (l : List W.Point) :
    derivation L (fun m => (xs.map fun a => f a m).sum) l =
      (xs.map fun a => derivation L (f a) l).sum := by
  induction xs with
  | nil =>
    have h := congrFun (derivation_smul L (0 : R) 0) l
    rw [zero_smul, zero_smul] at h
    exact h
  | cons a xs ih =>
    exact (congrFun (derivation_add L (f a) fun m => (xs.map fun b => f b m).sum) l).trans
      (congrArg (derivation L (f a) l + ·) ih)

/-- Two derivations one after the other on a longer list. -/
theorem derivation_derivation_cons (L : GradedMap W W s) (L' : GradedMap W W s')
    (f : List W.Point → R) (x : W.Point) (l : List W.Point) :
    derivation L (derivation L' f) (x :: l) =
      (((L.apply x).flatMap L'.apply).map fun z => f (z :: l)).sum +
      koszulSign R s' (W.degree x.1) * koszulSign R s s' *
        ((L.apply x).map fun y => derivation L' (insertion y f) l).sum +
      koszulSign R s (W.degree x.1) *
        ((L'.apply x).map fun y => derivation L (insertion y f) l).sum +
      koszulSign R s (W.degree x.1) * koszulSign R s' (W.degree x.1) *
        derivation L (derivation L' (insertion x f)) l := by
  have h₁ : ((L.apply x).map fun y => derivation L' f (y :: l)) = (L.apply x).map fun y =>
      ((L'.apply y).map fun z => f (z :: l)).sum + koszulSign R s' (W.degree x.1) *
        koszulSign R s s' * derivation L' (insertion y f) l :=
    List.map_congr_left fun y hy => by
      rw [derivation_cons, L.degree_of_mem_apply hy, koszulSign_add_right, koszulSign_comm s s']
  have h₂ : insertion x (derivation L' f) =
      (fun m => ((L'.apply x).map fun y => insertion y f m).sum) +
        koszulSign R s' (W.degree x.1) • derivation L' (insertion x f) :=
    funext fun m => derivation_cons L' f x m
  rw [derivation_cons, h₁, h₂, derivation_add, derivation_smul, Pi.add_apply, Pi.smul_apply,
    derivation_sum_map, List.sum_map_add, List.sum_map_mul_left, smul_eq_mul, List.map_flatMap,
    List.flatMap_def, List.sum_flatten, List.map_map]
  simp only [Function.comp_def]
  ring

/-- **The graded commutator of two derivations** is the derivation of the graded commutator: `M`
and `M'` are the composites of `L` and `L'` in the two orders. -/
theorem derivation_derivation_sub (L : GradedMap W W s) (L' : GradedMap W W s')
    (M : GradedMap W W (s + s')) (M' : GradedMap W W (s' + s))
    (hM : ∀ x, M.apply x = (L.apply x).flatMap L'.apply)
    (hM' : ∀ x, M'.apply x = (L'.apply x).flatMap L.apply) (f : List W.Point → R) :
    derivation L (derivation L' f) - koszulSign R s s' • derivation L' (derivation L f) =
      derivation M f - koszulSign R s s' • derivation M' f := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have h := ih (insertion x f)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [derivation_derivation_cons, derivation_derivation_cons, derivation_cons M,
      derivation_cons M', hM, hM', koszulSign_add_left, koszulSign_add_left, koszulSign_comm s' s]
    linear_combination (koszulSign R s (W.degree x.1) * koszulSign R s' (W.degree x.1)) * h -
      koszulSign R s (W.degree x.1) *
        ((L'.apply x).map fun y => derivation L (insertion y f) l).sum *
          koszulSign_mul_self (R := R) s s'

end FurtherNotions.BVBFV

end
