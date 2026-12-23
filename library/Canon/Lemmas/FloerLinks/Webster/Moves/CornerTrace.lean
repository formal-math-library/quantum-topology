/-
Traces from a corner to a corner of a smaller ring.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerStrip
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleFunctor

/-!
# Traces between corners

A multiplicative additive map `j` from `R'` to `R` and idempotents with `j p'` in the corner of `p`
give the strips `p R j(p')` and `j(p') R p`. A trace with dual bases makes both projective over the
small corner and identifies the tensor product with the second with the homomorphisms out of the
first, so restriction is adjoint to induction on both sides.

## Main definitions

* `FloerLinks.Webster.IsCornerTrace`: a trace with dual bases.
* `FloerLinks.Webster.IsCornerTrace.tensorHomIso`: the tensor product as homomorphisms.

## Main results

* `FloerLinks.Webster.IsCornerTrace.projective_right`,
  `FloerLinks.Webster.IsCornerTrace.projective_left`: the strips are projective.
-/

universe u

open MulOpposite BalancedTensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {R R' : Type u} [Ring R] [Ring R'] (j : R' →ₙ+* R) (p : R) (p' : R')

/-- `ε` is bilinear over the corner of `p'` and has dual bases for the strips between `p` and
`j p'`. -/
structure IsCornerTrace (ε : R →+ R') {m : ℕ} (b b' : Fin m → R) : Prop where
  /-- `j p'` absorbs `p` on the right. -/
  mul_idem : j p' * p = j p'
  /-- `j p'` absorbs `p` on the left. -/
  idem_mul : p * j p' = j p'
  /-- Linearity on the left. -/
  map_mul_left : ∀ a, p' * a = a → a * p' = a → ∀ y, ε (j a * y) = a * ε y
  /-- Linearity on the right. -/
  map_mul_right : ∀ a, p' * a = a → a * p' = a → ∀ y, ε (y * j a) = ε y * a
  /-- The first basis lies in the first strip. -/
  left_mem : ∀ s, p * b s = b s ∧ b s * j p' = b s
  /-- The second basis lies in the second strip. -/
  right_mem : ∀ s, j p' * b' s = b' s ∧ b' s * p = b' s
  /-- The expansion in the first strip. -/
  sum_left : ∀ y, p * y = y → y * j p' = y → ∑ s, b s * j (ε (b' s * y)) = y
  /-- The expansion in the second strip. -/
  sum_right : ∀ y, j p' * y = y → y * p = y → ∑ s, j (ε (y * b s)) * b' s = y

namespace IsCornerTrace

variable {j p p'} {ε : R →+ R'} {m : ℕ} {b b' : Fin m → R} (h : IsCornerTrace j p p' ε b b')
  (hp : IsIdempotentElem p) (hp' : IsIdempotentElem p')

include h hp'

/-- The value of the trace on what lies between the copies of `p'` is in the small corner. -/
theorem map_mem_corner {y : R} (h₁ : j p' * y = y) (h₂ : y * j p' = y) :
    p' * ε y = ε y ∧ ε y * p' = ε y :=
  ⟨by rw [← h.map_mul_left p' hp'.eq hp'.eq, h₁],
    by rw [← h.map_mul_right p' hp'.eq hp'.eq, h₂]⟩

/-- The coefficient of an element of the first strip at a basis element. -/
def leftCoeff (y : Strip (NonUnitalRingHom.id R) hp j hp') (s : Fin m) : hp'.Corner :=
  toCorner hp' (ε (b' s * y.val))
    (h.map_mem_corner hp' (by rw [← mul_assoc, (h.right_mem s).1])
      (by rw [mul_assoc, y.val_right])).1
    (h.map_mem_corner hp' (by rw [← mul_assoc, (h.right_mem s).1])
      (by rw [mul_assoc, y.val_right])).2

/-- The coefficient of an element of the second strip at a basis element. -/
def rightCoeff (y : Strip j hp' (NonUnitalRingHom.id R) hp) (s : Fin m) : hp'.Corner :=
  toCorner hp' (ε (y.val * b s))
    (h.map_mem_corner hp' (by rw [← mul_assoc, y.left_val])
      (by rw [mul_assoc, (h.left_mem s).2])).1
    (h.map_mem_corner hp' (by rw [← mul_assoc, y.left_val])
      (by rw [mul_assoc, (h.left_mem s).2])).2

/-- A basis element in the first strip. -/
def leftElem (s : Fin m) : Strip (NonUnitalRingHom.id R) hp j hp' :=
  Strip.mk (b s) (h.left_mem s).1 (h.left_mem s).2

/-- A basis element in the second strip. -/
def rightElem (s : Fin m) : Strip j hp' (NonUnitalRingHom.id R) hp :=
  Strip.mk (b' s) (h.right_mem s).1 (h.right_mem s).2

/-- The expansion in the first strip. -/
theorem sum_leftElem (y : Strip (NonUnitalRingHom.id R) hp j hp') :
    ∑ s, op (h.leftCoeff hp hp' y s) • h.leftElem hp hp' s = y :=
  Strip.ext (by
    rw [Strip.val_sum]
    exact h.sum_left y.val y.left_val y.val_right)

/-- The expansion in the second strip. -/
theorem sum_rightElem (y : Strip j hp' (NonUnitalRingHom.id R) hp) :
    ∑ s, h.rightCoeff hp hp' y s • h.rightElem hp hp' s = y :=
  Strip.ext (by
    rw [Strip.val_sum]
    exact h.sum_right y.val y.left_val y.val_right)

/-- The first strip is projective over the small corner. -/
theorem projective_right :
    Module.Projective hp'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp j hp') :=
  Module.Projective.of_split
    { toFun := fun y s => op (h.leftCoeff hp hp' y s)
      map_add' := fun y y' => funext fun s => congrArg op (cornerVal_injective (by
        show ε (b' s * (y.val + y'.val)) = ε (b' s * y.val) + ε (b' s * y'.val)
        rw [mul_add, map_add]))
      map_smul' := fun a y => funext fun s => congrArg op (cornerVal_injective (by
        show ε (b' s * (y.val * j (cornerVal a.unop))) = ε (b' s * y.val) * cornerVal a.unop
        rw [← mul_assoc, h.map_mul_right _ (mul_cornerVal _) (cornerVal_mul_self _)])) }
    (Fintype.linearCombination hp'.Cornerᵐᵒᵖ (h.leftElem hp hp'))
    (LinearMap.ext fun y => h.sum_leftElem hp hp' y)

/-- The second strip is projective over the small corner. -/
theorem projective_left :
    Module.Projective hp'.Corner (Strip j hp' (NonUnitalRingHom.id R) hp) :=
  Module.Projective.of_split
    { toFun := fun y s => h.rightCoeff hp hp' y s
      map_add' := fun y y' => funext fun s => cornerVal_injective (by
        show ε ((y.val + y'.val) * b s) = ε (y.val * b s) + ε (y'.val * b s)
        rw [add_mul, map_add])
      map_smul' := fun a y => funext fun s => cornerVal_injective (by
        show ε (j (cornerVal a) * y.val * b s) = cornerVal a * ε (y.val * b s)
        rw [mul_assoc, h.map_mul_left _ (mul_cornerVal _) (cornerVal_mul_self _)]) }
    (Fintype.linearCombination hp'.Corner (h.rightElem hp hp'))
    (LinearMap.ext fun y => h.sum_rightElem hp hp' y)

/-- The trace of a product from the second strip and the first. -/
def pairing (w : Strip j hp' (NonUnitalRingHom.id R) hp)
    (v : Strip (NonUnitalRingHom.id R) hp j hp') : hp'.Corner :=
  toCorner hp' (ε (w.val * v.val))
    (h.map_mem_corner hp' (by rw [← mul_assoc, w.left_val])
      (by rw [mul_assoc, v.val_right])).1
    (h.map_mem_corner hp' (by rw [← mul_assoc, w.left_val])
      (by rw [mul_assoc, v.val_right])).2

attribute [local instance] tensorRightModule homRightModule

variable (N : Type u) [AddCommGroup N] [Module hp'.Cornerᵐᵒᵖ N]

/-- `N` tensored with the second strip is the homomorphisms out of the first into `N`, as right
modules over the large corner. -/
def tensorHomIso :
    BalancedTensorProduct hp'.Corner N (Strip j hp' (NonUnitalRingHom.id R) hp) ≃ₗ[hp.Cornerᵐᵒᵖ]
      (Strip (NonUnitalRingHom.id R) hp j hp' →ₗ[hp'.Cornerᵐᵒᵖ] N) := by
  let f : BalancedTensorProduct hp'.Corner N (Strip j hp' (NonUnitalRingHom.id R) hp) →+
      (Strip (NonUnitalRingHom.id R) hp j hp' →ₗ[hp'.Cornerᵐᵒᵖ] N) :=
    lift (AddMonoidHom.mk' (fun n => AddMonoidHom.mk' (fun w =>
        { toFun := fun v => op (h.pairing hp hp' w v) • n
          map_add' := fun v v' => by
            rw [← add_smul, ← op_add]
            exact congrArg (op · • n) (cornerVal_injective (by
              show ε (w.val * (v.val + v'.val)) = ε (w.val * v.val) + ε (w.val * v'.val)
              rw [mul_add, map_add]))
          map_smul' := fun a v => by
            obtain ⟨a, rfl⟩ := op_surjective a
            rw [RingHom.id_apply, ← mul_smul, ← op_mul]
            exact congrArg (op · • n) (cornerVal_injective (by
              show ε (w.val * (v.val * j (cornerVal a))) = ε (w.val * v.val) * cornerVal a
              rw [← mul_assoc, h.map_mul_right _ (mul_cornerVal _) (cornerVal_mul_self _)])) })
        fun w w' => LinearMap.ext fun v => by
          show op (h.pairing hp hp' (w + w') v) • n =
            op (h.pairing hp hp' w v) • n + op (h.pairing hp hp' w' v) • n
          rw [← add_smul, ← op_add]
          exact congrArg (op · • n) (cornerVal_injective (by
            show ε ((w.val + w'.val) * v.val) = ε (w.val * v.val) + ε (w'.val * v.val)
            rw [add_mul, map_add])))
        fun n n' => AddMonoidHom.ext fun w => LinearMap.ext fun v =>
          smul_add (op (h.pairing hp hp' w v)) n n')
      fun n a w => LinearMap.ext fun v => by
        show op (h.pairing hp hp' w v) • op a • n = op (h.pairing hp hp' (a • w) v) • n
        rw [← mul_smul, ← op_mul]
        exact congrArg (op · • n) (cornerVal_injective (by
          show cornerVal a * ε (w.val * v.val) = ε (j (cornerVal a) * w.val * v.val)
          rw [mul_assoc, h.map_mul_left _ (mul_cornerVal _) (cornerVal_mul_self _)]))
  let f' : BalancedTensorProduct hp'.Corner N (Strip j hp' (NonUnitalRingHom.id R) hp)
      →ₗ[hp.Cornerᵐᵒᵖ] (Strip (NonUnitalRingHom.id R) hp j hp' →ₗ[hp'.Cornerᵐᵒᵖ] N) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul n w =>
          refine LinearMap.ext fun v => ?_
          show op (h.pairing hp hp' (a • w) v) • n =
            op (h.pairing hp hp' w (a.unop • v)) • n
          exact congrArg (op · • n) (cornerVal_injective (by
            show ε (w.val * cornerVal a.unop * v.val) = ε (w.val * (cornerVal a.unop * v.val))
            rw [mul_assoc]))
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
  refine LinearEquiv.ofBijective f' (Function.bijective_iff_has_inverse.2
    ⟨fun g => ∑ s, tmulHom hp'.Corner N _ (g (h.leftElem hp hp' s)) (h.rightElem hp hp' s),
      fun z => ?_, fun g => LinearMap.ext fun v => ?_⟩)
  · induction z using tmul_induction with
    | zero => exact Finset.sum_eq_zero fun s _ => by simp
    | tmul n w =>
      show ∑ s, tmulHom hp'.Corner N _ (op (h.pairing hp hp' w (h.leftElem hp hp' s)) • n)
        (h.rightElem hp hp' s) = _
      simp only [tmulHom_balanced, ← map_sum]
      exact congrArg (tmulHom hp'.Corner N _ n) (h.sum_rightElem hp hp' w)
    | add z z' hz hz' =>
      simp only [map_add, LinearMap.add_apply, AddMonoidHom.add_apply, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hz hz'
  · show f (∑ s, tmulHom hp'.Corner N _ (g (h.leftElem hp hp' s)) (h.rightElem hp hp' s)) v = g v
    rw [map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← h.sum_leftElem hp hp' v, map_sum]
    exact Finset.sum_congr rfl fun s _ => (map_smul g (op (h.leftCoeff hp hp' v s)) _).symm

end IsCornerTrace

end FloerLinks.Webster

end
