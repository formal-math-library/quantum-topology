import Canon.Lemmas.Lie.YangBaxterTriple
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Brackets of commuting actions of a Lie algebra

Let a Lie algebra `L` act by derivations on a commutative algebra `B` in several commuting ways,
indexed by a finite set `V`.  A family `K v w` of tensors with `K w v = - comm (K v w)` gives the
antisymmetric biderivation that sums, over the pairs `(v, w)`, the action of `K v w` with one leg in
the action `v` and the other in the action `w`.  Its Jacobiator is given by the triple Yang-Baxter
expressions of the family.

## Main definitions

* `LieAlgebra.bivectorBracket`: the biderivation of a tensor of two actions.
* `LieAlgebra.trivectorValue`: the value of a tensor of three actions.
* `LieAlgebra.halfEdgeBracket`: the biderivation of a family.

## Main results

* `LieAlgebra.halfEdgeBracket_jacobiator`: the Jacobiator.
-/

open TensorProduct

noncomputable section

namespace LieAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {B : Type*} [CommRing B] [Algebra R B]

/-- The bilinear map `(f, g) ↦ ∑ u x f * w y g`, for the tensor `∑ x ⊗ y`. -/
def bivectorBracket (u w : L →ₗ[R] B →ₗ[R] B) : L ⊗[R] L →ₗ[R] B →ₗ[R] B →ₗ[R] B :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun x y => (LinearMap.mul R B).compl₁₂ (u x) (w y))
    (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp [mul_add]) (fun _ _ _ => by ext; simp)

@[simp]
theorem bivectorBracket_tmul (u w : L →ₗ[R] B →ₗ[R] B) (x y : L) (f g : B) :
    bivectorBracket u w (x ⊗ₜ y) f g = u x f * w y g := by
  simp [bivectorBracket]

/-- Exchanging the actions exchanges the legs and the arguments. -/
theorem bivectorBracket_swap (u w : L →ₗ[R] B →ₗ[R] B) (s : L ⊗[R] L) (f g : B) :
    bivectorBracket u w s f g = bivectorBracket w u (TensorProduct.comm R L L s) g f := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add s s' h h' => simp [h, h']

/-- The value `∑ u x f * (v y g * w z h)` of a tensor `∑ x ⊗ y ⊗ z`. -/
def trivectorValue (u v w : L →ₗ[R] B →ₗ[R] B) (f g h : B) : L ⊗[R] (L ⊗[R] L) →ₗ[R] B :=
  TensorProduct.lift ((LinearMap.mul R B).compl₁₂ (u.flip f)
    (TensorProduct.lift ((LinearMap.mul R B).compl₁₂ (v.flip g) (w.flip h))))

@[simp]
theorem trivectorValue_tmul (u v w : L →ₗ[R] B →ₗ[R] B) (f g h : B) (x y z : L) :
    trivectorValue u v w f g h (x ⊗ₜ (y ⊗ₜ z)) = u x f * (v y g * w z h) := by
  simp [trivectorValue]

variable {V : Type*} [Fintype V] (α : V → L →ₗ[R] B →ₗ[R] B) (K : V → V → L ⊗[R] L)

/-- The biderivation of the family `K` through the actions `α`. -/
def halfEdgeBracket : B →ₗ[R] B →ₗ[R] B :=
  ∑ v, ∑ w, bivectorBracket (α v) (α w) (K v w)

theorem halfEdgeBracket_apply (f g : B) :
    halfEdgeBracket α K f g = ∑ v, ∑ w, bivectorBracket (α v) (α w) (K v w) f g := by
  simp [halfEdgeBracket]

variable {α K}

/-- The bracket is antisymmetric. -/
theorem halfEdgeBracket_swap (hK : ∀ v w, TensorProduct.comm R L L (K v w) = -K w v) (f g : B) :
    halfEdgeBracket α K f g = -halfEdgeBracket α K g f := by
  rw [halfEdgeBracket_apply, halfEdgeBracket_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [bivectorBracket_swap, hK, map_neg]
  simp

/-- The bracket is a derivation in its second argument. -/
theorem halfEdgeBracket_leibniz (hα : ∀ v x f g, α v x (f * g) = f * α v x g + α v x f * g)
    (f g h : B) :
    halfEdgeBracket α K f (g * h) =
      halfEdgeBracket α K f g * h + g * halfEdgeBracket α K f h := by
  have key : ∀ v w (s : L ⊗[R] L), bivectorBracket (α v) (α w) s f (g * h) =
      bivectorBracket (α v) (α w) s f g * h + g * bivectorBracket (α v) (α w) s f h := by
    intro v w s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [bivectorBracket_tmul, bivectorBracket_tmul, bivectorBracket_tmul, hα]
      ring
    | add s s' hs hs' => simp [hs, hs']; ring
  simp only [halfEdgeBracket_apply, key, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]

end LieAlgebra

namespace LieAlgebra

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {B : Type*} [CommRing B] [Algebra R B] {V : Type*} [Fintype V] [DecidableEq V]
  {α : V → L →ₗ[R] B →ₗ[R] B} {K : V → V → L ⊗[R] L}

/-- The cyclic exchange `x ⊗ y ⊗ z ↦ z ⊗ x ⊗ y` of three legs. -/
def rotateLegs : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  (TensorProduct.comm R (L ⊗[R] L) L).toLinearMap ∘ₗ
    (TensorProduct.assoc R L L L).symm.toLinearMap

omit [Fintype V] [DecidableEq V] in
/-- The value with the arguments rotated is the value of the rotated tensor. -/
theorem trivectorValue_rotate (u v w : L →ₗ[R] B →ₗ[R] B) (f g h : B) (X : L ⊗[R] (L ⊗[R] L)) :
    trivectorValue u v w g h f X = trivectorValue w u v f g h (rotateLegs X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp [hX, hY]
  | tmul x yz =>
    induction yz using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [TensorProduct.tmul_add, hy, hz]
    | tmul y z =>
      simp [rotateLegs]
      ring

/-- The rotated bracket in the middle leg is the bracket in the last leg. -/
theorem rotateLegs_legBracketTwo (s s' : L ⊗[R] L) :
    rotateLegs (legBracketTwo R s s') =
      -legBracketThree R (TensorProduct.comm R L L s') s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, neg_add]
  | tmul x y =>
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, neg_add]
    | tmul p q =>
      rw [legBracketTwo_tmul, TensorProduct.comm_tmul, legBracketThree_tmul]
      simp only [rotateLegs, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul]
      rw [← lie_skew y p, TensorProduct.tmul_neg, TensorProduct.tmul_neg]

/-- The bracket in the middle leg rotated twice is the bracket in the first leg. -/
theorem rotateLegs_rotateLegs_legBracketTwo (s s' : L ⊗[R] L) :
    rotateLegs (rotateLegs (legBracketTwo R s s')) =
      -legBracketOne R s' (TensorProduct.comm R L L s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, neg_add]
  | tmul x y =>
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, neg_add]
    | tmul p q =>
      rw [legBracketTwo_tmul, TensorProduct.comm_tmul, legBracketOne_tmul]
      simp only [rotateLegs, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul]
      rw [← lie_skew y p, TensorProduct.neg_tmul]

/-- The form `(x ⊗ y, p ⊗ q) ↦ u x * m y p * z q`. -/
def middleForm (u z : L →ₗ[R] B) (m : L →ₗ[R] L →ₗ[R] B) :
    L ⊗[R] L →ₗ[R] L ⊗[R] L →ₗ[R] B :=
  TensorProduct.curry <| TensorProduct.lift
      ((LinearMap.mul R B).compl₁₂ (TensorProduct.lift ((LinearMap.mul R B).compl₁₂ u LinearMap.id))
        z) ∘ₗ
    (TensorProduct.map (TensorProduct.map LinearMap.id (TensorProduct.lift m)) LinearMap.id) ∘ₗ
      (TensorProduct.map (TensorProduct.assoc R L L L).toLinearMap LinearMap.id) ∘ₗ
        (TensorProduct.assoc R (L ⊗[R] L) L L).symm.toLinearMap

@[simp]
theorem middleForm_tmul (u z : L →ₗ[R] B) (m : L →ₗ[R] L →ₗ[R] B) (x y p q : L) :
    middleForm u z m (x ⊗ₜ y) (p ⊗ₜ q) = u x * m y p * z q := by
  simp [middleForm]

/-- The Jacobiator of the bracket is the sum over triples of the triple Yang-Baxter expressions of
the family. -/
theorem halfEdgeBracket_jacobiator (hK : ∀ v w, TensorProduct.comm R L L (K v w) = -K w v)
    (hα : ∀ v x f g, α v x (f * g) = f * α v x g + α v x f * g)
    (hlie : ∀ v w x y f, α v x (α w y f) - α w y (α v x f) =
      if v = w then α v ⁅x, y⁆ f else 0) (f g h : B) :
    halfEdgeBracket α K f (halfEdgeBracket α K g h) +
        halfEdgeBracket α K g (halfEdgeBracket α K h f) +
        halfEdgeBracket α K h (halfEdgeBracket α K f g) =
      ∑ a, ∑ b, ∑ d, trivectorValue (α a) (α b) (α d) f g h
        (yangBaxterTriple R (K a b) (K a d) (K b d)) := by
  -- the terms in which `g` is differentiated twice, in the two orders
  obtain ⟨P, hP⟩ : ∃ P : B → B → B → V → V → V → V → B, ∀ f g h v w a b, P f g h v w a b =
      middleForm ((α v).flip f) ((α b).flip h) ((α w).compl₂ ((α a).flip g)) (K v w) (K a b) :=
    ⟨_, fun _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N : B → B → B → V → V → V → V → B, ∀ f g h v w a b, N f g h v w a b =
      middleForm ((α v).flip f) ((α b).flip h) (((α a).compl₂ ((α w).flip g)).flip) (K v w)
        (K a b) :=
    ⟨_, fun _ _ _ _ _ _ _ => rfl⟩
  let S : (V → V → V → V → B) → B := fun F => ∑ v, ∑ w, ∑ a, ∑ b, F v w a b
  have hsplit : ∀ f g h : B,
      halfEdgeBracket α K f (halfEdgeBracket α K g h) = S (P f g h) - S (N g h f) := by
    intro f g h
    have hterm : ∀ v w a b, bivectorBracket (α v) (α w) (K v w) f
        (bivectorBracket (α a) (α b) (K a b) g h) = P f g h v w a b - N g h f a b w v := by
      intro v w a b
      have hwv : -K w v = TensorProduct.comm R L L (K v w) := (hK v w).symm
      simp only [hP, hN', sub_eq_add_neg, ← map_neg, hwv]
      induction K v w using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']; abel
      | tmul x y =>
        induction K a b using TensorProduct.induction_on with
        | zero => simp
        | add s s' hs hs' =>
          simp only [map_add, LinearMap.add_apply, bivectorBracket_tmul] at hs hs' ⊢
          rw [hs, hs']
          abel
        | tmul p q =>
          simp only [bivectorBracket_tmul, TensorProduct.comm_tmul, middleForm_tmul, hα,
            LinearMap.compl₂_apply, LinearMap.flip_apply]
          ring
    have hN : ∑ v, ∑ w, ∑ a, ∑ b, N g h f a b w v = S (N g h f) := by
      calc ∑ v, ∑ w, ∑ a, ∑ b, N g h f a b w v
          = ∑ v, ∑ a, ∑ w, ∑ b, N g h f a b w v :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ a, ∑ v, ∑ w, ∑ b, N g h f a b w v := Finset.sum_comm
        _ = ∑ a, ∑ v, ∑ b, ∑ w, N g h f a b w v :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ v, ∑ w, N g h f a b w v :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ w, ∑ v, N g h f a b w v :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = S (N g h f) := rfl
    rw [← hN]
    simp only [S, ← Finset.sum_sub_distrib]
    rw [halfEdgeBracket_apply]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [halfEdgeBracket_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => hterm v w a b
  let T : B → B → B → V → V → V → B := fun f g h v w b =>
    trivectorValue (α v) (α w) (α b) f g h (legBracketTwo R (K v w) (K w b))
  have hcomm : ∀ f g h : B, S (P f g h) - S (N f g h) = ∑ v, ∑ w, ∑ b, T f g h v w b := by
    intro f g h
    simp only [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ a, P f g h v w a b - N f g h v w a b = if w = a then T f g h v w b else 0 := by
      intro a
      simp only [hP, hN', T]
      generalize hs : K v w = s
      rcases eq_or_ne w a with rfl | hwa
      · rw [if_pos rfl]
        generalize K w b = s'
        clear hs
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, LinearMap.add_apply, ← hs, ← ht]; abel
        | tmul x y =>
          induction s' using TensorProduct.induction_on with
          | zero => simp
          | add s t hs ht => simp only [map_add, ← hs, ← ht]; abel
          | tmul p q =>
            simp only [middleForm_tmul, legBracketTwo_tmul, trivectorValue_tmul,
              LinearMap.compl₂_apply, LinearMap.flip_apply]
            have := hlie w w y p g
            rw [if_pos rfl] at this
            rw [← this]
            ring
      · rw [if_neg hwa]
        generalize K a b = s'
        clear hs
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht =>
          simp only [map_add, LinearMap.add_apply]
          rw [add_sub_add_comm, hs, ht, add_zero]
        | tmul x y =>
          induction s' using TensorProduct.induction_on with
          | zero => simp
          | add s t hs ht =>
            simp only [map_add]
            rw [add_sub_add_comm, hs, ht, add_zero]
          | tmul p q =>
            simp only [middleForm_tmul, LinearMap.compl₂_apply, LinearMap.flip_apply]
            have := hlie w a y p g
            rw [if_neg hwa] at this
            rw [sub_eq_zero.1 this, sub_self]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h₁ : ∀ v w b, T g h f v w b =
      trivectorValue (α b) (α v) (α w) f g h (legBracketThree R (K b w) (K v w)) := by
    intro v w b
    simp only [T]
    rw [trivectorValue_rotate, rotateLegs_legBracketTwo, hK]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have h₂ : ∀ v w b, T h f g v w b =
      trivectorValue (α w) (α b) (α v) f g h (legBracketOne R (K w b) (K w v)) := by
    intro v w b
    simp only [T]
    rw [trivectorValue_rotate (f := g) (g := h) (h := f), trivectorValue_rotate,
      rotateLegs_rotateLegs_legBracketTwo, hK]
    simp only [map_neg, neg_neg]
  have hall := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hcomm f g h) (hcomm g h f)) (hcomm h f g)
  rw [hsplit, hsplit, hsplit]
  calc _ = (S (P f g h) - S (N f g h)) + (S (P g h f) - S (N g h f)) +
        (S (P h f g) - S (N h f g)) := by ring
    _ = _ := hall
    _ = _ := by
      simp only [h₁, h₂, yangBaxterTriple, map_add, Finset.sum_add_distrib, T]
      rw [add_comm (∑ v, ∑ w, ∑ b, trivectorValue (α v) (α w) (α b) f g h
        (legBracketTwo R (K v w) (K w b)))]
      conv_lhs =>
        enter [2]
        rw [Finset.sum_comm]
        arg 2
        ext w
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [1, 1]
        arg 2
        ext v
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [1, 1]
        rw [Finset.sum_comm]
      ring

end LieAlgebra
