/-
The algebra of functions on a finite set with a binary operation: comultiplication,
evaluation maps on its tensor powers, and elements of the tensor powers with prescribed
values.
-/
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.TensorProduct.Pi
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Function algebras of finite magmas

For a finite set `M` and a commutative ring `k`, the algebra `M → k` of functions has the
indicator functions as a basis of orthogonal idempotents, and its tensor powers are the
function algebras of the powers of `M`. This file makes that explicit through evaluation
maps: `Hopf.FunAlg.evalTwo k a b`, `evalThree k a b c` and `evalFour k a b c d` are the
algebra maps from the tensor powers (bracketed to the left) to `k` that evaluate each leg
at a point, and an element is determined by its evaluations.

A binary operation `m` on `M` gives the comultiplication `Hopf.FunAlg.comul k m`, with
`(comul k m f)(a, b) = f (m a b)`, and a point `e` gives the counit, evaluation at `e`.
The file computes the evaluations of the leg maps that occur in the laws of a
quasi-bialgebra, so that each law for these data becomes a pointwise identity on `M`.
-/

open TensorProduct

namespace Hopf

namespace FunAlg

universe u v v' w

set_option maxSynthPendingDepth 2

section Eval

variable (k : Type u) [CommRing k] {M : Type v} {M' : Type v'}

/-- Evaluation of the last leg at a point: the algebra map `A ⊗ (M → k) → A` sending
`a ⊗ f` to `f c • a`. -/
def evalLast (A : Type w) [Ring A] [Algebra k A] (c : M) : A ⊗[k] (M → k) →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Pi.evalAlgHom k (fun _ : M => k) c))

/-- Pullback of functions along a map `σ : M → M'`, as an algebra map. -/
def pull (σ : M → M') : (M' → k) →ₐ[k] (M → k) :=
  AlgHom.pi fun a => Pi.evalAlgHom k (fun _ : M' => k) (σ a)

/-- Evaluation of a two-fold tensor at a pair of points. -/
def evalTwo (a b : M) : (M → k) ⊗[k] (M → k) →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : M => k) a).comp (evalLast k (M → k) b)

/-- Evaluation of a three-fold tensor at a triple of points. -/
def evalThree (a b c : M) : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k) →ₐ[k] k :=
  (evalTwo k a b).comp (evalLast k ((M → k) ⊗[k] (M → k)) c)

/-- Evaluation of a four-fold tensor at a quadruple of points. -/
def evalFour (a b c d : M) :
    (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k) →ₐ[k] k :=
  (evalThree k a b c).comp (evalLast k (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) d)

/-- The counit of the function algebra: evaluation at the point `e`. -/
def counit (e : M) : (M → k) →ₐ[k] k :=
  Pi.evalAlgHom k (fun _ : M => k) e

variable {k}

/-- The value of a pulled back function. -/
@[simp]
theorem pull_apply (σ : M → M') (f : M' → k) (a : M) : pull k σ f a = f (σ a) :=
  rfl

/-- The counit evaluates at the chosen point. -/
@[simp]
theorem counit_apply (e : M) (f : M → k) : counit k e f = f e :=
  rfl

section

variable {A : Type w} [Ring A] [Algebra k A]

/-- The value of `evalLast` on a pure tensor. -/
@[simp]
theorem evalLast_tmul (c : M) (a : A) (f : M → k) :
    evalLast k A c (a ⊗ₜ[k] f) = f c • a := by
  simp [evalLast]

/-- `evalLast` is natural in the first factor. -/
@[simp]
theorem evalLast_map {B : Type*} [Ring B] [Algebra k B] (F : A →ₐ[k] B) (c : M)
    (x : A ⊗[k] (M → k)) :
    evalLast k B c (Algebra.TensorProduct.map F (AlgHom.id k (M → k)) x) =
      F (evalLast k A c x) := by
  induction x with
  | zero => simp
  | tmul a f => simp
  | add x y hx hy => simp [hx, hy]

/-- Pulling back the last leg along `σ` and evaluating at `c` evaluates at `σ c`. -/
@[simp]
theorem evalLast_map_pull (σ : M → M') (c : M) (x : A ⊗[k] (M' → k)) :
    evalLast k A c (Algebra.TensorProduct.map (AlgHom.id k A) (pull k σ) x) =
      evalLast k A (σ c) x := by
  induction x with
  | zero => simp
  | tmul a f => simp
  | add x y hx hy => simp [hx, hy]

end

/-- `evalTwo` as an iterated evaluation. -/
theorem evalTwo_apply (a b : M) (x : (M → k) ⊗[k] (M → k)) :
    evalTwo k a b x = evalLast k (M → k) b x a :=
  rfl

/-- `evalThree` as an iterated evaluation. -/
theorem evalThree_apply (a b c : M) (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalThree k a b c x = evalTwo k a b (evalLast k ((M → k) ⊗[k] (M → k)) c x) :=
  rfl

/-- `evalFour` as an iterated evaluation. -/
theorem evalFour_apply (a b c d : M)
    (x : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalFour k a b c d x =
      evalThree k a b c (evalLast k (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) d x) :=
  rfl

/-- The value of `evalTwo` on a pure tensor. -/
@[simp]
theorem evalTwo_tmul (a b : M) (f g : M → k) :
    evalTwo k a b (f ⊗ₜ[k] g) = f a * g b := by
  simp [evalTwo_apply, mul_comm]

/-- The value of `evalThree` on a pure tensor. -/
@[simp]
theorem evalThree_tmul (a b c : M) (x : (M → k) ⊗[k] (M → k)) (h : M → k) :
    evalThree k a b c (x ⊗ₜ[k] h) = evalTwo k a b x * h c := by
  simp [evalThree_apply, mul_comm]

/-- The value of `evalFour` on a pure tensor. -/
@[simp]
theorem evalFour_tmul (a b c d : M) (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))
    (h : M → k) :
    evalFour k a b c d (x ⊗ₜ[k] h) = evalThree k a b c x * h d := by
  simp [evalFour_apply, mul_comm]

/-- `evalTwo` in terms of Mathlib's maps: evaluate each leg and multiply. -/
theorem lmul'_map_eval (a b : M) (x : (M → k) ⊗[k] (M → k)) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (Pi.evalAlgHom k (fun _ : M => k) a) (Pi.evalAlgHom k (fun _ : M => k) b) x) =
      evalTwo k a b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- `evalThree` in terms of Mathlib's maps: evaluate each leg and multiply. -/
theorem lmul'_map_lmul'_map_eval (a b c : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
        (Pi.evalAlgHom k (fun _ : M => k) a) (Pi.evalAlgHom k (fun _ : M => k) b)))
      (Pi.evalAlgHom k (fun _ : M => k) c) x) = evalThree k a b c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => simp [lmul'_map_eval]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- `evalTwo` preserves `1`; a form of `map_one` that needs no instance search on the
tensor power. -/
@[simp]
theorem evalTwo_one (a b : M) : evalTwo k a b 1 = 1 :=
  map_one _

/-- `evalTwo` preserves products. -/
theorem evalTwo_mul (a b : M) (x y : (M → k) ⊗[k] (M → k)) :
    evalTwo k a b (x * y) = evalTwo k a b x * evalTwo k a b y :=
  map_mul _ x y

/-- `evalThree` preserves `1`. -/
@[simp]
theorem evalThree_one (a b c : M) : evalThree k a b c 1 = 1 :=
  map_one _

/-- `evalThree` preserves products. -/
theorem evalThree_mul (a b c : M) (x y : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalThree k a b c (x * y) = evalThree k a b c x * evalThree k a b c y :=
  map_mul _ x y

/-- Evaluating `1 ⊗ g`. -/
@[simp]
theorem evalTwo_includeRight (a b : M) (g : M → k) :
    evalTwo k a b (Algebra.TensorProduct.includeRight g) = g b := by
  simp [Algebra.TensorProduct.includeRight_apply]

/-- Evaluating `x ⊗ 1` in the triple tensor power. -/
@[simp]
theorem evalThree_includeLeft (a b c : M) (x : (M → k) ⊗[k] (M → k)) :
    evalThree k a b c ((Algebra.TensorProduct.includeLeft :
      (M → k) ⊗[k] (M → k) →ₐ[k] ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) x) =
      evalTwo k a b x := by
  simp [Algebra.TensorProduct.includeLeft_apply]

/-- Evaluating the image of `f ⊗ g` under `f ⊗ g ↦ 1 ⊗ f ⊗ g`. -/
@[simp]
theorem evalThree_map_includeRight (a b c : M) (x : (M → k) ⊗[k] (M → k)) :
    evalThree k a b c (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
      (AlgHom.id k (M → k)) x) = evalTwo k b c x := by
  rw [evalThree_apply, evalLast_map, evalTwo_includeRight, evalTwo_apply]

/-- Evaluating the image of `f ⊗ g` under `f ⊗ g ↦ f ⊗ 1 ⊗ g`. -/
@[simp]
theorem evalThree_map_includeLeft (a b c : M) (x : (M → k) ⊗[k] (M → k)) :
    evalThree k a b c (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
      (AlgHom.id k (M → k)) x) = evalTwo k a c x := by
  rw [evalThree_apply, evalLast_map]
  simp [Algebra.TensorProduct.includeLeft_apply, evalTwo_apply]

/-- Evaluating `1 ⊗ x` in the fourfold tensor power. -/
@[simp]
theorem evalFour_map_map_includeRight (a b c d : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalFour k a b c d (Algebra.TensorProduct.map (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
      (AlgHom.id k (M → k))) (AlgHom.id k (M → k)) x) = evalThree k b c d x := by
  rw [evalFour_apply, evalLast_map, evalThree_map_includeRight, evalThree_apply]

/-- Evaluating `x` with a `1` inserted in the second leg of the fourfold tensor power. -/
@[simp]
theorem evalFour_map_map_includeLeft (a b c d : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalFour k a b c d (Algebra.TensorProduct.map (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
      (AlgHom.id k (M → k))) (AlgHom.id k (M → k)) x) = evalThree k a c d x := by
  rw [evalFour_apply, evalLast_map, evalThree_map_includeLeft, evalThree_apply]

/-- Evaluating after pulling back both legs of a two-fold tensor. -/
@[simp]
theorem evalTwo_map_pull (σ τ : M → M') (a b : M) (x : (M' → k) ⊗[k] (M' → k)) :
    evalTwo k a b (Algebra.TensorProduct.map (pull k σ) (pull k τ) x) =
      evalTwo k (σ a) (τ b) x := by
  induction x with
  | zero => simp
  | tmul f g => simp
  | add x y hx hy => simp [hx, hy]

/-- Evaluating after pulling back the three legs of a three-fold tensor. -/
@[simp]
theorem evalThree_map_pull (σ τ ρ : M → M') (a b c : M)
    (x : ((M' → k) ⊗[k] (M' → k)) ⊗[k] (M' → k)) :
    evalThree k a b c (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (pull k σ) (pull k τ)) (pull k ρ) x) =
      evalThree k (σ a) (τ b) (ρ c) x := by
  induction x with
  | zero => simp
  | tmul y h => simp
  | add x y hx hy => simp [hx, hy]

/-- Applying the counit to the first leg of a two-fold tensor evaluates that leg at `e`. -/
@[simp]
theorem lid_map_counit_apply (e a : M) (x : (M → k) ⊗[k] (M → k)) :
    Algebra.TensorProduct.lid k (M → k)
      (Algebra.TensorProduct.map (counit k e) (AlgHom.id k (M → k)) x) a =
      evalTwo k e a x := by
  induction x with
  | zero => simp
  | tmul f g => simp
  | add x y hx hy => simp [hx, hy]

/-- Applying the counit to the second leg of a two-fold tensor evaluates that leg at
`e`. -/
@[simp]
theorem rid_map_counit_apply (e a : M) (x : (M → k) ⊗[k] (M → k)) :
    Algebra.TensorProduct.rid k k (M → k)
      (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (counit k e) x) a =
      evalTwo k a e x := by
  induction x with
  | zero => simp
  | tmul f g => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- Applying the counit to the middle leg of a three-fold tensor evaluates that leg at
`e`. -/
@[simp]
theorem evalTwo_map_rid_counit (e a c : M) (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalTwo k a c (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (counit k e)))
      (AlgHom.id k (M → k)) x) = evalThree k a e c x := by
  induction x with
  | zero => simp
  | tmul y h => simp
  | add x y hx hy => simp [hx, hy]

/-- The value at a point of a two-fold tensor whose legs are pulled back and multiplied
together with an inserted function. -/
theorem mulInsertTwo_pull_apply (σ τ : M → M) (α : M → k) (g : M)
    (x : (M → k) ⊗[k] (M → k)) :
    mulInsertTwo (pull k σ).toLinearMap α (pull k τ).toLinearMap x g =
      evalTwo k (σ g) (τ g) x * α g := by
  induction x with
  | zero => simp
  | tmul f h => simp; ring
  | add x y hx hy => simp [hx, hy, add_mul]

/-- The value at a point of a three-fold tensor whose legs are pulled back and multiplied
together with two inserted functions. -/
theorem mulInsertThree_pull_apply (σ τ ρ : M → M) (α β : M → k) (g : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    mulInsertThree (pull k σ).toLinearMap α (pull k τ).toLinearMap β
      (pull k ρ).toLinearMap x g = evalThree k (σ g) (τ g) (ρ g) x * α g * β g := by
  induction x with
  | zero => simp
  | tmul y h =>
    simp only [mulInsertThree, LinearMap.coe_comp, Function.comp_apply, map_tmul,
      LinearMap.mulRight_apply, LinearMap.mul'_apply, Pi.mul_apply, AlgHom.toLinearMap_apply,
      pull_apply, evalThree_tmul, mulInsertTwo_pull_apply]
    ring
  | add x y hx hy => simp [hx, hy, add_mul]

/-- The value at a point of a two-fold tensor whose first leg goes through a linear map
`S` and is multiplied with an inserted function and the second leg: the second leg is
evaluated first. -/
theorem mulInsertTwo_id_apply (S : (M → k) →ₗ[k] (M → k)) (α : M → k) (g : M)
    (x : (M → k) ⊗[k] (M → k)) :
    mulInsertTwo S α LinearMap.id x g = S (evalLast k (M → k) g x) g * α g := by
  induction x with
  | zero => simp
  | tmul f h => simp; ring
  | add x y hx hy => simp [hx, hy, add_mul]

/-- In the function algebra the second inserted function of `mulInsertThree` is a factor
of every value. -/
theorem mulInsertThree_apply_eq (f₁ f₂ f₃ : (M → k) →ₗ[k] (M → k)) (x y : M → k) (g : M)
    (t : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    mulInsertThree f₁ x f₂ y f₃ t g = y g * mulInsertThree f₁ x f₂ 1 f₃ t g := by
  induction t with
  | zero => simp
  | tmul u c =>
    simp only [mulInsertThree, LinearMap.coe_comp, Function.comp_apply, map_tmul,
      LinearMap.mulRight_apply, LinearMap.mul'_apply, Pi.mul_apply, Pi.one_apply]
    ring
  | add s t hs ht => simp [hs, ht, mul_add]

end Eval

section Finite

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

/-- Mathlib's identification of `A ⊗ (M → k)` with `M → A` is evaluation of the last leg
at each point. -/
theorem piScalarRight_apply {A : Type w} [Ring A] [Algebra k A] (x : A ⊗[k] (M → k))
    (c : M) : Algebra.TensorProduct.piScalarRight k k A M x c = evalLast k A c x := by
  induction x with
  | zero => simp
  | tmul a f => simp
  | add x y hx hy => simp [hx, hy]

/-- An element of `A ⊗ (M → k)` is determined by the evaluations of its last leg. -/
theorem ext_evalLast {A : Type w} [Ring A] [Algebra k A] {x y : A ⊗[k] (M → k)}
    (h : ∀ c, evalLast k A c x = evalLast k A c y) : x = y := by
  apply (Algebra.TensorProduct.piScalarRight k k A M).injective
  funext c
  rw [piScalarRight_apply, piScalarRight_apply, h]

/-- A two-fold tensor is determined by its evaluations. -/
theorem ext_evalTwo {x y : (M → k) ⊗[k] (M → k)}
    (h : ∀ a b, evalTwo k a b x = evalTwo k a b y) : x = y :=
  ext_evalLast fun b => funext fun a => h a b

/-- A three-fold tensor is determined by its evaluations. -/
theorem ext_evalThree {x y : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)}
    (h : ∀ a b c, evalThree k a b c x = evalThree k a b c y) : x = y :=
  ext_evalLast fun c => ext_evalTwo fun a b => h a b c

/-- A four-fold tensor is determined by its evaluations. -/
theorem ext_evalFour {x y : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k)}
    (h : ∀ a b c d, evalFour k a b c d x = evalFour k a b c d y) : x = y :=
  ext_evalLast fun d => ext_evalThree fun a b c => h a b c d

variable (k) in
/-- The comultiplication of the function algebra defined by a binary operation `m` on
`M`: the function `f` goes to the two-fold tensor with values `f (m a b)`. -/
def comul (m : M → M → M) : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k) :=
  (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm.toAlgHom.comp
    (AlgHom.pi fun b => pull k fun a => m a b)

/-- Evaluating the last leg of `comul k m f` at `b` gives `a ↦ f (m a b)`. -/
@[simp]
theorem evalLast_comul (m : M → M → M) (f : M → k) (b : M) :
    evalLast k (M → k) b (comul k m f) = pull k (fun a => m a b) f := by
  rw [← piScalarRight_apply]
  simp [comul]

/-- The values of `comul k m f` are `f (m a b)`. -/
@[simp]
theorem evalTwo_comul (m : M → M → M) (f : M → k) (a b : M) :
    evalTwo k a b (comul k m f) = f (m a b) := by
  rw [evalTwo_apply, evalLast_comul, pull_apply]

/-- Evaluating the last leg of `(id ⊗ Δ)(x)` leaves the previous leg pulled back along
multiplication by the point on the right. -/
theorem evalLast_comulLast {A : Type w} [Ring A] [Algebra k A] (m : M → M → M) (d : M)
    (x : A ⊗[k] (M → k)) :
    evalLast k (A ⊗[k] (M → k)) d (comulLast A (comul k m) x) =
      Algebra.TensorProduct.map (AlgHom.id k A) (pull k fun c => m c d) x := by
  induction x with
  | zero => simp
  | tmul a f =>
    rw [comulLast_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      ← evalLast_comul m f d]
    generalize comul k m f = y
    induction y with
    | zero => simp
    | tmul g h => simp
    | add y z hy hz => simp [hy, hz, tmul_add]
  | add x y hx hy => simp [hx, hy]

/-- Evaluating the last two legs of `(id ⊗ Δ)(x)` at `c` and `d` evaluates the last leg of
`x` at `m c d`. -/
@[simp]
theorem evalLast_evalLast_comulLast {A : Type w} [Ring A] [Algebra k A] (m : M → M → M)
    (c d : M) (x : A ⊗[k] (M → k)) :
    evalLast k A c (evalLast k (A ⊗[k] (M → k)) d (comulLast A (comul k m) x)) =
      evalLast k A (m c d) x := by
  rw [evalLast_comulLast, evalLast_map_pull]

/-- `(Δ ⊗ id)(x)` evaluated at `(a, b, c)` is `x` evaluated at `(m a b, c)`. -/
@[simp]
theorem evalThree_map_comul (m : M → M → M) (a b c : M) (x : (M → k) ⊗[k] (M → k)) :
    evalThree k a b c (Algebra.TensorProduct.map (comul k m) (AlgHom.id k (M → k)) x) =
      evalTwo k (m a b) c x := by
  rw [evalThree_apply, evalLast_map, evalTwo_comul, evalTwo_apply]

/-- `(id ⊗ Δ)(x)` evaluated at `(a, b, c)` is `x` evaluated at `(a, m b c)`. -/
@[simp]
theorem evalThree_comulLast (m : M → M → M) (a b c : M) (x : (M → k) ⊗[k] (M → k)) :
    evalThree k a b c (comulLast (M → k) (comul k m) x) = evalTwo k a (m b c) x := by
  rw [evalThree_apply, evalTwo_apply, evalLast_evalLast_comulLast, evalTwo_apply]

/-- `(id ⊗ id ⊗ Δ)(x)` evaluated at `(a, b, c, d)` is `x` evaluated at `(a, b, m c d)`. -/
@[simp]
theorem evalFour_comulLast (m : M → M → M) (a b c d : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalFour k a b c d (comulLast ((M → k) ⊗[k] (M → k)) (comul k m) x) =
      evalThree k a b (m c d) x := by
  rw [evalFour_apply, evalThree_apply, evalLast_evalLast_comulLast, evalThree_apply]

/-- `(Δ ⊗ id ⊗ id)(x)` evaluated at `(a, b, c, d)` is `x` evaluated at `(m a b, c, d)`. -/
@[simp]
theorem evalFour_map_map_comul (m : M → M → M) (a b c d : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalFour k a b c d (Algebra.TensorProduct.map (Algebra.TensorProduct.map (comul k m)
      (AlgHom.id k (M → k))) (AlgHom.id k (M → k)) x) = evalThree k (m a b) c d x := by
  rw [evalFour_apply, evalLast_map, evalThree_map_comul, evalThree_apply]

/-- `(id ⊗ Δ ⊗ id)(x)` evaluated at `(a, b, c, d)` is `x` evaluated at `(a, m b c, d)`. -/
@[simp]
theorem evalFour_map_comulLast (m : M → M → M) (a b c d : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalFour k a b c d (Algebra.TensorProduct.map (comulLast (M → k) (comul k m))
      (AlgHom.id k (M → k)) x) = evalThree k a (m b c) d x := by
  rw [evalFour_apply, evalLast_map, evalThree_comulLast, evalThree_apply]

end Finite

section Elements

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

/-- The two-fold tensor with prescribed values `j a b`. -/
def tensorTwo (j : M → M → k) : (M → k) ⊗[k] (M → k) :=
  (Algebra.TensorProduct.piScalarRight k k (M → k) M).symm fun b a => j a b

/-- The values of `tensorTwo j`. -/
@[simp]
theorem evalTwo_tensorTwo (j : M → M → k) (a b : M) : evalTwo k a b (tensorTwo j) = j a b := by
  rw [evalTwo_apply, ← piScalarRight_apply, tensorTwo, AlgEquiv.apply_symm_apply]

/-- The three-fold tensor with prescribed values `w a b c`. -/
def tensorThree (w : M → M → M → k) : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k) :=
  (Algebra.TensorProduct.piScalarRight k k ((M → k) ⊗[k] (M → k)) M).symm fun c =>
    tensorTwo fun a b => w a b c

/-- The values of `tensorThree w`. -/
@[simp]
theorem evalThree_tensorThree (w : M → M → M → k) (a b c : M) :
    evalThree k a b c (tensorThree w) = w a b c := by
  rw [evalThree_apply, ← piScalarRight_apply, tensorThree, AlgEquiv.apply_symm_apply,
    evalTwo_tensorTwo]

/-- The invertible two-fold tensor with prescribed invertible values `j a b`. -/
def unitTwo (j : M → M → kˣ) : ((M → k) ⊗[k] (M → k))ˣ where
  val := tensorTwo fun a b => (j a b : k)
  inv := tensorTwo fun a b => ((j a b)⁻¹ : kˣ)
  val_inv := ext_evalTwo fun a b => by simp
  inv_val := ext_evalTwo fun a b => by simp

/-- The values of `unitTwo j`. -/
@[simp]
theorem evalTwo_unitTwo (j : M → M → kˣ) (a b : M) :
    evalTwo k a b (unitTwo j : (M → k) ⊗[k] (M → k)) = j a b :=
  evalTwo_tensorTwo _ a b

/-- The values of the inverse of `unitTwo j`. -/
@[simp]
theorem evalTwo_unitTwo_inv (j : M → M → kˣ) (a b : M) :
    evalTwo k a b ((unitTwo j)⁻¹ : ((M → k) ⊗[k] (M → k))ˣ) = ((j a b)⁻¹ : kˣ) :=
  evalTwo_tensorTwo _ a b

/-- The invertible three-fold tensor with prescribed invertible values `ω a b c`. -/
def unitThree (ω : M → M → M → kˣ) : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ where
  val := tensorThree fun a b c => (ω a b c : k)
  inv := tensorThree fun a b c => ((ω a b c)⁻¹ : kˣ)
  val_inv := ext_evalThree fun a b c => by simp
  inv_val := ext_evalThree fun a b c => by simp

/-- The values of `unitThree ω`. -/
@[simp]
theorem evalThree_unitThree (ω : M → M → M → kˣ) (a b c : M) :
    evalThree k a b c (unitThree ω : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) = ω a b c :=
  evalThree_tensorThree _ a b c

/-- The values of the inverse of `unitThree ω`. -/
@[simp]
theorem evalThree_unitThree_inv (ω : M → M → M → kˣ) (a b c : M) :
    evalThree k a b c ((unitThree ω)⁻¹ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ) =
      ((ω a b c)⁻¹ : kˣ) :=
  evalThree_tensorThree _ a b c

/-- The invertible three-fold tensor with all values `1` is `1`. -/
@[simp]
theorem unitThree_one : (unitThree fun _ _ _ : M => (1 : kˣ)) = 1 :=
  Units.ext (ext_evalThree fun a b c => by simp)

/-- The invertible two-fold tensor with all values `1` is `1`. -/
@[simp]
theorem unitTwo_one : (unitTwo fun _ _ : M => (1 : kˣ)) = 1 :=
  Units.ext (ext_evalTwo fun a b => by simp)

/-- Every invertible two-fold tensor is `unitTwo` of its values. -/
theorem eq_unitTwo (J : ((M → k) ⊗[k] (M → k))ˣ) :
    J = unitTwo fun a b => Units.map (evalTwo k a b : (M → k) ⊗[k] (M → k) →* k) J :=
  Units.ext (ext_evalTwo fun a b => by simp)

/-- Every invertible three-fold tensor is `unitThree` of its values. -/
theorem eq_unitThree (Φ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ) :
    Φ = unitThree fun a b c =>
      Units.map (evalThree k a b c : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k) →* k) Φ :=
  Units.ext (ext_evalThree fun a b c => by simp)

/-- `unitTwo` is injective. -/
theorem unitTwo_injective : Function.Injective (unitTwo : (M → M → kˣ) → _) := by
  intro j j' h
  funext a b
  apply Units.ext
  rw [← evalTwo_unitTwo j a b, h, evalTwo_unitTwo]

/-- `unitThree` is injective. -/
theorem unitThree_injective : Function.Injective (unitThree : (M → M → M → kˣ) → _) := by
  intro ω ω' h
  funext a b c
  apply Units.ext
  rw [← evalThree_unitThree ω a b c, h, evalThree_unitThree]

end Elements

section Laws

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

/-- Quasi-coassociativity of `comul k m` with respect to any invertible three-fold tensor
says that `m` is associative. -/
theorem comul_associator_iff [Nontrivial k] (m : M → M → M)
    (Φ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ) :
    (∀ h : M → k, comulLast (M → k) (comul k m) (comul k m h) * Φ.val =
      Φ.val * Algebra.TensorProduct.map (comul k m) (AlgHom.id k (M → k)) (comul k m h)) ↔
    ∀ a b c, m a (m b c) = m (m a b) c := by
  constructor
  · intro h a b c
    by_contra hne
    have h1 := congrArg (evalThree k a b c) (h (Pi.single (m a (m b c)) 1))
    have hu : IsUnit (evalThree k a b c Φ.val) := Φ.isUnit.map _
    simp [Ne.symm hne] at h1
    exact hu.ne_zero h1
  · intro h f
    refine ext_evalThree fun a b c => ?_
    simp [h a b c, mul_comm]

/-- The pentagon identity for `comul k m` and an invertible three-fold tensor, in terms of
the values of the tensor. -/
theorem pentagon_iff (m : M → M → M) (Φ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ) :
    comulLast ((M → k) ⊗[k] (M → k)) (comul k m) Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map (comul k m)
          (AlgHom.id k (M → k))) (AlgHom.id k (M → k)) Φ.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
          (AlgHom.id k (M → k))) (AlgHom.id k (M → k)) Φ.val *
        Algebra.TensorProduct.map (comulLast (M → k) (comul k m)) (AlgHom.id k (M → k))
          Φ.val * Φ.val ⊗ₜ[k] (1 : M → k) ↔
    ∀ a b c d, evalThree k a b (m c d) Φ.val * evalThree k (m a b) c d Φ.val =
      evalThree k b c d Φ.val * evalThree k a (m b c) d Φ.val * evalThree k a b c Φ.val := by
  constructor
  · intro h a b c d
    simpa using congrArg (evalFour k a b c d) h
  · intro h
    refine ext_evalFour fun a b c d => ?_
    simpa using h a b c d

/-- The left counit law for `comul k m` and evaluation at `e` says that `e` is a left
identity for `m`. -/
theorem counit_comul_iff [Nontrivial k] (m : M → M → M) (e : M) :
    (∀ h : M → k, Algebra.TensorProduct.lid k (M → k)
      (Algebra.TensorProduct.map (counit k e) (AlgHom.id k (M → k)) (comul k m h)) = h) ↔
    ∀ a, m e a = a := by
  constructor
  · intro h a
    by_contra hne
    have h1 := congrFun (h (Pi.single a 1)) a
    simp [hne] at h1
  · intro h f
    funext a
    simp [h a]

/-- The right counit law for `comul k m` and evaluation at `e` says that `e` is a right
identity for `m`. -/
theorem comul_counit_iff [Nontrivial k] (m : M → M → M) (e : M) :
    (∀ h : M → k, Algebra.TensorProduct.rid k k (M → k)
      (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (counit k e) (comul k m h)) = h) ↔
    ∀ a, m a e = a := by
  constructor
  · intro h a
    by_contra hne
    have h1 := congrFun (h (Pi.single a 1)) a
    simp [hne] at h1
  · intro h f
    funext a
    simp [h a]

/-- The normalisation of an invertible three-fold tensor with respect to evaluation at
`e`, in terms of its values. -/
theorem counit_associator_iff (e : M) (Φ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ) :
    Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (counit k e)))
      (AlgHom.id k (M → k)) Φ.val = 1 ↔
    ∀ a c, evalThree k a e c Φ.val = 1 := by
  constructor
  · intro h a c
    simpa using congrArg (evalTwo k a c) h
  · intro h
    refine ext_evalTwo fun a c => ?_
    simpa using h a c

end Laws

section Hom

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]
  {M' : Type v'} [Fintype M'] [DecidableEq M']

/-- Pullback along `σ` intertwines the comultiplications of `m'` and `m` exactly when `σ`
is multiplicative. -/
theorem comul_pull_iff [Nontrivial k] (m : M → M → M) (m' : M' → M' → M') (σ : M → M') :
    (∀ x : M' → k, comul k m (pull k σ x) =
      Algebra.TensorProduct.map (pull k σ) (pull k σ) (comul k m' x)) ↔
    ∀ a b, σ (m a b) = m' (σ a) (σ b) := by
  constructor
  · intro h a b
    by_contra hne
    have h1 := congrArg (evalTwo k a b) (h (Pi.single (σ (m a b)) 1))
    simp [Ne.symm hne] at h1
  · intro h x
    refine ext_evalTwo fun a b => ?_
    simp [h a b]

omit [Fintype M] [DecidableEq M] [Fintype M'] in
/-- Pullback along `σ` intertwines evaluation at `e'` and at `e` exactly when
`σ e = e'`. -/
theorem counit_pull_iff [Nontrivial k] (e : M) (e' : M') (σ : M → M') :
    (∀ x : M' → k, counit k e (pull k σ x) = counit k e' x) ↔ σ e = e' := by
  constructor
  · intro h
    by_contra hne
    have h1 := h (Pi.single (σ e) 1)
    simp [Ne.symm hne] at h1
  · rintro rfl x
    simp

omit [Fintype M'] [DecidableEq M'] in
/-- Pullback along `σ` on each leg sends one three-fold tensor to another exactly when
their values correspond. -/
theorem map_pull_eq_iff (σ : M → M') (x' : ((M' → k) ⊗[k] (M' → k)) ⊗[k] (M' → k))
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map (pull k σ) (pull k σ)) (pull k σ)
      x' = x ↔
    ∀ a b c, evalThree k (σ a) (σ b) (σ c) x' = evalThree k a b c x := by
  constructor
  · rintro rfl a b c
    simp
  · intro h
    refine ext_evalThree fun a b c => ?_
    simpa using h a b c

end Hom

section Antipode

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
/-- The identity map of the function algebra is pullback along the identity. -/
theorem id_eq_pull : (LinearMap.id : (M → k) →ₗ[k] (M → k)) = (pull k id).toLinearMap :=
  rfl

/-- The first antipode law for pullback along `σ` and the function `α`, pointwise. -/
theorem antipode_left_iff (m : M → M → M) (e : M) (σ : M → M) (α : M → k) :
    (∀ f : M → k, mulInsertTwo (pull k σ).toLinearMap α LinearMap.id (comul k m f) =
      counit k e f • α) ↔
    ∀ g, m (σ g) g = e ∨ α g = 0 := by
  constructor
  · intro h g
    by_contra hne
    rw [not_or] at hne
    have h1 := congrFun (h (Pi.single e 1)) g
    rw [id_eq_pull, mulInsertTwo_pull_apply] at h1
    simp [hne.1] at h1
    exact hne.2 h1.symm
  · intro h f
    funext g
    rw [id_eq_pull, mulInsertTwo_pull_apply]
    rcases h g with hg | hg
    · simp [hg]
    · simp [hg]

/-- The second antipode law for pullback along `σ` and the function `β`, pointwise. -/
theorem antipode_right_iff (m : M → M → M) (e : M) (σ : M → M) (β : M → k) :
    (∀ f : M → k, mulInsertTwo LinearMap.id β (pull k σ).toLinearMap (comul k m f) =
      counit k e f • β) ↔
    ∀ g, m g (σ g) = e ∨ β g = 0 := by
  constructor
  · intro h g
    by_contra hne
    rw [not_or] at hne
    have h1 := congrFun (h (Pi.single e 1)) g
    rw [id_eq_pull, mulInsertTwo_pull_apply] at h1
    simp [hne.1] at h1
    exact hne.2 h1.symm
  · intro h f
    funext g
    rw [id_eq_pull, mulInsertTwo_pull_apply]
    rcases h g with hg | hg
    · simp [hg]
    · simp [hg]

omit [Fintype M] [DecidableEq M] in
/-- The third antipode law for pullback along `σ`, pointwise. -/
theorem antipode_associator_iff (σ : M → M) (α β : M → k)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    mulInsertThree LinearMap.id β (pull k σ).toLinearMap α LinearMap.id x = 1 ↔
    ∀ g, evalThree k g (σ g) g x * β g * α g = 1 := by
  rw [id_eq_pull, funext_iff]
  refine forall_congr' fun g => ?_
  rw [mulInsertThree_pull_apply]
  rfl

omit [Fintype M] [DecidableEq M] in
/-- The fourth antipode law for pullback along `σ`, pointwise. -/
theorem antipode_associator_inv_iff (σ : M → M) (α β : M → k)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    mulInsertThree (pull k σ).toLinearMap α LinearMap.id β (pull k σ).toLinearMap x = 1 ↔
    ∀ g, evalThree k (σ g) g (σ g) x * α g * β g = 1 := by
  rw [id_eq_pull, funext_iff]
  refine forall_congr' fun g => ?_
  rw [mulInsertThree_pull_apply]
  rfl

end Antipode

section Twist

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

/-- Conjugation by an invertible two-fold tensor does nothing, the function algebra being
commutative. -/
theorem units_inv_mul_mul (J : ((M → k) ⊗[k] (M → k))ˣ) (x : (M → k) ⊗[k] (M → k)) :
    J⁻¹.val * x * J.val = x := by
  refine ext_evalTwo fun a b => ?_
  have h : evalTwo k a b J⁻¹.val * evalTwo k a b J.val = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, map_mul, mul_right_comm, h, one_mul]

omit [Fintype M] [DecidableEq M] in
/-- A two-fold tensor has first leg normalised at `e` exactly when its values at `(e, a)`
are `1`. -/
theorem lid_map_counit_eq_one_iff (e : M) (x : (M → k) ⊗[k] (M → k)) :
    Algebra.TensorProduct.lid k (M → k)
      (Algebra.TensorProduct.map (counit k e) (AlgHom.id k (M → k)) x) = 1 ↔
    ∀ a, evalTwo k e a x = 1 := by
  rw [funext_iff]
  refine forall_congr' fun a => ?_
  rw [lid_map_counit_apply]
  rfl

omit [Fintype M] [DecidableEq M] in
/-- A two-fold tensor has second leg normalised at `e` exactly when its values at `(a, e)`
are `1`. -/
theorem rid_map_counit_eq_one_iff (e : M) (x : (M → k) ⊗[k] (M → k)) :
    Algebra.TensorProduct.rid k k (M → k)
      (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (counit k e) x) = 1 ↔
    ∀ a, evalTwo k a e x = 1 := by
  rw [funext_iff]
  refine forall_congr' fun a => ?_
  rw [rid_map_counit_apply]
  rfl

/-- The twisted associator of the function algebra: twisting `unitThree ω` by `unitTwo j`
multiplies `ω` by the inverse coboundary of `j`. -/
theorem twist_unitThree (m : M → M → M) (ω : M → M → M → kˣ) (j : M → M → kˣ) :
    (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
        (AlgHom.id k (M → k))).toMonoidHom (unitTwo j))⁻¹ *
      (Units.map (comulLast (M → k) (comul k m)).toMonoidHom (unitTwo j))⁻¹ * unitThree ω *
      Units.map (Algebra.TensorProduct.map (comul k m)
        (AlgHom.id k (M → k))).toMonoidHom (unitTwo j) *
      Units.map (Algebra.TensorProduct.includeLeft :
        (M → k) ⊗[k] (M → k) →ₐ[k] ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)).toMonoidHom
        (unitTwo j) =
    unitThree fun a b c => (j b c)⁻¹ * (j a (m b c))⁻¹ * ω a b c * j (m a b) c * j a b := by
  refine Units.ext (ext_evalThree fun a b c => ?_)
  rw [← map_inv, ← map_inv]
  simp

end Twist

section Cocycle

/-- The identity behind `cocycle_twist`, in an additive commutative group. -/
theorem cocycle_twist_aux {A : Type w} [AddCommGroup A] (w₁ w₂ w₃ w₄ w₅ p q r s t x y z u v : A)
    (h : w₁ + w₂ = w₃ + w₄ + w₅) :
    (-p + -q + w₁ + r + s) + (-t + -r + w₂ + x + y) =
      (-t + -p + w₃ + z + u) + (-z + -q + w₄ + x + v) + (-u + -v + w₅ + y + s) := by
  have h' : w₁ = w₃ + w₄ + w₅ - w₂ := by
    rw [← h]
    abel
  subst h'
  abel

variable {k : Type u} [CommRing k] {M : Type v} [Monoid M]

/-- Multiplying a 3-cocycle `ω` on a monoid, with values in the units of `k`, by the inverse
coboundary of a 2-cochain `j` gives a 3-cocycle. -/
theorem cocycle_twist {ω ω' : M → M → M → kˣ} {j : M → M → kˣ}
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (h : ∀ a b c, ω' a b c = (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b)
    (a b c d : M) :
    ω' a b (c * d) * ω' (a * b) c d = ω' b c d * ω' a (b * c) d * ω' a b c := by
  have h' := hω a b c d
  simp only [h, mul_assoc a b c, mul_assoc b c d]
  exact cocycle_twist_aux (A := Additive kˣ) (ω a b (c * d)) (ω (a * b) c d) (ω b c d)
    (ω a (b * c) d) (ω a b c) (j b (c * d)) (j a (b * (c * d))) (j (a * b) (c * d)) (j a b)
    (j c d) (j (a * (b * c)) d) (j (a * b) c) (j (b * c) d) (j b c) (j a (b * c)) h'

/-- If the cocycle `ω` and the cochain `j` are normalised, so is the twisted cocycle. -/
theorem normalised_twist {ω ω' : M → M → M → kˣ} {j : M → M → kˣ} (hn : ∀ a c, ω a 1 c = 1)
    (hj₁ : ∀ a, j 1 a = 1) (hj₂ : ∀ a, j a 1 = 1)
    (h : ∀ a b c, ω' a b c = (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b)
    (a c : M) : ω' a 1 c = 1 := by
  simp [h, hn, hj₁, hj₂]

end Cocycle

section Examples

variable (k : Type u) [CommRing k]

/-- The 3-cochain on the group `ℤˣ` of order two with value `-1` at `(-1, -1, -1)` and `1`
elsewhere. -/
def signCocycle (a b c : ℤˣ) : kˣ :=
  if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1

variable {k}

/-- `signCocycle` is a 3-cocycle. -/
theorem signCocycle_cocycle (a b c d : ℤˣ) :
    signCocycle k a b (c * d) * signCocycle k (a * b) c d =
      signCocycle k b c d * signCocycle k a (b * c) d * signCocycle k a b c := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;>
    simp [signCocycle]

/-- `signCocycle` is normalised. -/
theorem signCocycle_normalised (a c : ℤˣ) : signCocycle k a 1 c = 1 := by
  simp [signCocycle]

/-- The 2-cochain on the cyclic group of order three, written multiplicatively, with value
`t` at the pair (generator, its square) and `1` elsewhere. -/
def cochainThree (t : kˣ) (a b : Multiplicative (ZMod 3)) : kˣ :=
  if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 2 then t else 1

/-- `cochainThree t` is normalised in the first argument. -/
theorem cochainThree_one_left (t : kˣ) (a : Multiplicative (ZMod 3)) :
    cochainThree t 1 a = 1 := by
  have h : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  simp [cochainThree, h]

/-- `cochainThree t` is normalised in the second argument. -/
theorem cochainThree_one_right (t : kˣ) (a : Multiplicative (ZMod 3)) :
    cochainThree t a 1 = 1 := by
  have h : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
  simp [cochainThree, h]

end Examples

end FunAlg

end Hopf
