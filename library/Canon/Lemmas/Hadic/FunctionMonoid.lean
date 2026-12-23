/-
The algebra of functions on a finite monoid, as a bialgebra.
-/
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The bialgebra of functions on a finite monoid

For a commutative ring `R` and a finite monoid `G`, the algebra `G → R` of functions on `G`,
with pointwise operations, is a bialgebra: the tensor square of `G → R` is the algebra of
functions on `G × G`, the coproduct of `f` is the function `(x, y) ↦ f (x y)`, that is
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`, and the counit is the value at the unit of `G`.  It is
commutative, and cocommutative only when `G` is commutative.

* `Hadic.FunctionMonoid.comul R G`: the coproduct.
* `Hadic.FunctionMonoid.repr_comul`: its coordinates in the basis of the `δ_x ⊗ δ_y`.
* `Hadic.FunctionMonoid.comul_apply`: the formula `Δ f = ∑ f (x y) δ_x ⊗ δ_y`.
* `Hadic.FunctionMonoid.bialgebra R G`: the bialgebra.
-/

open scoped TensorProduct

namespace Hadic.FunctionMonoid

variable (R : Type*) [CommRing R] (G : Type*) [Monoid G] [Fintype G] [DecidableEq G]

/-- The coproduct of the algebra of functions on a finite monoid `G`:
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the function `(x, y) ↦ f (x y)` on `G × G`. -/
noncomputable def comul : (G → R) →ₐ[R] (G → R) ⊗[R] (G → R) :=
  (Algebra.TensorProduct.piScalarRight R R (G → R) G).symm.toAlgHom.comp
    (AlgHom.pi fun y => AlgHom.pi fun x => Pi.evalAlgHom R (fun _ : G => R) (x * y))

variable {R G}

omit [Monoid G] [DecidableEq G] in
/-- The coordinates of a tensor of two functions in the basis of the tensors `δ_x ⊗ δ_y`. -/
theorem repr_tmul (a b : G → R) (x y : G) :
    ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr (a ⊗ₜ[R] b) (x, y) =
      a x * b y := by
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_repr,
    smul_eq_mul, mul_comm]

omit [Monoid G] in
/-- The coordinates of an element of the tensor square of the functions are its values under
the identification with the functions of two variables. -/
theorem repr_eq (t : (G → R) ⊗[R] (G → R)) (x y : G) :
    ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr t (x, y) =
      Algebra.TensorProduct.piScalarRight R R (G → R) G t y x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [repr_tmul, Algebra.TensorProduct.piScalarRight_tmul_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  | add s t hs ht => simp [hs, ht]

/-- The coordinates of the coproduct of a function `f`: the values `f (x y)`. -/
theorem repr_comul (f : G → R) (x y : G) :
    ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr (comul R G f) (x, y) =
      f (x * y) := by
  rw [repr_eq, comul, AlgHom.comp_apply]
  change Algebra.TensorProduct.piScalarRight R R (G → R) G
    ((Algebra.TensorProduct.piScalarRight R R (G → R) G).symm _) y x = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

omit [Monoid G] [DecidableEq G] in
/-- The value of an element of the tensor square of the functions at a pair `(x, y)`, the
image under the algebra map `a ⊗ b ↦ a x * b y`, is its coordinate on `δ_x ⊗ δ_y`. -/
theorem lift_eval_eq_repr (t : (G → R) ⊗[R] (G → R)) (x y : G) :
    Algebra.TensorProduct.lift (Pi.evalAlgHom R (fun _ : G => R) x)
        (Pi.evalAlgHom R (fun _ : G => R) y) (fun _ _ => Commute.all _ _) t =
      ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr t (x, y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul, repr_tmul]
    rfl
  | add s t hs ht => simp [hs, ht]

/-- The value of the coproduct of a function `f` at a pair `(x, y)` is `f (x y)`. -/
theorem lift_eval_comul (f : G → R) (x y : G) :
    Algebra.TensorProduct.lift (Pi.evalAlgHom R (fun _ : G => R) x)
        (Pi.evalAlgHom R (fun _ : G => R) y) (fun _ _ => Commute.all _ _) (comul R G f) =
      f (x * y) :=
  (lift_eval_eq_repr _ x y).trans (repr_comul f x y)

omit [Monoid G] [DecidableEq G] in
/-- The coordinates of a tensor of three functions, the first two given as an element of the
tensor square. -/
theorem repr_assoc_tmul (s : (G → R) ⊗[R] (G → R)) (b : G → R) (x y z : G) :
    ((Pi.basisFun R G).tensorProduct
        ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G))).repr
      (Algebra.TensorProduct.assoc R R R (G → R) (G → R) (G → R) (s ⊗ₜ[R] b)) (x, (y, z)) =
      ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr s (x, y) * b z := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a' b' =>
    rw [Algebra.TensorProduct.assoc_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_tmul, repr_tmul, Pi.basisFun_repr, smul_eq_mul]
    ring
  | add s t hs ht => simp [TensorProduct.add_tmul, hs, ht, add_mul]

omit [Monoid G] [DecidableEq G] in
/-- The coordinates of a tensor of three functions, the last two given as an element of the
tensor square. -/
theorem repr_tmul_left (a : G → R) (s : (G → R) ⊗[R] (G → R)) (x y z : G) :
    ((Pi.basisFun R G).tensorProduct
        ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G))).repr (a ⊗ₜ[R] s) (x, (y, z)) =
      a x * ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr s (y, z) := by
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, smul_eq_mul, mul_comm]

/-- The coproduct of the functions on a finite monoid is coassociative. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc R R R (G → R) (G → R) (G → R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comul R G) (AlgHom.id R (G → R))).comp (comul R G)) =
      (Algebra.TensorProduct.map (AlgHom.id R (G → R)) (comul R G)).comp (comul R G) := by
  refine AlgHom.ext fun f => Module.Basis.ext_elem ((Pi.basisFun R G).tensorProduct
    ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G))) fun ⟨x, y, z⟩ => ?_
  have hL : ∀ t : (G → R) ⊗[R] (G → R),
      ((Pi.basisFun R G).tensorProduct
          ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G))).repr
        (Algebra.TensorProduct.assoc R R R (G → R) (G → R) (G → R)
          (Algebra.TensorProduct.map (comul R G) (AlgHom.id R (G → R)) t)) (x, (y, z)) =
      ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr t (x * y, z) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, repr_assoc_tmul, repr_comul, repr_tmul]
      rfl
    | add s t hs ht => simp [hs, ht]
  have hR : ∀ t : (G → R) ⊗[R] (G → R),
      ((Pi.basisFun R G).tensorProduct
          ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G))).repr
        (Algebra.TensorProduct.map (AlgHom.id R (G → R)) (comul R G) t) (x, (y, z)) =
      ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr t (x, y * z) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, repr_tmul_left, repr_comul, repr_tmul]
      rfl
    | add s t hs ht => simp [hs, ht]
  exact (hL _).trans (((repr_comul f (x * y) z).trans (congrArg f (mul_assoc x y z))).trans
    ((hR _).trans (repr_comul f x (y * z))).symm)

/-- The value at the unit is a left counit of the coproduct of the functions. -/
theorem comul_counit_left :
    (Algebra.TensorProduct.map (Pi.evalAlgHom R (fun _ : G => R) 1)
        (AlgHom.id R (G → R))).comp (comul R G) =
      (Algebra.TensorProduct.lid R (G → R)).symm := by
  refine AlgHom.ext fun f => (Algebra.TensorProduct.lid R (G → R)).injective ?_
  have hL : ∀ (t : (G → R) ⊗[R] (G → R)) (y : G),
      Algebra.TensorProduct.lid R (G → R)
        (Algebra.TensorProduct.map (Pi.evalAlgHom R (fun _ : G => R) 1)
          (AlgHom.id R (G → R)) t) y =
      ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr t (1, y) := by
    intro t y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, repr_tmul]
      rfl
    | add s t hs ht => simp [hs, ht]
  exact (funext fun y => (hL _ y).trans
    ((repr_comul f 1 y).trans (congrArg f (one_mul y)))).trans
    ((Algebra.TensorProduct.lid R (G → R)).apply_symm_apply f).symm

/-- The value at the unit is a right counit of the coproduct of the functions. -/
theorem comul_counit_right :
    (Algebra.TensorProduct.map (AlgHom.id R (G → R))
        (Pi.evalAlgHom R (fun _ : G => R) 1)).comp (comul R G) =
      (Algebra.TensorProduct.rid R R (G → R)).symm := by
  refine AlgHom.ext fun f => (Algebra.TensorProduct.rid R R (G → R)).injective ?_
  have hL : ∀ (t : (G → R) ⊗[R] (G → R)) (x : G),
      Algebra.TensorProduct.rid R R (G → R)
        (Algebra.TensorProduct.map (AlgHom.id R (G → R))
          (Pi.evalAlgHom R (fun _ : G => R) 1) t) x =
      ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).repr t (x, 1) := by
    intro t x
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul, repr_tmul,
        Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    | add s t hs ht => simp [hs, ht]
  exact (funext fun x => (hL _ x).trans
    ((repr_comul f x 1).trans (congrArg f (mul_one x)))).trans
    ((Algebra.TensorProduct.rid R R (G → R)).apply_symm_apply f).symm

variable (R G)

/-- The coproduct of a function `f` in the basis of the tensors `δ_x ⊗ δ_y`:
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`. -/
theorem comul_apply (f : G → R) :
    comul R G f =
      ∑ x : G, ∑ y : G,
        f (x * y) • ((Pi.single x 1 : G → R) ⊗ₜ[R] (Pi.single y 1 : G → R)) := by
  rw [← ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).sum_repr (comul R G f),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [repr_comul, Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]

/-- The algebra of functions on a finite monoid is a bialgebra, with the coproduct
`Δ f = ∑ f (x y) δ_x ⊗ δ_y` and the value at the unit as counit. -/
@[instance_reducible]
noncomputable def bialgebra : Bialgebra R (G → R) :=
  Bialgebra.ofAlgHom (comul R G) (Pi.evalAlgHom R (fun _ : G => R) 1) comul_coassoc
    comul_counit_left comul_counit_right

end Hadic.FunctionMonoid
