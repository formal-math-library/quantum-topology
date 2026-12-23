import Canon.Lemmas.Lie.TensorPower
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic.NoncommRing

/-!
# The antipode of `U(g)`

For a Lie algebra `g`, the enveloping algebra `U(g)` is a Hopf algebra: its antipode `S` is
the anti-automorphism with `S x = -x` for `x` in `g`.  This file defines it, together with the
contractions `a ⊗ b ↦ a * S b` and `a ⊗ b ↦ S a * b` of the tensor square and
`a ⊗ b ⊗ c ↦ a * S b * c` of the tensor cube, and proves the antipode axioms in the form in
which they are used for twisted coproducts.

## Main definitions

* `UniversalEnvelopingAlgebra.antipodeMap`: the antipode of `U(g)`.
* `UniversalEnvelopingAlgebra.mulAntipodeRight`: the linear map `a ⊗ b ↦ a * S b`.
* `UniversalEnvelopingAlgebra.mulAntipodeLeft`: the linear map `a ⊗ b ↦ S a * b`.
* `UniversalEnvelopingAlgebra.mulAntipodeMid`: the linear map `a ⊗ b ⊗ c ↦ a * S b * c`.
* `UniversalEnvelopingAlgebra.counitLeft`, `UniversalEnvelopingAlgebra.counitRight`: the
  homomorphisms `a ⊗ b ↦ ε(a) b` and `a ⊗ b ↦ ε(b) a`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-! ### The antipode -/

/-- The Lie algebra homomorphism `x ↦ -x` from `g` to the opposite of its enveloping algebra. -/
noncomputable def antipodeLieHomB : g →ₗ⁅k⁆ (UniversalEnvelopingAlgebra k g)ᵐᵒᵖ where
  toFun x := MulOpposite.op (-(ι k x))
  map_add' x y := by rw [map_add, neg_add, MulOpposite.op_add]
  map_smul' c x := by rw [map_smul, ← smul_neg, MulOpposite.op_smul, RingHom.id_apply]
  map_lie' := fun {x y} => by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub]
    congr 1
    noncomm_ring

/-- The antipode of `U(g)`, as a homomorphism of algebras to the opposite algebra. -/
noncomputable def antipodeOp :
    UniversalEnvelopingAlgebra k g →ₐ[k] (UniversalEnvelopingAlgebra k g)ᵐᵒᵖ :=
  lift k (antipodeLieHomB k g)

/-- The antipode `S` of `U(g)`: the linear map with `S 1 = 1`, `S (a * b) = S b * S a` and
`S x = -x` for `x` in `g`. -/
noncomputable def antipodeMap :
    UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipodeOp k g).toLinearMap

theorem antipode_apply (a : UniversalEnvelopingAlgebra k g) :
    antipodeMap k g a = MulOpposite.unop (antipodeOp k g a) := rfl

@[simp]
theorem antipode_ιB (x : g) : antipodeMap k g (ι k x) = -ι k x := by
  rw [antipode_apply, antipodeOp, lift_ι_apply]
  rfl

@[simp]
theorem antipode_one : antipodeMap k g 1 = 1 := by
  rw [antipode_apply, map_one, MulOpposite.unop_one]

theorem antipode_mul (a b : UniversalEnvelopingAlgebra k g) :
    antipodeMap k g (a * b) = antipodeMap k g b * antipodeMap k g a := by
  rw [antipode_apply, map_mul, MulOpposite.unop_mul]
  rfl

@[simp]
theorem antipode_algebraMap (c : k) :
    antipodeMap k g (algebraMap k _ c) = algebraMap k _ c := by
  rw [antipode_apply, AlgHom.commutes]
  rfl

variable {k g} in
/-- Induction on the universal enveloping algebra: a property that holds for the scalars and
for the elements of `g`, and is preserved by products and sums, holds for every element. -/
theorem induction_on {P : UniversalEnvelopingAlgebra k g → Prop}
    (a : UniversalEnvelopingAlgebra k g) (algebraMap : ∀ c : k, P (algebraMap k _ c))
    (ι : ∀ x : g, P (ι k x)) (mul : ∀ a b, P a → P b → P (a * b))
    (add : ∀ a b, P a → P b → P (a + b)) : P a :=
  algHom_mem_of_forall_ι (AlgHom.id k (UniversalEnvelopingAlgebra k g))
    { carrier := {a | P a}
      mul_mem' := fun {a b} ha hb => mul a b ha hb
      add_mem' := fun {a b} ha hb => add a b ha hb
      algebraMap_mem' := algebraMap } ι a

@[simp]
theorem counit_apply_ι (x : g) : counit k g (ι k x) = 0 := by
  rw [counit, lift_ι_apply]
  rfl

/-- The coproduct of an element of `g` is `x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_apply_ι (x : g) : comul k g (ι k x) = legι k g 2 0 x + legι k g 2 1 x := by
  rw [comul, lift_ι_apply, legSum_apply, Fin.sum_univ_two]

/-! ### Contractions of the tensor square -/

/-- The contraction `a ⊗ b ↦ a * S b` of the tensor square of `U(g)`. -/
noncomputable def mulAntipodeRight :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k 2 (UniversalEnvelopingAlgebra k g)).compLinearMap
      ![LinearMap.id, antipodeMap k g])

@[simp]
theorem mulAntipodeRight_tprod (t : Fin 2 → UniversalEnvelopingAlgebra k g) :
    mulAntipodeRight k g (PiTensorProduct.tprod k t) = t 0 * antipodeMap k g (t 1) := by
  simp [mulAntipodeRight, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

@[simp]
theorem mulAntipodeRight_one : mulAntipodeRight k g 1 = 1 := by
  rw [PiTensorProduct.one_def, mulAntipodeRight_tprod, Pi.one_apply, Pi.one_apply, antipode_one,
    mul_one]

/-- The contraction `a ⊗ b ↦ S a * b` of the tensor square of `U(g)`. -/
noncomputable def mulAntipodeLeft :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k 2 (UniversalEnvelopingAlgebra k g)).compLinearMap
      ![antipodeMap k g, LinearMap.id])

@[simp]
theorem mulAntipodeLeft_tprod (t : Fin 2 → UniversalEnvelopingAlgebra k g) :
    mulAntipodeLeft k g (PiTensorProduct.tprod k t) = antipodeMap k g (t 0) * t 1 := by
  simp [mulAntipodeLeft, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

@[simp]
theorem mulAntipodeLeft_one : mulAntipodeLeft k g 1 = 1 := by
  rw [PiTensorProduct.one_def, mulAntipodeLeft_tprod, Pi.one_apply, Pi.one_apply, antipode_one,
    mul_one]

/-- The contraction `a ⊗ b ⊗ c ↦ a * S b * c` of the tensor cube of `U(g)`. -/
noncomputable def mulAntipodeMid :
    (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k 3 (UniversalEnvelopingAlgebra k g)).compLinearMap
      ![LinearMap.id, antipodeMap k g, LinearMap.id])

@[simp]
theorem mulAntipodeMid_tprod (t : Fin 3 → UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g (PiTensorProduct.tprod k t) = t 0 * antipodeMap k g (t 1) * t 2 := by
  simp [mulAntipodeMid, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, mul_assoc]

/-- `∑ (a c) S(d) = a (∑ c S(d))`. -/
theorem mulAntipodeRight_single_zero_mul (a : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeRight k g
        (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a * T) =
      a * mulAntipodeRight k g T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, mul_smul_comm, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulAntipodeRight_tprod, mulAntipodeRight_tprod, mul_smul_comm]
    simp [mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- `∑ c S(b d) = (∑ c S(d)) S(b)`. -/
theorem mulAntipodeRight_single_one_mul (b : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeRight k g
        (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 b * T) =
      mulAntipodeRight k g T * antipodeMap k g b := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, mul_smul_comm, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulAntipodeRight_tprod, mulAntipodeRight_tprod, smul_mul_assoc]
    simp [mul_assoc, antipode_mul]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, add_mul]

/-- The antipode axiom `∑ c x₁ S(d x₂) = ε(x) ∑ c S(d)`. -/
theorem mulAntipodeRight_mul_comul (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (x : UniversalEnvelopingAlgebra k g) :
    mulAntipodeRight k g (T * comul k g x) = counit k g x • mulAntipodeRight k g T := by
  induction x using induction_on generalizing T with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
    rfl
  | ι x =>
    rw [comul_apply_ι, counit_apply_ι, zero_smul]
    have hS := antipode_ιB k g x
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      rw [legι_apply, legι_apply, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.singleAlgHom_apply, smul_mul_assoc, mul_add,
        PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, map_smul, map_add,
        mulAntipodeRight_tprod, mulAntipodeRight_tprod]
      generalize ι k x = y at hS
      simp [mul_assoc, antipode_mul, hS]
    | add y z hy hz => rw [add_mul, map_add, hy, hz, add_zero]
  | mul a b ha hb =>
    rw [map_mul (comul k g), ← mul_assoc, hb, ha, map_mul, mul_smul, smul_comm]
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add, add_smul]

/-- `∑ S(c a) d = S(a) (∑ S(c) d)`. -/
theorem mulAntipodeLeft_mul_single_zero (a : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeLeft k g
        (T * PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a) =
      antipodeMap k g a * mulAntipodeLeft k g T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, smul_mul_assoc, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulAntipodeLeft_tprod, mulAntipodeLeft_tprod, mul_smul_comm]
    simp [mul_assoc, antipode_mul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, mul_add]

/-- `∑ S(c) (d b) = (∑ S(c) d) b`. -/
theorem mulAntipodeLeft_mul_single_one (b : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeLeft k g
        (T * PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 b) =
      mulAntipodeLeft k g T * b := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, smul_mul_assoc, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulAntipodeLeft_tprod, mulAntipodeLeft_tprod, smul_mul_assoc]
    simp [mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- The antipode axiom `∑ S(x₁ c) x₂ d = ε(x) ∑ S(c) d`. -/
theorem mulAntipodeLeft_comul_mul (x : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeLeft k g (comul k g x * T) = counit k g x • mulAntipodeLeft k g T := by
  induction x using induction_on generalizing T with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul]
    rfl
  | ι x =>
    rw [comul_apply_ι, counit_apply_ι, zero_smul]
    have hS := antipode_ιB k g x
    induction T using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      rw [legι_apply, legι_apply, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.singleAlgHom_apply, mul_smul_comm, add_mul,
        PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, map_smul, map_add,
        mulAntipodeLeft_tprod, mulAntipodeLeft_tprod]
      generalize ι k x = y at hS
      simp [mul_assoc, antipode_mul, hS]
    | add y z hy hz => rw [mul_add, map_add, hy, hz, add_zero]
  | mul a b ha hb =>
    rw [map_mul (comul k g), mul_assoc, ha, hb, map_mul, mul_smul]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, map_add, add_smul]

/-! ### The counit in one factor of the tensor square -/

/-- The identification of the first tensor power of `U(g)` with `U(g)`. -/
noncomputable def tensorOneHom :
    (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g) →ₐ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute (ι := Fin 1) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun _ => AlgHom.id k (UniversalEnvelopingAlgebra k g))
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

theorem tensorOneHom_legι (x : g) : tensorOneHom k g (legι k g 1 0 x) = ι k x :=
  PiTensorProduct.liftCommute_single (ι := Fin 1)
    (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun _ => AlgHom.id k (UniversalEnvelopingAlgebra k g)) _ 0 (ι k x)

/-- The homomorphism `a ⊗ b ↦ ε(a) b` from the tensor square of `U(g)` to `U(g)`: the counit
in the first factor. -/
noncomputable def counitLeft :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k] UniversalEnvelopingAlgebra k g :=
  (tensorOneHom k g).comp (counitAt k g 0)

/-- The homomorphism `a ⊗ b ↦ ε(b) a` from the tensor square of `U(g)` to `U(g)`: the counit
in the second factor. -/
noncomputable def counitRight :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k] UniversalEnvelopingAlgebra k g :=
  (tensorOneHom k g).comp (counitAt k g 1)

theorem counitLeft_legι_zero (x : g) : counitLeft k g (legι k g 2 0 x) = 0 := by
  rw [counitLeft, AlgHom.comp_apply, counitAt_zero_legι_zero, map_zero]

theorem counitLeft_legι_one (x : g) : counitLeft k g (legι k g 2 1 x) = ι k x := by
  have h : (Finset.univ.filter fun i : Fin 1 => some ((0 : Fin 2).succAbove i) = some 1) =
      {0} := by decide
  rw [counitLeft, AlgHom.comp_apply, counitAt, tensorPowerMap_apply_legι, h,
    Finset.sum_singleton, tensorOneHom_legι]

theorem counitRight_legι_zero (x : g) : counitRight k g (legι k g 2 0 x) = ι k x := by
  have h : (Finset.univ.filter fun i : Fin 1 => some ((1 : Fin 2).succAbove i) = some 0) =
      {0} := by decide
  rw [counitRight, AlgHom.comp_apply, counitAt, tensorPowerMap_apply_legι, h,
    Finset.sum_singleton, tensorOneHom_legι]

theorem counitRight_legι_one (x : g) : counitRight k g (legι k g 2 1 x) = 0 := by
  have h : (Finset.univ.filter fun i : Fin 1 => some ((1 : Fin 2).succAbove i) = some 1) =
      ∅ := by decide
  rw [counitRight, AlgHom.comp_apply, counitAt, tensorPowerMap_apply_legι, h,
    Finset.sum_empty, map_zero]

/-! ### The contraction of the tensor cube -/

/-- `∑ a x S(b) c + a S(b x) c = 0` for `x` in `g`. -/
theorem mulAntipodeMid_mul_legι_zero_add_legι_one
    (T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) (x : g) :
    mulAntipodeMid k g (T * (legι k g 3 0 x + legι k g 3 1 x)) = 0 := by
  have hS := antipode_ιB k g x
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [legι_apply, legι_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, smul_mul_assoc, mul_add,
      PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, map_smul, map_add,
      mulAntipodeMid_tprod, mulAntipodeMid_tprod]
    generalize ι k x = y at hS
    simp [mul_assoc, antipode_mul, hS]
  | add y z hy hz => rw [add_mul, map_add, hy, hz, add_zero]

/-- `∑ a S(x b) c + a S(b) x c = 0` for `x` in `g`. -/
theorem mulAntipodeMid_legι_one_add_legι_two_mul
    (x : g) (T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g ((legι k g 3 1 x + legι k g 3 2 x) * T) = 0 := by
  have hS := antipode_ιB k g x
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [legι_apply, legι_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, mul_smul_comm, add_mul,
      PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, map_smul, map_add,
      mulAntipodeMid_tprod, mulAntipodeMid_tprod]
    generalize ι k x = y at hS
    simp [mul_assoc, antipode_mul, hS]
  | add y z hy hz => rw [mul_add, map_add, hy, hz, add_zero]

/-- `∑ a S(b) (c d) = (∑ a S(b) c) d`. -/
theorem mulAntipodeMid_mul_single_two (T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    (d : UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g
        (T * PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2 d) =
      mulAntipodeMid k g T * d := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, smul_mul_assoc, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulAntipodeMid_tprod, mulAntipodeMid_tprod, smul_mul_assoc]
    simp [mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- `∑ (d a) S(b) c = d (∑ a S(b) c)`. -/
theorem mulAntipodeMid_single_zero_mul (d : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g
        (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0 d * T) =
      d * mulAntipodeMid k g T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, mul_smul_comm, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulAntipodeMid_tprod, mulAntipodeMid_tprod, mul_smul_comm]
    simp [mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- The contraction `a ⊗ b ⊗ c ↦ a S(b) c` absorbs a coproduct in the first two factors:
`ν (T * (Δ ⊗ id)(G)) = ν(T) * (ε ⊗ id)(G)`. -/
theorem mulAntipodeMid_mul_comulAt_zero (T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    (G : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g (T * comulAt k g 0 G) = mulAntipodeMid k g T * counitLeft k g G := by
  have key := tensorPower_algHom_mem
    (AlgHom.id k (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    { carrier := {G | ∀ T, mulAntipodeMid k g (T * comulAt k g 0 G) =
        mulAntipodeMid k g T * counitLeft k g G}
      mul_mem' := fun {G G'} hG hG' T => by
        rw [map_mul (comulAt k g 0), ← mul_assoc, hG', hG, map_mul, mul_assoc]
      add_mem' := fun {G G'} hG hG' T => by
        rw [map_add (comulAt k g 0), mul_add, map_add, hG, hG', map_add, mul_add]
      algebraMap_mem' := fun c T => by
        rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
          ← Algebra.commutes, ← Algebra.smul_def] }
    (fun i x T => by
      fin_cases i
      · change mulAntipodeMid k g (T * comulAt k g 0 (legι k g 2 0 x)) =
          mulAntipodeMid k g T * counitLeft k g (legι k g 2 0 x)
        rw [comulAt_zero_legι_zero, counitLeft_legι_zero, mul_zero,
          mulAntipodeMid_mul_legι_zero_add_legι_one]
      · change mulAntipodeMid k g (T * comulAt k g 0 (legι k g 2 1 x)) =
          mulAntipodeMid k g T * counitLeft k g (legι k g 2 1 x)
        rw [comulAt_zero_legι_one, counitLeft_legι_one, legι_apply,
          mulAntipodeMid_mul_single_two]) G
  exact key T

/-- The contraction `a ⊗ b ⊗ c ↦ a S(b) c` absorbs a coproduct in the last two factors:
`ν ((id ⊗ Δ)(G) * T) = (id ⊗ ε)(G) * ν(T)`. -/
theorem mulAntipodeMid_comulAt_one_mul (G : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g (comulAt k g 1 G * T) = counitRight k g G * mulAntipodeMid k g T := by
  have key := tensorPower_algHom_mem
    (AlgHom.id k (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    { carrier := {G | ∀ T, mulAntipodeMid k g (comulAt k g 1 G * T) =
        counitRight k g G * mulAntipodeMid k g T}
      mul_mem' := fun {G G'} hG hG' T => by
        rw [map_mul (comulAt k g 1), mul_assoc, hG, hG', map_mul, mul_assoc]
      add_mem' := fun {G G'} hG hG' T => by
        rw [map_add (comulAt k g 1), add_mul, map_add, hG, hG', map_add, add_mul]
      algebraMap_mem' := fun c T => by
        rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul,
          ← Algebra.smul_def] }
    (fun i x T => by
      fin_cases i
      · change mulAntipodeMid k g (comulAt k g 1 (legι k g 2 0 x) * T) =
          counitRight k g (legι k g 2 0 x) * mulAntipodeMid k g T
        rw [comulAt_one_legι_zero, counitRight_legι_zero, legι_apply,
          mulAntipodeMid_single_zero_mul]
      · change mulAntipodeMid k g (comulAt k g 1 (legι k g 2 1 x) * T) =
          counitRight k g (legι k g 2 1 x) * mulAntipodeMid k g T
        rw [comulAt_one_legι_one, counitRight_legι_one, zero_mul,
          mulAntipodeMid_legι_one_add_legι_two_mul]) G
  exact key T

/-- A pure tensor of the tensor square is the product of its two factors, each placed in its
slot. -/
theorem tprod_eq_single_mul_single (t : Fin 2 → UniversalEnvelopingAlgebra k g) :
    PiTensorProduct.tprod k t =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (t 0) *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (t 1) := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The contraction of `f₂₃ * F₁₂`: `∑ F¹ S(f¹ F²) f² = (∑ F¹ S(F²)) (∑ S(f¹) f²)`. -/
theorem mulAntipodeMid_legs_mul_legs (f F : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulAntipodeMid k g (legs k g (Fin.succEmb 2) f * legs k g Fin.castSuccEmb F) =
      mulAntipodeRight k g F * mulAntipodeLeft k g f := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    induction F using PiTensorProduct.induction_on with
    | smul_tprod r' v =>
      have h : mulAntipodeMid k g (legs k g (Fin.succEmb 2) (PiTensorProduct.tprod k u) *
            legs k g Fin.castSuccEmb (PiTensorProduct.tprod k v)) =
          mulAntipodeRight k g (PiTensorProduct.tprod k v) *
            mulAntipodeLeft k g (PiTensorProduct.tprod k u) := by
        rw [tprod_eq_single_mul_single k g u, tprod_eq_single_mul_single k g v,
          map_mul (legs k g (Fin.succEmb 2)), map_mul (legs k g Fin.castSuccEmb),
          legs_singleAlgHom, legs_singleAlgHom, legs_singleAlgHom, legs_singleAlgHom]
        simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
          mulAntipodeRight_tprod, mulAntipodeLeft_tprod]
        simp [mul_assoc, antipode_mul]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, h]
      rw [smul_comm]
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, map_add, add_mul]
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, mul_add]

/-- The contraction `a ⊗ b ⊗ c ↦ a S(b) c` of an invariant of the tensor cube is central. -/
theorem commute_mulAntipodeMid_of_mem_invariants
    {T : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g} (hT : T ∈ invariants k g 3)
    (a : UniversalEnvelopingAlgebra k g) : Commute (mulAntipodeMid k g T) a := by
  induction a using induction_on with
  | algebraMap c => exact Algebra.commute_algebraMap_right c _
  | ι x =>
    have h2 : diag k g 2 x = legι k g 2 0 x + legι k g 2 1 x := by
      rw [diag, legSum_apply, Fin.sum_univ_two]
    have h3 : diag k g 3 x = legι k g 3 0 x + legι k g 3 1 x + legι k g 3 2 x := by
      rw [diag, legSum_apply, Fin.sum_univ_three]
    have hc0 : comulAt k g 0 (diag k g 2 x) = diag k g 3 x := by
      rw [h2, h3, map_add, comulAt_zero_legι_zero, comulAt_zero_legι_one]
    have hc1 : comulAt k g 1 (diag k g 2 x) = diag k g 3 x := by
      rw [h2, h3, map_add, comulAt_one_legι_zero, comulAt_one_legι_one, add_assoc]
    have hl : counitLeft k g (diag k g 2 x) = ι k x := by
      rw [h2, map_add, counitLeft_legι_zero, counitLeft_legι_one, zero_add]
    have hr : counitRight k g (diag k g 2 x) = ι k x := by
      rw [h2, map_add, counitRight_legι_zero, counitRight_legι_one, add_zero]
    have hcomm : diag k g 3 x * T = T * diag k g 3 x :=
      (Subalgebra.mem_centralizer_iff k).mp hT _ ⟨x, rfl⟩
    have e1 := mulAntipodeMid_mul_comulAt_zero k g T (diag k g 2 x)
    have e2 := mulAntipodeMid_comulAt_one_mul k g (diag k g 2 x) T
    rw [hc0, hl] at e1
    rw [hc1, hr] at e2
    exact e1.symm.trans ((congrArg (mulAntipodeMid k g) hcomm.symm).trans e2)
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

end UniversalEnvelopingAlgebra
