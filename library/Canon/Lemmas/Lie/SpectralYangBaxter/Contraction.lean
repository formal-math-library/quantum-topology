/-
The classical Yang–Baxter equation read on endomorphisms.
-/
import Canon.Lie.LegPair
import Canon.Lemmas.Lie.LegPair
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The classical Yang–Baxter equation read on endomorphisms

Contracting the second leg of a tensor with the Killing form `κ` turns `t` in `g ⊗ g` into an
endomorphism `R`.  The vanishing of `[a₁₂, b₁₃] + [a₁₂, c₂₃] + [b₁₃, c₂₃]` in the third tensor
power of the enveloping algebra then reads `[A η, B ζ] + A [C ζ, η] + B [Cᵗ η, ζ] = 0`.

## Main definitions

* `LieAlgebra.killingContract`: the endomorphism of a tensor.

## Main results

* `LieAlgebra.killingContract_comm`: the flipped tensor gives the transpose.
* `LieAlgebra.killingContract_rTensor`: maps on the first leg.
* `LieAlgebra.killingContract_injective`: the endomorphism determines the tensor.
* `LieAlgebra.killingContract_equation`: the equation.
-/

noncomputable section

open TensorProduct Module UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]

variable (K g) in
/-- The endomorphism of a tensor: the Killing form contracts the second leg,
`a ⊗ b ↦ (η ↦ κ η b • a)`. -/
def killingContract : g ⊗[K] g →ₗ[K] Module.End K g :=
  TensorProduct.lift
    (LinearMap.mk₂ K (fun a b => ((killingForm K g).flip b).smulRight a)
      (fun a a' b => by ext; simp [smul_add])
      (fun c a b => by ext x; exact smul_comm ((killingForm K g) x b) c a)
      (fun a b b' => by ext; simp [add_smul])
      (fun c a b => by ext; simp [mul_smul]))

omit [FiniteDimensional K g] in
@[simp]
theorem killingContract_tmul (a b η : g) :
    killingContract K g (a ⊗ₜ b) η = (killingForm K g) η b • a := by
  simp [killingContract]

omit [FiniteDimensional K g] in
/-- The flipped tensor gives the transpose. -/
theorem killingContract_comm (t : g ⊗[K] g) (η θ : g) :
    (killingForm K g) (killingContract K g (TensorProduct.comm K g g t) η) θ =
      (killingForm K g) η (killingContract K g t θ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, killingContract_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rw [LieModule.traceForm_comm K g g θ b]
    ring
  | add x y hx hy => simp [map_add, LinearMap.add_apply, hx, hy]

omit [FiniteDimensional K g] in
/-- A map on the first leg composes on the left. -/
theorem killingContract_rTensor (f : g →ₗ[K] g) (t : g ⊗[K] g) :
    killingContract K g (LinearMap.rTensor g f t) = f ∘ₗ killingContract K g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => ext η; simp
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.comp_add]

variable [IsKilling K g]

/-- The endomorphism determines the tensor. -/
theorem killingContract_injective : Function.Injective (killingContract K g) := by
  have hbij : Function.Bijective (killingForm K g).flip := by
    refine ⟨?_, ?_⟩
    all_goals
      have hinj : Function.Injective (killingForm K g).flip := by
        intro x y h
        rw [← sub_eq_zero]
        refine (IsKilling.killingForm_nondegenerate K g).1 _ fun z => ?_
        have := DFunLike.congr_fun h z
        change (killingForm K g) z x = (killingForm K g) z y at this
        rw [LieModule.traceForm_comm K g g (x - y), map_sub, this, sub_self]
    · exact hinj
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq).symm).1 hinj
  let e : g ⊗[K] g ≃ₗ[K] Module.End K g :=
    TensorProduct.comm K g g ≪≫ₗ
      TensorProduct.congr (LinearEquiv.ofBijective _ hbij) (LinearEquiv.refl K g) ≪≫ₗ
      dualTensorHomEquiv K g g
  have he : ∀ t, killingContract K g t = e t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => ext η; simp [e]
    | add x y hx hy => simp [map_add, hx, hy]
  intro x y h
  rw [he, he] at h
  exact e.injective h

/-- The functional `κ (·, θ)` extended to the enveloping algebra by the adjoint representation. -/
def killingExtend (θ : g) : UniversalEnvelopingAlgebra K g →ₗ[K] K :=
  LinearMap.trace K g ∘ₗ (LinearMap.mulRight K (ad K g θ)) ∘ₗ
    (UniversalEnvelopingAlgebra.lift K (ad K g)).toLinearMap

omit [FiniteDimensional K g] [IsKilling K g] in
theorem killingExtend_ι (θ x : g) :
    killingExtend θ (UniversalEnvelopingAlgebra.ι K x) = (killingForm K g) x θ := by
  simp [killingExtend, killingForm_apply_apply, Module.End.mul_eq_comp]

/-- The product of three extended functionals on the third tensor power. -/
def killingTriple (θ η ζ : g) :
    (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g) →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin 3) K).compLinearMap
    ![killingExtend θ, killingExtend η, killingExtend ζ])

omit [FiniteDimensional K g] [IsKilling K g] in
theorem killingTriple_legs (θ η ζ x y z : g) :
    killingTriple θ η ζ (legι K g 3 0 x * legι K g 3 1 y * legι K g 3 2 z) =
      (killingForm K g) x θ * (killingForm K g) y η * (killingForm K g) z ζ := by
  rw [legι_apply, legι_apply, legι_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, killingTriple,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_three]
  rw [← killingExtend_ι θ x, ← killingExtend_ι η y, ← killingExtend_ι ζ z]
  simp [-UniversalEnvelopingAlgebra.ι_apply]

omit [FiniteDimensional K g] in
/-- The spectral Yang–Baxter equation read on endomorphisms. -/
theorem killingContract_equation {a b c : g ⊗[K] g}
    (h : legPair K g 3 0 1 a * legPair K g 3 0 2 b - legPair K g 3 0 2 b * legPair K g 3 0 1 a +
      (legPair K g 3 0 1 a * legPair K g 3 1 2 c - legPair K g 3 1 2 c * legPair K g 3 0 1 a) +
      (legPair K g 3 0 2 b * legPair K g 3 1 2 c - legPair K g 3 1 2 c * legPair K g 3 0 2 b) = 0)
    (η ζ : g) :
    ⁅killingContract K g a η, killingContract K g b ζ⁆ +
        killingContract K g a ⁅killingContract K g c ζ, η⁆ +
      killingContract K g b ⁅killingContract K g (TensorProduct.comm K g g c) η, ζ⁆ = 0 := by
  refine (IsKilling.killingForm_nondegenerate K g).1 _ fun θ => ?_
  simp only [map_add, LinearMap.add_apply]
  have h' := congrArg (killingTriple θ η ζ) h
  rw [map_zero] at h'
  refine Eq.trans ?_ h'
  rw [map_add, map_add]
  have c01 := legι_commute K g 3 (i := 0) (j := 1) (by decide)
  have c02 := legι_commute K g 3 (i := 0) (j := 2) (by decide)
  have c12 := legι_commute K g 3 (i := 1) (j := 2) (by decide)
  congr 1
  congr 1
  · clear h h'
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, map_sub, LinearMap.add_apply, add_lie, add_mul, mul_add]
        at hx hy ⊢
      linear_combination hx + hy
    | tmul p q =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, map_sub, LinearMap.add_apply, lie_add, add_mul, mul_add]
          at hx hy ⊢
        linear_combination hx + hy
      | tmul u v =>
        have e : legι K g 3 0 p * legι K g 3 1 q * (legι K g 3 0 u * legι K g 3 2 v) -
            legι K g 3 0 u * legι K g 3 2 v * (legι K g 3 0 p * legι K g 3 1 q) =
            legι K g 3 0 ⁅p, u⁆ * legι K g 3 1 q * legι K g 3 2 v := by
          rw [legι_lie, mul_assoc (legι K g 3 0 p), ← mul_assoc (legι K g 3 1 q),
            (c01 u q).symm.eq, mul_assoc (legι K g 3 0 u) (legι K g 3 2 v),
            ← mul_assoc (legι K g 3 2 v), (c02 p v).symm.eq, mul_assoc (legι K g 3 0 p),
            (c12 q v).symm.eq]
          noncomm_ring
        rw [legPair_tmul, legPair_tmul, e, killingTriple_legs]
        simp [lie_smul, smul_lie, LieModule.traceForm_comm K g g q η,
          LieModule.traceForm_comm K g g v ζ]
        ring
  · clear h h'
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, map_sub, LinearMap.add_apply, add_mul, mul_add]
        at hx hy ⊢
      linear_combination hx + hy
    | tmul p q =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, map_sub, LinearMap.add_apply, add_lie, add_mul, mul_add]
          at hx hy ⊢
        linear_combination hx + hy
      | tmul u v =>
        have e : legι K g 3 0 p * legι K g 3 1 q * (legι K g 3 1 u * legι K g 3 2 v) -
            legι K g 3 1 u * legι K g 3 2 v * (legι K g 3 0 p * legι K g 3 1 q) =
            legι K g 3 0 p * legι K g 3 1 ⁅q, u⁆ * legι K g 3 2 v := by
          rw [legι_lie, mul_assoc (legι K g 3 1 u) (legι K g 3 2 v),
            ← mul_assoc (legι K g 3 2 v), (c02 p v).symm.eq, mul_assoc (legι K g 3 0 p)
            (legι K g 3 2 v), (c12 q v).symm.eq, ← mul_assoc (legι K g 3 1 u),
            (c01 p u).symm.eq]
          noncomm_ring
        rw [legPair_tmul, legPair_tmul, e, killingTriple_legs]
        simp only [killingContract_tmul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [LieModule.traceForm_comm K g g ζ v, 
          LieModule.traceForm_apply_lie_apply K g g q u η, LieModule.traceForm_comm K g g q ⁅u, η⁆]
        ring
  · clear h h'
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, map_sub, LinearMap.add_apply, add_mul, mul_add]
        at hx hy ⊢
      linear_combination hx + hy
    | tmul p q =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, map_sub, LinearMap.add_apply, add_lie, add_mul, mul_add]
          at hx hy ⊢
        linear_combination hx + hy
      | tmul u v =>
        have e : legι K g 3 0 p * legι K g 3 2 q * (legι K g 3 1 u * legι K g 3 2 v) -
            legι K g 3 1 u * legι K g 3 2 v * (legι K g 3 0 p * legι K g 3 2 q) =
            legι K g 3 0 p * legι K g 3 1 u * legι K g 3 2 ⁅q, v⁆ := by
          rw [legι_lie, mul_assoc (legι K g 3 1 u) (legι K g 3 2 v),
            ← mul_assoc (legι K g 3 2 v), (c02 p v).symm.eq,
            mul_assoc (legι K g 3 0 p) (legι K g 3 2 v), ← mul_assoc (legι K g 3 1 u),
            (c01 p u).symm.eq, mul_assoc (legι K g 3 0 p) (legι K g 3 2 q),
            ← mul_assoc (legι K g 3 2 q) (legι K g 3 1 u), (c12 u q).symm.eq]
          noncomm_ring
        rw [legPair_tmul, legPair_tmul, e, killingTriple_legs]
        simp only [TensorProduct.comm_tmul, killingContract_tmul, smul_lie, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
        rw [LieModule.traceForm_comm K g g η u, LieModule.traceForm_apply_lie_apply K g g q v ζ,
          LieModule.traceForm_comm K g g q ⁅v, ζ⁆]
        ring

end LieAlgebra
