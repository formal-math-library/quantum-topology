/-
Operators over a line with a zero, beside static operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks

/-!
# Operators with a zero

Multiplication by a function with a zero carries a static operator `1 + β R` to an operator
`1 + b R` over a line.  The new operator has further solutions, which further equations `θ` at the
zero detect.  Beside the static operator it becomes complex linear, for a complex structure on pairs
which exchanges both operators where they are equal.

## Main result

* `FurtherProofs.InstantonKnot.IsTurn.becomesLinearBeside`: **the operator becomes complex
  linear.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {p q c d b β m k n : ℝ →ᵇ H →L[ℝ] H}

/-- Complex structures on pairs of paths. -/
theorem CommutesUpTo.isPairStructure (hp : CommutesUpTo R p c) (hq : CommutesUpTo R q d)
    (h1 : p * p - q * q = -1) (h2 : p * q = q * p) (h3 : p * c = q * d) :
    IsPairStructure R (fibreMul volume 2 p) (fibreMul volume 2 q) (fibreMul volume 2 c)
      (fibreMul volume 2 d) where
  comm := hp
  comm' := hq
  apply_sub_apply f := by
    have h4 := congrArg (fun x => fibreMul volume 2 x f) h1
    simp only [map_sub, map_neg] at h4
    rw [← fibreMul_mul, ← fibreMul_mul]
    refine h4.trans (congrArg (-·) (fibreMul_one f))
  apply_comm f := by rw [← fibreMul_mul, h2, fibreMul_mul]
  apply_eq f := by rw [← fibreMul_mul, h3, fibreMul_mul]

theorem greenOperator_apply (f : SquarePaths H) :
    greenOperator R b f = f + fibreMul volume 2 b (R f) := rfl

private theorem greenOperator_add_smul (z : ℝ) :
    greenOperator R β + z • (fibreMul volume 2 n ∘L R) = greenOperator R (β + z • n) := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [add_apply, greenOperator_apply, greenOperator_apply, fibreMul_add_apply, map_smul, add_assoc]
  rfl

/-- Multiplication carries solutions to solutions. -/
private theorem CommutesUpTo.greenOperator_eq (hm : CommutesUpTo R m k) (hk : k + b * m = m * β)
    (f : SquarePaths H) : greenOperator R b (fibreMul volume 2 m f + fibreMul volume 2 k (R f)) =
      fibreMul volume 2 m (greenOperator R β f) := by
  have h5 : fibreMul volume 2 k (R f) + fibreMul volume 2 b (fibreMul volume 2 m (R f)) =
      fibreMul volume 2 m (fibreMul volume 2 β (R f)) := by
    rw [← fibreMul_mul, ← fibreMul_mul, ← hk, fibreMul_add_apply]
  rw [greenOperator_apply, greenOperator_apply, hm f, add_assoc, h5, map_add]

/-- **An operator with a zero** becomes complex linear beside a static one.  Multiplication by `m`
carries solutions of the static operator to solutions of the other one, which do not see the further
equations `θ`. -/
private theorem CommutesUpTo.becomesLinearBeside {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hR : Function.Injective R) (hp : CommutesUpTo R p c)
    (hq : CommutesUpTo R q d) (h1 : p * p - q * q = -1) (h2 : p * q = q * p) (h3 : p * c = q * d)
    (h4 : q * c - p * d = n) (hb : b * p = p * b) (hbq : b * q = q * β) (hqb : q * b = β * q)
    (hβ : β * p = p * β) (hm : CommutesUpTo R m k) (hk : k + b * m = m * β) (hmn : m * n = n)
    (hnm : n * m = n) {θ : SquarePaths H →L[ℝ] F} {I : F →L[ℝ] F} (hI : ∀ y, I (I y) = -y)
    (hθp : ∀ u, θ (fibreMul volume 2 p u) = I (θ u)) (hθq : ∀ u, θ (fibreMul volume 2 q u) = 0)
    (hi : (clockOperator R b θ).IsInvertible)
    (hi' : ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2), (greenOperator R (β + z • n)).IsInvertible)
    (hθ : ∀ f g, greenOperator R β f = fibreMul volume 2 n g →
      θ (fibreMul volume 2 m (R f)) = 0) :
    BecomesLinearBeside R (fibreMul volume 2 p) (fibreMul volume 2 q) (greenOperator R β)
      (greenOperator R b) θ I := by
  have comp {x y x' y' : ℝ →ᵇ H →L[ℝ] H} (h : x * y = x' * y') (u : SquarePaths H) :
      fibreMul volume 2 x (fibreMul volume 2 y u) =
        fibreMul volume 2 x' (fibreMul volume 2 y' u) := by
    rw [← fibreMul_mul, h, fibreMul_mul]
  refine (hp.isPairStructure hq h1 h2 h3).becomesLinearBeside hR (B := fibreMul volume 2 b)
    (B' := fibreMul volume 2 β) (N := fibreMul volume 2 n ∘L R) (comp hb) (comp hbq) (comp hqb)
      (comp hβ) hI hθp hθq greenOperator_apply greenOperator_apply (fun f => ?_) hi (fun z hz => ?_)
        (fun f g hfg => ⟨_, (hm.greenOperator_eq hk f).trans ?_, ?_, ?_⟩)
  · refine (congrArg (fun x => fibreMul volume 2 x (R f)) h4).symm.trans ?_
    rw [map_sub, sub_apply, fibreMul_mul, fibreMul_mul]
  · rw [greenOperator_add_smul]
    exact hi' z hz
  · refine (congrArg (fibreMul volume 2 m) hfg).trans ((fibreMul_mul m n (R g)).symm.trans ?_)
    rw [hmn]
    rfl
  · exact (congrArg θ (hm f)).trans (hθ f (R g) hfg)
  · refine (congrArg (fibreMul volume 2 n) (hm f)).trans ((fibreMul_mul n m (R f)).symm.trans ?_)
    rw [hnm]
    rfl

/-- The hyperbolic functions of a turn. -/
theorem IsTurn.commutesUpTo_add {U : (ℝ →ᵇ H →L[ℝ] H)ˣ} {w : ℝ →ᵇ H →L[ℝ] H}
    (h : IsTurn R U (w * U.1)) (hw : w * U.1 = U.1 * w) :
    CommutesUpTo R ((1 / 2 : ℝ) • (U.1 - U⁻¹.1)) (w * ((1 / 2 : ℝ) • (U.1 + U⁻¹.1))) ∧
      CommutesUpTo R ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)) (w * ((1 / 2 : ℝ) • (U.1 - U⁻¹.1))) := by
  have h1 : CommutesUpTo R U.1 (w * U.1) := fun f => (h.comm f).symm
  have h2 : CommutesUpTo R U⁻¹.1 (-(w * U⁻¹.1)) := by
    have h3 : U⁻¹.1 * (w * U.1) * U⁻¹.1 = w * U⁻¹.1 := by
      rw [hw, ← mul_assoc, U.inv_mul, one_mul]
    have h4 : CommutesUpTo R U⁻¹.1 (-(U⁻¹.1 * (w * U.1) * U⁻¹.1)) := h.comm_inv
    rwa [h3] at h4
  constructor
  · have h3 := (h1.add (h2.smul (-1))).smul (1 / 2)
    convert h3 using 1
    · module
    · rw [mul_smul_comm, mul_add]
      module
  · have h3 := (h1.add h2).smul (1 / 2)
    convert h3 using 1
    rw [mul_smul_comm, mul_sub]
    module


/-- The complex structure of a turn. -/
private theorem turn_mul {A : Type*} [Ring A] [Module ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] (U : Aˣ) {w : A} (hw : w * U.1 = U.1 * w) :
    let p := (1 / 2 : ℝ) • (U.1 - U⁻¹.1)
    let q := (1 / 2 : ℝ) • (U.1 + U⁻¹.1)
    p * p - q * q = -1 ∧ p * q = q * p ∧ p * (w * q) = q * (w * p) ∧
      q * (w * q) - p * (w * p) = w := by
  have h1 : w * U⁻¹.1 = U⁻¹.1 * w := by
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hw, mul_assoc, U.mul_inv, mul_one]
  intro p q
  have h2 : p * q = q * p := by
    simp only [p, q, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, U.mul_inv,
      U.inv_mul]
    module
  have h3 : p * p - q * q = -1 := by
    simp only [p, q, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, U.mul_inv,
      U.inv_mul]
    module
  have h4 : w * p = p * w := by
    simp only [p, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hw, h1]
  have h5 : w * q = q * w := by
    simp only [q, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hw, h1]
  refine ⟨h3, h2, ?_, ?_⟩
  · rw [← mul_assoc, ← h4, ← mul_assoc, ← h5, mul_assoc, mul_assoc, h2]
  · rw [← mul_assoc, ← h5, ← mul_assoc, ← h4, mul_assoc, mul_assoc, ← mul_sub, ← neg_sub, h3,
      neg_neg, mul_one]

/-- **An operator with a zero** becomes complex linear beside a static one.  The complex structure
on pairs exchanges the two operators where the turn `U` is real, and they are equal there. -/
theorem IsTurn.becomesLinearBeside {U : (ℝ →ᵇ H →L[ℝ] H)ˣ} {w : ℝ →ᵇ H →L[ℝ] H} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hR : Function.Injective R)
    (hU : IsTurn R U (w * U.1)) (hw : w * U.1 = U.1 * w) (hb : b * U.1 = U.1 * b)
    (hβ : β * U.1 = U.1 * β) (hbβ : (b - β) * (U.1 + U⁻¹.1) = 0) (hm : CommutesUpTo R m k)
    (hk : k + b * m = m * β) (hmw : m * w = w) (hwm : w * m = w) {θ : SquarePaths H →L[ℝ] F}
    {I : F →L[ℝ] F} (hI : ∀ y, I (I y) = -y) (hθ : ∀ u, θ (fibreMul volume 2 U.1 u) = I (θ u))
    (hi : (clockOperator R b θ).IsInvertible)
    (hi' : ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2), (greenOperator R (β + z • w)).IsInvertible)
    (h : ∀ f g, greenOperator R β f = fibreMul volume 2 w g →
      θ (fibreMul volume 2 m (R f)) = 0) :
    BecomesLinearBeside R (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 - U⁻¹.1)))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 + U⁻¹.1))) (greenOperator R β) (greenOperator R b)
        θ I := by
  have inv {x : ℝ →ᵇ H →L[ℝ] H} (hx : x * U.1 = U.1 * x) : x * U⁻¹.1 = U⁻¹.1 * x := by
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hx, mul_assoc, U.mul_inv, mul_one]
  have hθ' (u) : θ (fibreMul volume 2 U⁻¹.1 u) = -I (θ u) := by
    have h1 := hθ (fibreMul volume 2 U⁻¹.1 u)
    rw [← fibreMul_mul, U.mul_inv, fibreMul_one] at h1
    rw [h1, hI, neg_neg]
  obtain ⟨h1, h2, h3, h4⟩ := turn_mul U hw
  have h5 : (b - β) * ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)) = 0 := by rw [mul_smul_comm, hbβ, smul_zero]
  have h6 : b * ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)) = (1 / 2 : ℝ) • (U.1 + U⁻¹.1) * b := by
    rw [mul_smul_comm, mul_add, hb, inv hb, smul_mul_assoc, add_mul]
  have h7 : β * ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)) = (1 / 2 : ℝ) • (U.1 + U⁻¹.1) * β := by
    rw [mul_smul_comm, mul_add, hβ, inv hβ, smul_mul_assoc, add_mul]
  rw [sub_mul, sub_eq_zero] at h5
  refine (hU.commutesUpTo_add hw).1.becomesLinearBeside hR (hU.commutesUpTo_add hw).2 h1 h2 h3 h4 ?_
    (h5.trans h7) (h6.symm.trans h5) ?_ hm hk hmw hwm hI (fun u => ?_) (fun u => ?_) hi hi' h
  · rw [mul_smul_comm, mul_sub, hb, inv hb, smul_mul_assoc, sub_mul]
  · rw [mul_smul_comm, mul_sub, hβ, inv hβ, smul_mul_assoc, sub_mul]
  · rw [map_smul, map_sub, smul_apply, sub_apply, map_smul, map_sub, hθ, hθ']
    module
  · rw [map_smul, map_add, smul_apply, add_apply, map_smul, map_add, hθ, hθ', add_neg_cancel,
      smul_zero]

end FurtherProofs.InstantonKnot
