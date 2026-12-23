/-
The pairing of wheels in the value of a lens space.
-/
import Canon.Aarhus.LensPairing
import Canon.Lemmas.Aarhus.LensPairing
import Canon.Lemmas.Jacobi.WheelsPairing.Product
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.LMO.UnionGraft
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The pairing `⟨Ω_x, Ω_x⁻¹ Ω_{x/p}⟩` and the pairings of two wheels elements

By pseudo-linearity the pairing of a term of `Ω` with a product is the product of two pairings.
So the series of the pairings of `Ω⁻¹` with `Ω` is inverse to that of `Ω` with itself, and the
pairing of the lens space is the quotient of two pairings of wheels.

## Main results

* `Jacobi.FullOpenSpace.innerProduct_eq_closedPart_diffOp`: the inner product as an operator.
* `Jacobi.wheelsPairing_neg`, `Jacobi.isUnit_wheelsPairing`.
* `Jacobi.lensPairing_mul_wheelsPairing_one`: the pairing of the lens space.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open Diagram GradedCompletion

section ring

variable {R : Type*} [CommRing R]

/-- For graphs with as many legs, all on vertices, the inner product is the part without legs of
the operator of one on the other. -/
theorem innerProduct_eq_closedPart_diffOp {n : ℕ} {x y : FullOpenSpace R}
    (hx : x ∈ wheelsPart R n) (hy : y ∈ wheelsPart R n) :
    innerProduct R x y = closedPart R (diffOp R y x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      conv_rhs => rw [← cls_fin, ← cls_fin, diffOp_cls_cls, map_sum]
      rw [innerProduct, lift_of, lift_of, Space.legPairing_apply]
      refine Fintype.sum_equiv ((Equiv.ofBijective (fun φ : Fin n ≃ Fin n => φ.symm.toEmbedding)
        ⟨fun a b e => Equiv.symm_bijective.injective (Equiv.ext fun i => DFunLike.congr_fun e i),
          fun ψ => ⟨(Equiv.ofBijective ψ ⟨ψ.injective, Finite.injective_iff_surjective.1
            ψ.injective⟩).symm, Function.Embedding.ext fun i => rfl⟩⟩)) _ _ fun φ => ?_
      change _ = closedPart R (cls R ((D.sum C).glue (matching φ.symm.toEmbedding) _))
      have hm : ∀ z, matching φ.symm.toEmbedding (matching φ.symm.toEmbedding z) = z :=
        matching_matching _
      have hcomm : ∀ z : Fin n ⊕ Fin n, pairLegs φ (Equiv.sumComm _ _ z) =
          Equiv.sumComm _ _ (matching φ.symm.toEmbedding z) := by
        rintro (l | l)
        · rfl
        · have h := matching_inr_apply φ.symm.toEmbedding (φ l)
          rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at h
          simp [h, pairLegs]
      have : IsEmpty {z : Fin n ⊕ Fin n // matching φ.symm.toEmbedding z = z} :=
        ⟨fun z => pairLegs_ne φ (Equiv.sumComm _ _ z.1) (by rw [hcomm, z.2])⟩
      rw [← Space.union_comm R (Space.of R n D) (Space.of R n C),
        Space.contract_relabelLegs R 0 (Equiv.sumComm _ _) hm (pairLegs_pairLegs φ) hcomm,
        Space.relabelLegs_relabelLegs, ← Diagram.cls_fin n D, ← Diagram.cls_fin n C,
        Space.union_cls_cls, Space.contract_cls,
        glueLoops_eq_zero_of_glueProper (glueProper_sum_matching hD C _), pow_zero, one_smul,
        cls_eq_ofSpace_empty, closedPart_ofSpace]
      exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- Gluing two graphs with as many legs as vertices gives graphs with as many vertices as both. -/
theorem closedPart_diffOp_mem {l : ℕ} {x y : FullOpenSpace R} (hx : x ∈ wheelsPart R l)
    (hy : y ∈ wheelsPart R l) :
    closedPart R (diffOp R x y) ∈ Space.trivalentPart R Empty (2 * l) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, -, rfl⟩ := hy
      rw [← cls_fin, ← cls_fin, diffOp_cls_cls, map_sum]
      refine Submodule.sum_mem _ fun φ _ => ?_
      have : IsEmpty {x : Fin l ⊕ Fin l // matching φ x = x} := by
        have h := Diagram.card_matching_fixed φ
        rw [Fintype.card_fin] at h
        exact Fintype.card_eq_zero_iff.mp (by omega)
      rw [cls_eq_ofSpace_empty, closedPart_ofSpace, Space.relabelLegs_cls,
        show 2 * l = Fintype.card (Fin l ⊕ Fin l) by simp; omega]
      exact Space.cls_mem_trivalentPart R _
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => simp only [map_smul]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ha

end ring

variable (k : Type*) [Field k] [CharZero k]

/-- The series under the exponential begins in degree two. -/
theorem component_zero_wheelSeries : component (degreePart k) 0 (wheelSeries k) = 0 := by
  rw [component_wheelSeries, modifiedBernoulli_zero, map_zero, zero_smul]

/-- The wheels element has no terms of odd degree. -/
theorem component_wheels_of_odd {d : ℕ} (hd : Odd d) :
    component (degreePart k) d (wheels k) = 0 :=
  component_exp_eq_zero_of_odd _ (fun m hm => by
    rw [component_wheelSeries, modifiedBernoulli_of_odd hm, map_zero, zero_smul]) hd

/-- The inverse of the wheels element has terms with as many legs as vertices. -/
theorem component_exp_neg_wheelSeries_mem (d : ℕ) :
    component (degreePart k) d (GradedCompletion.exp (-wheelSeries k)) ∈ wheelsPart k d :=
  component_exp_mem (-wheelSeries k) (fun m => by
    rw [map_neg, component_wheelSeries]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (wheel_mem_wheelsPart k m))) d

/-- The pairing of the term of degree `l` of the inverse of the wheels element with that of
`Ω`. -/
def inverseWheelsNorm (l : ℕ) : Space k Empty :=
  closedPart k (diffOp k (component (degreePart k) l (GradedCompletion.exp (-wheelSeries k)))
    (component (degreePart k) l (wheels k)))

/-- The norms in odd degrees vanish. -/
theorem wheelsNorm_of_odd {l : ℕ} (hl : Odd l) : wheelsNorm k l = 0 := by
  rw [wheelsNorm, component_wheels_of_odd k hl, map_zero, map_zero]

/-- **Pseudo-linearity for a product**: it pairs with `Ω` to a product of two pairings. -/
theorem closedPart_diffOp_exp_neg_mul (i j : ℕ) :
    closedPart k (diffOp k (component (degreePart k) i (GradedCompletion.exp (-wheelSeries k)) *
        component (degreePart k) j (wheels k)) (component (degreePart k) (i + j) (wheels k))) =
      inverseWheelsNorm k i * wheelsNorm k j := by
  rw [diffOp_mul, diffOp_component_wheels_component_wheels, if_pos (Nat.le_add_left j i),
    Nat.add_sub_cancel, mul_comm _ (ofSpace k Empty (wheelsNorm k j)), diffOp_ofSpace_mul,
    ← ofSpace_closedPart_diffOp (component_exp_neg_wheelSeries_mem k i) (component_wheels_mem k i),
    ← ofSpace_empty_mul, closedPart_ofSpace, mul_comm]
  rfl

/-- The pairings of `Ω⁻¹` are inverse to those of `Ω`. -/
theorem sum_inverseWheelsNorm_mul (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, inverseWheelsNorm k p.1 * wheelsNorm k p.2 =
      if n = 0 then 1 else 0 := by
  have hone : GradedCompletion.exp (-wheelSeries k) * wheels k = 1 := by
    rw [mul_comm, wheels, exp_mul_exp_neg (component_zero_wheelSeries k)]
  calc _ = closedPart k (diffOp k
        (component (degreePart k) n (GradedCompletion.exp (-wheelSeries k) * wheels k))
        (component (degreePart k) n (wheels k))) := by
        rw [component_mul, map_sum, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, closedPart_diffOp_exp_neg_mul]
    _ = _ := by
        rw [hone, component_one]
        split_ifs with h
        · subst h
          rw [component_zero_wheels, diffOp_one, ← ofSpace_empty_one, closedPart_ofSpace]
        · simp

end FullOpenSpace

open FullOpenSpace GradedCompletion

section pairing

variable {k : Type*} [Field k] [CharZero k]

/-- The pairing does not see the sign of the weight. -/
theorem wheelsPairing_neg (t : k) : wheelsPairing k (-t) = wheelsPairing k t :=
  GradedCompletion.ext fun n => by
    rcases Nat.even_or_odd n with h | h
    · rw [component_wheelsPairing, component_wheelsPairing, neg_neg, h.neg_pow]
    · rw [component_wheelsPairing, component_wheelsPairing, wheelsNorm_of_odd k h, smul_zero,
        smul_zero]

/-- The pairing is a unit. -/
theorem isUnit_wheelsPairing (t : k) : IsUnit (wheelsPairing k t) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (by
    rw [component_wheelsPairing, pow_zero, one_smul, wheelsNorm_zero])

end pairing

/-- The terms of the pairing of the lens space. -/
theorem component_lensPairing (p n : ℕ) :
    component (Space.degreePart ℂ) n (Aarhus.lensPairing p) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        (p : ℂ)⁻¹ ^ q.2 • (inverseWheelsNorm ℂ q.1 * wheelsNorm ℂ q.2) := by
  have hx : component (FullOpenSpace.degreePart ℂ) n
      (GradedCompletion.exp (-wheelSeries ℂ) * Aarhus.scaledWheels p) ∈ wheelsPart ℂ n := by
    rw [component_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Aarhus.scaledWheels, component_mk]
    exact SetLike.GradedMul.mul_mem (component_exp_neg_wheelSeries_mem ℂ q.1)
      (Submodule.smul_mem _ _ (component_wheels_mem ℂ q.2))
  refine (Aarhus.component_lensPairing p n).trans ?_
  rw [innerProduct_eq_closedPart_diffOp (component_wheels_mem ℂ n) hx,
    Space.vertexProj_of_mem ℂ _ (closedPart_diffOp_mem hx (component_wheels_mem ℂ n)),
    component_mul, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Aarhus.scaledWheels, component_mk,
    mul_smul_comm, map_smul, LinearMap.smul_apply, map_smul, closedPart_diffOp_exp_neg_mul]

/-- **The pairing of the lens space**: times the pairing with weight one it is the pairing with
weight `1 / p`. -/
theorem lensPairing_mul_wheelsPairing_one (p : ℕ) :
    Aarhus.lensPairing p * wheelsPairing ℂ 1 = wheelsPairing ℂ (p : ℂ)⁻¹ := by
  set M : Space.Completed ℂ := GradedCompletion.mk _ fun n =>
    ⟨inverseWheelsNorm ℂ n, closedPart_diffOp_mem (component_exp_neg_wheelSeries_mem ℂ n)
      (component_wheels_mem ℂ n)⟩
  have hM : M * wheelsPairing ℂ 1 = 1 := GradedCompletion.ext fun n => by
    rw [component_mul, component_one, ← sum_inverseWheelsNorm_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [component_mk, component_wheelsPairing]
    rcases Nat.even_or_odd q.2 with h | h
    · rw [h.neg_pow, one_pow, one_smul]
    · rw [wheelsNorm_of_odd ℂ h, smul_zero, mul_zero]
  have hlens : Aarhus.lensPairing p = M * wheelsPairing ℂ (p : ℂ)⁻¹ :=
    GradedCompletion.ext fun n => by
      rw [component_lensPairing, component_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [component_mk, component_wheelsPairing, mul_smul_comm]
      rcases Nat.even_or_odd q.2 with h | h
      · rw [h.neg_pow]
      · rw [wheelsNorm_of_odd ℂ h, mul_zero, smul_zero, smul_zero]
  rw [hlens, mul_right_comm, hM, one_mul]

end Jacobi

end
