import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Stabilisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.RealVector

/-!
# Core functions on conjugates of twists

Let `a` act on the classes as `x ↦ x + s ω(x, v) v` with `s = ±1` and let its crossed vector be
`c v`.  A conjugate `q a q⁻¹` is of the same kind along `q v`, with `c` replaced by
`c' = c - s ω(k q, q v)`, and a function `d` with coboundary `ω(k α⁻¹, k β) + r τ(α, β)` satisfies
`d (q a q⁻¹) + s c'² = d a + s c²`.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsClassTwist a s c v`: the data.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsClassTwist.conj`: the conjugate.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsClassTwist.apply_conj_eq`: the invariant.
-/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The element acts on the classes as the transvection of sign `s` along `v` and has crossed
vector `c v`. -/
structure IsClassTwist (a : wordStabilizer g) (s c : ℤ) (v : Vec g) : Prop where
  /-- The action. -/
  mulVec_eq : ∀ x, classMatrix (a : Aut g) *ᵥ x = x + (s * omega x v) • v
  /-- The crossed vector. -/
  crossed_eq : crossed (a : Aut g) = c • v

namespace IsClassTwist

variable {a : wordStabilizer g} {s c : ℤ} {v : Vec g}

/-- The action on real classes. -/
theorem realEquiv_apply (h : IsClassTwist a s c v) (x : Fin g ⊕ Fin g → ℝ) :
    realEquiv g a x =
      x + ((s : ℝ) * meyerSymplecticForm (Fin g) x (realVec v)) • realVec v := by
  suffices hl : (realEquiv g a).toLinearMap = LinearMap.id +
      ((s : ℝ) • (meyerSymplecticForm (Fin g)).flip (realVec v)).smulRight (realVec v) from
    LinearMap.congr_fun hl x
  refine (Pi.basisFun ℝ (Fin g ⊕ Fin g)).ext fun i => ?_
  have hi : (Pi.basisFun ℝ (Fin g ⊕ Fin g)) i = realVec (Pi.single i 1 : Vec g) := by
    funext y
    simp [realVec, Pi.single_apply, apply_ite (fun z : ℤ => (z : ℝ))]
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, realEquiv, MonoidHom.comp_apply,
    Matrix.linearEquivHom_apply, coe_realHom, hi]
  funext y
  rw [show realVec (Pi.single i 1 : Vec g) = (Int.castRingHom ℝ) ∘ (Pi.single i 1 : Vec g) from
    rfl, ← RingHom.map_mulVec, h.mulVec_eq]
  simp [Function.comp_def, cast_omega]
  rfl

/-- A product with the crossed vector of an inverse. -/
theorem mulVec_crossed_inv (q : wordStabilizer g) :
    classMatrix (q : Aut g) *ᵥ crossed ((q⁻¹ : wordStabilizer g) : Aut g) =
      -crossed (q : Aut g) := by
  have := crossed_mul q q⁻¹
  rw [mul_inv_cancel, Subgroup.coe_one, crossed_one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

/-- **The conjugate of a twist.** -/
theorem conj (h : IsClassTwist a s c v) (q : wordStabilizer g) :
    IsClassTwist (q * a * q⁻¹) s
      (c - s * omega (crossed (q : Aut g)) (classMatrix (q : Aut g) *ᵥ v))
      (classMatrix (q : Aut g) *ᵥ v) := by
  have hqq : ∀ x, classMatrix (q : Aut g) *ᵥ (classMatrix ((q⁻¹ : wordStabilizer g) : Aut g) *ᵥ x) =
      x := fun x => by
    rw [Matrix.mulVec_mulVec, ← classMatrix_mul, ← Subgroup.coe_mul, mul_inv_cancel,
      Subgroup.coe_one, classMatrix_one, Matrix.one_mulVec]
  refine ⟨fun x => ?_, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, classMatrix_mul, classMatrix_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.mulVec_eq, Matrix.mulVec_add,
      Matrix.mulVec_smul, hqq]
    congr 2
    conv_rhs => rw [← hqq x, omega_mulVec]
  · rw [mul_assoc, crossed_mul, crossed_mul, h.mulVec_eq, h.crossed_eq, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_crossed_inv,
      ← omega_mulVec q (crossed ((q⁻¹ : wordStabilizer g) : Aut g)) v, mulVec_crossed_inv,
      map_neg, LinearMap.neg_apply]
    module

/-- **The invariant of conjugates**: `d + s c²` is the same on `a` and on `q a q⁻¹`. -/
theorem apply_conj_eq {r : ℚ} {d : wordStabilizer g → ℚ} (hd : IsCoreFun r d)
    (h : IsClassTwist a s c v) (hs : s * s = 1) (q : wordStabilizer g) :
    d (q * a * q⁻¹) +
        s * ((c - s * omega (crossed (q : Aut g)) (classMatrix (q : Aut g) *ᵥ v) : ℤ) : ℚ) ^ 2 =
      d a + s * (c : ℚ) ^ 2 := by
  set w := classMatrix (q : Aut g) *ᵥ v
  set p := omega (crossed (q : Aut g)) w
  have hqa : crossed ((q * a : wordStabilizer g) : Aut g) = crossed (q : Aut g) + c • w := by
    rw [crossed_mul, h.crossed_eq, Matrix.mulVec_smul]
  have hs' : (s : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hs
  have hsum : prefixSum pairCocycle q [a, q⁻¹] = -(p * (2 * c - s * p)) := by
    simp only [prefixSum, add_zero]
    rw [pairCocycle_eq, pairCocycle_eq, hqa, (h.conj q).crossed_eq]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, omega_self,
      smul_eq_mul, zero_add, mul_zero, add_zero, w, p]
    ring
  rw [hd.apply_conj hs' h.realEquiv_apply q, hsum]
  push_cast
  have hsq : (s : ℚ) * s = 1 := by exact_mod_cast hs
  linear_combination ((s : ℚ) * (p : ℚ) ^ 2 - 2 * (c : ℚ) * p) * hsq

/-- Adding handles keeps a twist a twist. -/
theorem addHandles {n : ℕ} (h : IsClassTwist a s c v) :
    IsClassTwist (addHandles g n a) s c (inclusionMatrix g n *ᵥ v) := by
  have hadd : ∀ b : Fin (g + n) ⊕ Fin (g + n),
      classMatrix (addHandlesAut g n (a : Aut g)) *ᵥ Pi.single b 1 =
        Pi.single b 1 + (s * omega (Pi.single b 1) (inclusionMatrix g n *ᵥ v)) •
          (inclusionMatrix g n *ᵥ v) := by
    intro b
    rw [Matrix.mulVec_single_one]
    by_cases hb : ∃ b₀, inclusion g n b₀ = b
    · obtain ⟨b₀, rfl⟩ := hb
      have hcol : inclusionMatrix g n *ᵥ (Pi.single b₀ 1 : Vec g) =
          Pi.single (inclusion g n b₀) 1 := by
        ext p
        simp [inclusionMatrix, Pi.single_apply]
      rw [show (classMatrix (addHandlesAut g n (a : Aut g))).col (inclusion g n b₀) =
          inclusionMatrix g n *ᵥ (classMatrix (a : Aut g) *ᵥ Pi.single b₀ 1) by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
        ext p
        exact classMatrix_addHandlesAut_old _ _ _,
        h.mulVec_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hcol, ← hcol, omega_inclusionMatrix]
    · push Not at hb
      have h0 : ∀ (w : Vec g) (p : Fin (g + n) ⊕ Fin (g + n)), (∀ b₀, inclusion g n b₀ ≠ p) →
          (inclusionMatrix g n *ᵥ w) p = 0 := fun w p hp =>
        show ∑ b₀, inclusionMatrix g n p b₀ * w b₀ = 0 from
          Finset.sum_eq_zero fun b₀ _ => by simp [inclusionMatrix, (hp b₀).symm]
      have hω : omega (Pi.single b 1) (inclusionMatrix g n *ᵥ v) = 0 := by
        rw [omega_swap]
        rcases b with j | j <;> simp only [omega_single_inl, omega_single_inr, neg_neg,
          neg_eq_zero] <;> refine h0 v _ fun b₀ hb₀ => ?_
        · rcases b₀ with i | i <;> simp only [inclusion, Sum.map_inl, Sum.map_inr, reduceCtorEq,
            Sum.inr.injEq] at hb₀
          exact hb (.inl i) (by simp [inclusion, hb₀])
        · rcases b₀ with i | i <;> simp only [inclusion, Sum.map_inl, Sum.map_inr, reduceCtorEq,
            Sum.inl.injEq] at hb₀
          exact hb (.inr i) (by simp [inclusion, hb₀])
      rw [hω, mul_zero, zero_smul, add_zero]
      ext p
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using
        classMatrix_addHandlesAut_new (n := n) (a : Aut g) hb p
  refine ⟨fun x => ?_, by rw [crossed_addHandles, h.crossed_eq, Matrix.mulVec_smul]⟩
  rw [coe_addHandles]
  suffices hl : Matrix.toLin' (classMatrix (addHandlesAut g n (a : Aut g))) = LinearMap.id +
      (s • omega.flip (inclusionMatrix g n *ᵥ v)).smulRight (inclusionMatrix g n *ᵥ v) from
    LinearMap.congr_fun hl x
  refine (Pi.basisFun ℤ _).ext fun b => ?_
  simpa using hadd b

end IsClassTwist

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
