import Canon.Lemmas.CliffordAlgebra.Injective
import Canon.Topology.VectorBundle.StringStructure

/-!
# Conjugation by the spin group

Conjugation by an element of `Spin(V)` preserves the vectors inside the Clifford algebra, so the
covering map `spinAd` is determined by `ι (spinAd x v) = x (ι v) x⁻¹`.  It follows that it is
multiplicative, preserves norms and is trivial at the central elements `±1`.
-/

open InnerProductSpace CliffordAlgebra

namespace HigherFusion

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The square of a vector in the Clifford algebra of `v ↦ -‖v‖²`. -/
theorem ι_mul_self_spinForm (v : V) :
    ι (negNormSq V) v * ι (negNormSq V) v = algebraMap ℝ _ (-‖v‖ ^ 2) := by
  rw [ι_sq_scalar]
  simp [negNormSq, real_inner_self_eq_norm_sq]

/-- The conjugate of a vector by an element of the spin group or by its inverse is a vector. -/
theorem spin_conj_mem_range {x : (CliffordAlgebra (negNormSq V))ˣ} (hx : x ∈ spin V) :
    (∀ v, ↑x * ι (negNormSq V) v * ↑x⁻¹ ∈ LinearMap.range (ι (negNormSq V))) ∧
      ∀ v, ↑x⁻¹ * ι (negNormSq V) v * ↑x ∈ LinearMap.range (ι (negNormSq V)) := by
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    have sq : ∀ a : V, ‖a‖ = 1 → ι (negNormSq V) a * ι (negNormSq V) a = -1 := fun a ha => by
      rw [ι_mul_self_spinForm, ha, one_pow, map_neg, map_one]
    have two : ∀ a b v : V, ι (negNormSq V) a * ι _ b * ι _ v * (ι _ b * ι _ a) ∈
        LinearMap.range (ι (negNormSq V)) := fun a b v => by
      rw [show ι (negNormSq V) a * ι _ b * ι _ v * (ι _ b * ι _ a) =
        ι _ a * (ι _ b * ι _ v * ι _ b) * ι _ a by simp only [mul_assoc], ι_mul_ι_mul_ι,
        ι_mul_ι_mul_ι]
      exact LinearMap.mem_range_self _ _
    rcases hs with hs | ⟨a, b, ha, hb, hs⟩
    · have hi : (↑s⁻¹ : CliffordAlgebra (negNormSq V)) = -1 :=
        Units.inv_eq_of_mul_eq_one_right (by rw [hs, neg_mul_neg, one_mul])
      constructor <;> intro v <;> simp [hs, hi]
    · have hi : (↑s⁻¹ : CliffordAlgebra (negNormSq V)) = ι _ b * ι _ a :=
        Units.inv_eq_of_mul_eq_one_right (by
          rw [hs, mul_assoc, ← mul_assoc (ι _ b), sq b hb, neg_one_mul, mul_neg, sq a ha, neg_neg])
      constructor <;> intro v <;> simp only [hs, hi] <;> exact two _ _ v
  | one => simp
  | mul y z _ _ hy hz =>
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain ⟨w, hw⟩ := hz.1 v
      obtain ⟨w', hw'⟩ := hy.1 w
      exact ⟨w', by rw [hw', hw]; simp only [mul_inv_rev, Units.val_mul, mul_assoc]⟩
    · obtain ⟨w, hw⟩ := hy.2 v
      obtain ⟨w', hw'⟩ := hz.2 w
      exact ⟨w', by rw [hw', hw]; simp only [mul_inv_rev, Units.val_mul, mul_assoc]⟩
  | inv y _ hy => exact ⟨fun v => by simpa using hy.2 v, fun v => by simpa using hy.1 v⟩

/-- The covering map is conjugation in the Clifford algebra. -/
theorem ι_spinAd_eq_conj (x : spin V) (v : V) :
    ι (negNormSq V) (spinAd x v) = ↑x.1 * ι (negNormSq V) v * ↑(x.1⁻¹) := by
  obtain ⟨w, hw⟩ := (spin_conj_mem_range x.2).1 v
  rw [← hw]
  refine congrArg _ ?_
  simp only [spinAd, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc, ← hw, equivExterior,
    changeFormEquiv_apply, changeForm_ι]
  exact ExteriorAlgebra.ι_leftInverse w

/-- Vectors are determined by their images in the Clifford algebra. -/
theorem ι_spinForm_injective : Function.Injective (ι (negNormSq V)) :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ι_injective_of_invertible_two (negNormSq V)

/-- A unit that commutes with the vectors acts trivially. -/
theorem spinAd_apply_of_commute (x : spin V) (v : V)
    (hx : Commute (↑x.1 : CliffordAlgebra (negNormSq V)) (ι _ v)) : spinAd x v = v :=
  ι_spinForm_injective (by rw [ι_spinAd_eq_conj, hx.eq, mul_assoc, Units.mul_inv, mul_one])

/-- The covering map is multiplicative. -/
theorem spinAd_mul_apply (x y : spin V) (v : V) :
    spinAd (x * y) v = spinAd x (spinAd y v) :=
  ι_spinForm_injective (by
    simp only [ι_spinAd_eq_conj, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, mul_assoc])

/-- The covering map preserves norms. -/
theorem norm_spinAd_apply (x : spin V) (v : V) : ‖spinAd x v‖ = ‖v‖ := by
  have h := ι_mul_self_spinForm (spinAd x v)
  rw [ι_spinAd_eq_conj, mul_assoc, ← mul_assoc (↑(x.1⁻¹) : CliffordAlgebra (negNormSq V)),
    ← mul_assoc (↑(x.1⁻¹) : CliffordAlgebra (negNormSq V)), Units.inv_mul, one_mul,
    mul_assoc (↑x.1 : CliffordAlgebra (negNormSq V)), ← mul_assoc (ι _ v), ι_mul_self_spinForm,
    ← mul_assoc, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one] at h
  have h2 : -‖v‖ ^ 2 = -‖spinAd x v‖ ^ 2 :=
    letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    algebraMap_injective_of_invertible_two (negNormSq V) h
  exact ((sq_eq_sq₀ (norm_nonneg v) (norm_nonneg _)).1 (neg_inj.1 h2)).symm

end HigherFusion
