/-
The roots of a family of polynomials form a covering away from the singular set.
-/
import Canon.Published3.Covering.AlgebraicFunction
import Canon.Lemmas.Covering.PullbackAlong
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Roots of polynomials form a covering

## Main results

* `Published3.AlgebraicFunction.isCoveringMap_rootCovering`: for a family of polynomials of degree
  at most `n` whose coefficients depend continuously on the parameter, the root covering is a
  covering map.
-/

open Polynomial Set Topology

noncomputable section

namespace Published3
namespace AlgebraicFunction

/-! ### The universal family of monic polynomials -/

variable {m : ℕ}

/-- The sum `w^(m+1) + a_m w^m + ⋯ + a_1 w`: a monic polynomial without its constant term. -/
def monicPart (x : (Fin m → ℂ) × ℂ) : ℂ :=
  x.2 ^ (m + 1) + ∑ i, x.1 i * x.2 ^ ((i : ℕ) + 1)

/-- The map that sends the higher coefficients and a root of a monic polynomial to all its
coefficients, the constant term first. -/
def coefficients (x : (Fin m → ℂ) × ℂ) : ℂ × (Fin m → ℂ) := (-monicPart x, x.1)

theorem contDiff_monicPart : ContDiff ℂ ⊤ (monicPart (m := m)) := by
  unfold monicPart
  fun_prop

theorem continuous_coefficients : Continuous (coefficients (m := m)) :=
  contDiff_monicPart.continuous.neg.prodMk continuous_fst

/-- A root is bounded in terms of the coefficients. -/
theorem norm_root_le {R : ℝ} {x : (Fin m → ℂ) × ℂ} (h : ‖coefficients x‖ ≤ R) :
    ‖x.2‖ ≤ 1 + (m + 1) * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h
  have h0 : ‖monicPart x‖ ≤ R := by
    rw [← norm_neg]
    exact (norm_fst_le (coefficients x)).trans h
  have h1 : ∀ i, ‖x.1 i‖ ≤ R := fun i =>
    (norm_le_pi_norm x.1 i).trans ((norm_snd_le (coefficients x)).trans h)
  by_contra hlt
  rw [not_le] at hlt
  have hw : 1 ≤ ‖x.2‖ := by nlinarith
  have hpow : ‖x.2‖ ^ (m + 1) ≤ (m + 1) * R * ‖x.2‖ ^ m := by
    have he : x.2 ^ (m + 1) = monicPart x - ∑ i, x.1 i * x.2 ^ ((i : ℕ) + 1) := by
      rw [monicPart, add_sub_cancel_right]
    rw [← norm_pow, he]
    refine (norm_sub_le _ _).trans ?_
    have hs : ‖∑ i, x.1 i * x.2 ^ ((i : ℕ) + 1)‖ ≤ ∑ _i : Fin m, R * ‖x.2‖ ^ m := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (h1 i) (pow_le_pow_right₀ hw i.isLt) (by positivity) hR
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hm : R ≤ R * ‖x.2‖ ^ m := le_mul_of_one_le_right hR (one_le_pow₀ hw)
    linarith
  rw [pow_succ', mul_le_mul_iff_left₀ (by positivity)] at hpow
  linarith

theorem isClosedMap_coefficients : IsClosedMap (coefficients (m := m)) := by
  refine (isProperMap_iff_isCompact_preimage.2 ⟨continuous_coefficients, fun K hK => ?_⟩).isClosedMap
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_coefficients) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨max C (1 + (m + 1) * C), fun x hx => ?_⟩
  exact max_le_max ((norm_snd_le (coefficients x)).trans (hC _ hx)) (norm_root_le (hC _ hx))

/-- The coefficients of the monic polynomials all of whose roots are simple. -/
def simpleCoefficients (m : ℕ) : Set (ℂ × (Fin m → ℂ)) :=
  {q | ∀ x, coefficients x = q → fderiv ℂ (monicPart (m := m)) x (0, 1) ≠ 0}

/-- Near a simple root the map to the coefficients is a local homeomorphism. -/
theorem isLocalHomeomorphOn_coefficients :
    IsLocalHomeomorphOn (coefficients (m := m)) (coefficients ⁻¹' simpleCoefficients m) := by
  intro x hx
  have hc := hx x rfl
  set g' := fderiv ℂ (monicPart (m := m)) x with hg'
  have hg : HasStrictFDerivAt (monicPart (m := m)) g' x :=
    (contDiff_monicPart.contDiffAt).hasStrictFDerivAt (by simp)
  have hsplit : ∀ (u : Fin m → ℂ) (v : ℂ), g' (u, v) = g' (u, 0) + v * g' (0, 1) := fun u v => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  let e : ((Fin m → ℂ) × ℂ) ≃L[ℂ] (ℂ × (Fin m → ℂ)) :=
    ContinuousLinearEquiv.equivOfInverse ((-g').prod (ContinuousLinearMap.fst ℂ _ _))
      ((ContinuousLinearMap.snd ℂ _ _).prod ((-(g' (0, 1))⁻¹) •
        (ContinuousLinearMap.fst ℂ _ _ + g'.comp ((ContinuousLinearMap.snd ℂ _ _).prod 0))))
      (by
        rintro ⟨u, v⟩
        simp [hsplit u v]
        field_simp
        ring)
      (by
        rintro ⟨s, u⟩
        simp
        rw [hsplit]
        field_simp
        ring)
  have hf : HasStrictFDerivAt (coefficients (m := m)) (e : _ →L[ℂ] _) x :=
    hg.neg.prodMk hasStrictFDerivAt_fst
  exact ⟨_, hf.mem_toOpenPartialHomeomorph_source, hf.toOpenPartialHomeomorph_coe.symm⟩

/-- The root of a monic polynomial lies over only finitely many points. -/
theorem finite_coefficients_fibre (q : ℂ × (Fin m → ℂ)) : (coefficients ⁻¹' {q}).Finite := by
  set P : ℂ[X] := X ^ (m + 1) + (∑ i : Fin m, C (q.2 i) * X ^ ((i : ℕ) + 1) + C q.1) with hP
  have hP0 : P ≠ 0 := by
    refine (monic_X_pow_add ?_).ne_zero
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt
      (by exact_mod_cast Nat.succ_pos m)))
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp [bot_lt_iff_ne_bot])).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.succ_lt_succ i.isLt)
  refine ((finite_setOfPred_isRoot hP0).image fun w => (q.2, w)).subset ?_
  rintro ⟨a, w⟩ rfl
  refine ⟨w, ?_, rfl⟩
  show eval w P = 0
  simp [hP, coefficients, monicPart, eval_finsetSum]

/-- The map to the coefficients covers the polynomials whose roots are all simple. -/
theorem isCoveringMapOn_coefficients :
    IsCoveringMapOn (coefficients (m := m)) (simpleCoefficients m) :=
  isClosedMap_coefficients.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun q _ => finite_coefficients_fibre q) isLocalHomeomorphOn_coefficients

/-! ### Families over a space -/

variable {B : Type*} {p : B → ℂ[X]} {n : ℕ}

/-- Outside the singular set the polynomial is not zero. -/
theorem ne_zero_of_notMem {b : B} (hb : b ∉ singularSet p n) : p b ≠ 0 := fun h => by
  have h1 : {w : ℂ | (p b).eval w = 0}.encard = n := not_not.1 hb
  rw [h] at h1
  simp only [eval_zero, ofPred_true] at h1
  rw [encard_univ] at h1
  simp at h1

/-- Outside the singular set a polynomial of degree at most `n` has `n` roots, all of them
simple. -/
theorem natDegree_eq_and_nodup {b : B} (hb : b ∉ singularSet p n) (hn : (p b).natDegree ≤ n) :
    (p b).natDegree = n ∧ (p b).roots.Nodup := by
  have h1 : {w : ℂ | (p b).eval w = 0}.encard = n := not_not.1 hb
  have h2 : {w : ℂ | (p b).eval w = 0} = ((p b).roots.toFinset : Set ℂ) := by
    ext w
    simp [ne_zero_of_notMem hb]
  rw [h2, encard_coe_eq_coe_finsetCard, Nat.cast_inj] at h1
  have h3 := Multiset.toFinset_card_le (p b).roots
  have h4 := card_roots' (p b)
  refine ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.1 (by omega)⟩

/-- Outside the singular set the derivative does not vanish at a root. -/
theorem eval_derivative_ne_zero {b : B} (hb : b ∉ singularSet p n) (hn : (p b).natDegree ≤ n)
    {w : ℂ} (hw : (p b).eval w = 0) : (derivative (p b)).eval w ≠ 0 := fun h => by
  have h1 := (one_lt_rootMultiplicity_iff_isRoot (ne_zero_of_notMem hb)).2 ⟨hw, h⟩
  rw [← count_roots] at h1
  exact absurd (Multiset.nodup_iff_count_le_one.1 (natDegree_eq_and_nodup hb hn).2 w) (by omega)

/-- The coefficients of the polynomial at `b`, divided by the leading one. -/
def normalized (p : B → ℂ[X]) (m : ℕ) (b : B) : ℂ × (Fin m → ℂ) :=
  ((p b).coeff 0 / (p b).coeff (m + 1), fun i => (p b).coeff (i + 1) / (p b).coeff (m + 1))

/-- The value of a polynomial in terms of its normalized coefficients. -/
theorem eval_eq_monicPart {b : B} (hn : (p b).natDegree ≤ m + 1) (h0 : (p b).coeff (m + 1) ≠ 0)
    (w : ℂ) : (p b).eval w = (p b).coeff (m + 1) *
      (monicPart ((normalized p m b).2, w) + (normalized p m b).1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range]
  simp only [monicPart, normalized, mul_add, Finset.mul_sum, pow_zero, mul_one]
  rw [mul_div_cancel₀ _ h0, add_comm, ← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ h0]

/-- The normalized coefficients are those of the pair of the higher ones and a root. -/
theorem coefficients_eq {b : B} (hn : (p b).natDegree ≤ m + 1) (h0 : (p b).coeff (m + 1) ≠ 0)
    {w : ℂ} (hw : (p b).eval w = 0) :
    coefficients ((normalized p m b).2, w) = normalized p m b := by
  rw [eval_eq_monicPart hn h0, mul_eq_zero, or_iff_right h0] at hw
  exact Prod.ext (neg_eq_of_add_eq_zero_right hw) rfl

/-- A pair with the normalized coefficients consists of the higher ones and a root. -/
theorem eval_eq_zero {b : B} (hn : (p b).natDegree ≤ m + 1) (h0 : (p b).coeff (m + 1) ≠ 0)
    {x : (Fin m → ℂ) × ℂ} (hx : normalized p m b = coefficients x) : (p b).eval x.2 = 0 := by
  rw [eval_eq_monicPart hn h0, hx]
  simp [coefficients]

/-- Outside the singular set the leading coefficient is not zero. -/
theorem coeff_ne_zero {b : B} (hb : b ∉ singularSet p n) (hn : (p b).natDegree ≤ n) :
    (p b).coeff n ≠ 0 := by
  have h := (natDegree_eq_and_nodup hb hn).1
  rw [← h, coeff_natDegree]
  exact leadingCoeff_ne_zero.2 (ne_zero_of_notMem hb)

/-- Outside the singular set the normalized coefficients belong to a polynomial all of whose roots
are simple. -/
theorem normalized_mem {b : B} (hb : b ∉ singularSet p (m + 1)) (hn : (p b).natDegree ≤ m + 1) :
    normalized p m b ∈ simpleCoefficients m := by
  rintro ⟨a, w⟩ hx h
  have h0 := coeff_ne_zero hb hn
  obtain rfl : a = (normalized p m b).2 := congrArg Prod.snd hx
  have hroot : (p b).eval w = 0 := by
    rw [eval_eq_monicPart hn h0, ← hx]
    simp [coefficients]
  refine eval_derivative_ne_zero hb hn hroot ?_
  have h1 : HasDerivAt (fun v : ℂ => ((normalized p m b).2, v)) ((0 : Fin m → ℂ), (1 : ℂ)) w :=
    (hasDerivAt_const w _).prodMk (hasDerivAt_id w)
  have h2 := ((contDiff_monicPart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt w h1)
  rw [h] at h2
  have h3 := (h2.add_const (normalized p m b).1).const_mul ((p b).coeff (m + 1))
  rw [mul_zero] at h3
  refine ((p b).hasDerivAt w).unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_))
  exact eval_eq_monicPart hn h0 v

variable [TopologicalSpace B]

/-- **The root covering is a covering map**: when the coefficients of the polynomials, of degree at
most `n`, depend continuously on the parameter, the pairs of a parameter outside the singular set
and a root form a covering of the complement of the singular set. -/
theorem isCoveringMap_rootCovering (hn : ∀ b, (p b).natDegree ≤ n)
    (hp : ∀ i, Continuous fun b => (p b).coeff i) : IsCoveringMap (rootCovering p n) := by
  obtain _ | m := n
  · have : IsEmpty (rootSpace p 0) := by
      refine ⟨fun x => ?_⟩
      have h : {w : ℂ | (p x.1.1).eval w = 0}.encard = 0 := by
        have := not_not.1 x.2.1
        exact_mod_cast this
      exact (encard_eq_zero.1 h).subset x.2.2
    exact IsCoveringMap.of_isEmpty (rootCovering p 0)
  have hc : ∀ i, Continuous fun b : ↥(singularSet p (m + 1))ᶜ =>
      (p b).coeff i / (p b).coeff (m + 1) := fun i =>
    ((hp i).comp continuous_subtype_val).div ((hp (m + 1)).comp continuous_subtype_val)
      fun b => coeff_ne_zero b.2 (hn b)
  have hq : Continuous fun b : ↥(singularSet p (m + 1))ᶜ => normalized p m b :=
    (hc 0).prodMk (continuous_pi fun i => hc (i + 1))
  have hcov := IsCoveringMap.pullback_fst
    ((isCoveringMapOn_coefficients (m := m)).isCoveringMap_restrictPreimage _)
    (hq.subtype_mk fun b => normalized_mem b.2 (hn b))
  let e : rootSpace p (m + 1) ≃ₜ
      {z : ↥(singularSet p (m + 1))ᶜ × (coefficients ⁻¹' simpleCoefficients m) //
        (⟨normalized p m z.1, normalized_mem z.1.2 (hn z.1)⟩ : ↥(simpleCoefficients m)) =
          (simpleCoefficients m).restrictPreimage coefficients z.2} :=
    { toFun := fun x => ⟨(⟨x.1.1, x.2.1⟩, ⟨((normalized p m x.1.1).2, x.1.2), by
        rw [mem_preimage, coefficients_eq (hn _) (coeff_ne_zero x.2.1 (hn _)) x.2.2]
        exact normalized_mem x.2.1 (hn _)⟩), Subtype.ext
          (coefficients_eq (hn _) (coeff_ne_zero x.2.1 (hn _)) x.2.2).symm⟩
      invFun := fun z => ⟨(z.1.1, z.1.2.1.2), z.1.1.2,
        eval_eq_zero (hn _) (coeff_ne_zero z.1.1.2 (hn _)) (congrArg Subtype.val z.2)⟩
      left_inv := fun x => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
        (congrArg (fun q => q.1.2) z.2) rfl)))
      continuous_toFun := by
        have h1 : Continuous fun x : rootSpace p (m + 1) =>
            (⟨x.1.1, x.2.1⟩ : ↥(singularSet p (m + 1))ᶜ) :=
          (continuous_fst.comp continuous_subtype_val).subtype_mk _
        exact (h1.prodMk (((continuous_snd.comp (hq.comp h1)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _
      continuous_invFun := by fun_prop }
  exact hcov.comp_homeomorph e

end AlgebraicFunction
end Published3
