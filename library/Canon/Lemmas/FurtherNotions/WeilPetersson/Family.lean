/-
The velocity of a family of hyperbolic metrics.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Potential
import Canon.Lemmas.FurtherNotions.WeilPetersson.Sheet
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.FurtherNotions.WeilPetersson
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The velocity of a family of metrics

Let homeomorphisms `f t` of the upper half-plane carry one covering of a surface to the coverings of
a family of metrics.  They carry the deck transformations along.  If the values of `f t` are
differentiable, then their derivative is a deformation with the velocity of the family: it changes
by infinitesimal isometries under the deck transformations, and the lengths of closed geodesics have
the derivatives that it predicts.

## Main results

* `FurtherNotions.WeilPetersson.hasDerivAt_length_of_deformation`: the first variation of the length.
* `FurtherNotions.WeilPetersson.exists_deck_of_family`: the deck transformations of the family.
* `FurtherNotions.WeilPetersson.isVelocity_of_family`: the velocity of a family of metrics.
-/

open UpperHalfPlane Teichmuller Topology
open scoped MatrixGroups ModularForm ComplexConjugate

namespace FurtherNotions.WeilPetersson

variable {S : Type*} [TopologicalSpace S]

/-- The coefficient of a vector field in another coordinate. -/
theorem slash_neg_two_apply (W : ℍ → ℂ) (g : SL(2, ℝ)) (z : ℍ) :
    (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z = W (g • z) * ((g 1 0 : ℂ) * z + g 1 1) ^ 2 := by
  rw [slash_coe_apply, neg_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
  rfl

/-- A moving point in another coordinate. -/
theorem hasDerivAt_sl2_inv_smul {g : SL(2, ℝ)} {c : ℝ → ℍ} {W : ℍ → ℂ} {z : ℍ} (h0 : c 0 = g • z)
    (h : HasDerivAt (fun t => (c t : ℂ)) (W (c 0)) 0) :
    HasDerivAt (fun t => ((g⁻¹ • c t : ℍ) : ℂ)) ((W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z) 0 := by
  refine (hasDerivAt_sl2_smul g⁻¹ c _ _ h).congr_deriv ?_
  have h1 := sl2_denom_inv g z
  rw [slash_neg_two_apply, h0, div_eq_iff (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one h1))]
  generalize ((g⁻¹ 1 0 : ℝ) : ℂ) * _ + _ = D at h1 ⊢
  linear_combination (-W (g • z) * (D * (g 1 0 * z + g 1 1) + 1)) * h1

/-- **The first variation of the length of a closed geodesic.**  Let maps `f t` of the half-plane
carry a hyperbolic transformation to transformations `γ t`, and let `W` be their velocity at
`t = 0`.  Then the translation length of `γ t` changes at the rate that `IsVelocity` asks for. -/
theorem hasDerivAt_length_of_deformation {f : ℝ → ℍ → ℍ} {γ : ℝ → SL(2, ℝ)} {W : ℍ → ℂ}
    {g : SL(2, ℝ)} {L : ℝ} (hL : 0 < L) (hf0 : ∀ z, f 0 z = z)
    (hf : ∀ t z, f t (γ 0 • z) = γ t • f t z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0)
    (hγ : ∀ i j, DifferentiableAt ℝ (fun t => γ t i j) 0)
    (h0 : γ 0 = g * dil (L / 2) * g⁻¹) :
    HasDerivAt (fun t => 2 * Real.arcosh (max 1 (|γ t 0 0 + γ t 1 1| / 2)))
      (alongGeodesic W g ⟨Real.exp L, Real.exp_pos L⟩ - alongGeodesic W g ⟨1, one_pos⟩) 0 := by
  set N : ℝ → SL(2, ℝ) := fun t => g⁻¹ * γ t * g with hN
  have hN0 : N 0 = dil (L / 2) := by simp [hN, h0, mul_assoc]
  have htr : ∀ t, γ t 0 0 + γ t 1 1 = N t 0 0 + N t 1 1 := fun t => by
    have := Matrix.trace_mul_comm ((g⁻¹ * γ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) g
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc g⁻¹,
      ← mul_assoc g, mul_inv_cancel, one_mul, Matrix.trace_fin_two, Matrix.trace_fin_two] at this
    rw [← this, ← mul_assoc]
  have hNd : ∀ i j, ∃ d, HasDerivAt (fun t => N t i j) d 0 := fun i j => by
    refine ⟨_, DifferentiableAt.hasDerivAt ?_⟩
    simp only [hN, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fun_prop
  choose d hd using hNd
  have hI : ∀ t, g⁻¹ • f t (γ 0 • g • I) = N t • g⁻¹ • f t (g • I) := fun t => by
    rw [hf, hN, mul_smul, mul_smul, smul_inv_smul]
  have hlam : γ 0 • g • I = g • (⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • I := by
    rw [h0, mul_smul, mul_smul, inv_smul_smul]
    congr 1
    ext
    rw [dil_smul_coe]
    simp [mul_div_cancel₀]
  have ha := hasDerivAt_sl2_inv_smul (g := g) (W := W) (c := fun t => f t (g • I)) (z := I)
    (hf0 _) (by simpa [hf0] using hW (g • I))
  have hb := hasDerivAt_sl2_inv_smul (g := g) (W := W) (c := fun t => f t (γ 0 • g • I))
    ((hf0 _).trans hlam) (by simpa [hf0] using hW (γ 0 • g • I))
  set A := (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) I with hA
  set B := (W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ))
    ((⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • I) with hB
  set x := Real.exp (L / 2) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hxL : Real.exp L = x ^ 2 := by rw [hx, ← Real.exp_nat_mul]; ring_nf
  have hxi : Real.exp (-(L / 2)) = x⁻¹ := Real.exp_neg _
  have e00 : N 0 0 0 = x := by rw [hN0, dil_apply]; rfl
  have e01 : N 0 0 1 = 0 := by rw [hN0, dil_apply]; rfl
  have e10 : N 0 1 0 = 0 := by rw [hN0, dil_apply]; rfl
  have e11 : N 0 1 1 = x⁻¹ := by rw [hN0, dil_apply]; exact hxi
  have hdet : d 0 0 * x⁻¹ + x * d 1 1 = 0 := by
    have h1 := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
    have h2 := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => sl2_det (N t)))
    simpa [e00, e01, e10, e11] using h2
  have hmob : B.im * x⁻¹ + x ^ 2 * d 1 1 = d 0 0 + x * A.im := by
    have hc := fun i j => (hd i j).ofReal_comp
    have h1 := hb.mul (((hc 1 0).mul ha).add (hc 1 1))
    have h2 := ((hc 0 0).mul ha).add (hc 0 1)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
      have := sl2_denom_ne_zero (N t) (g⁻¹ • f t (g • I))
      simp only [Pi.mul_apply, Pi.add_apply, hI, sl2_smul_coe (N t)]
      rw [div_mul_cancel₀ _ this]))
    have h4 := congrArg Complex.im h3
    simp only [Pi.add_apply, Pi.mul_apply, hf0, hlam, inv_smul_smul, e00, e10, e11,
      coe_pos_real_smul, coe_I, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul] at h4
    rw [← hxL]
    linarith
  have hsum : HasDerivAt (fun t => (N t 0 0 + N t 1 1) / 2) ((d 0 0 + d 1 1) / 2) 0 :=
    ((hd 0 0).add (hd 1 1)).div_const 2
  have hx1 : 1 < x := Real.one_lt_exp_iff.2 (by linarith)
  have hgt : 1 < (N 0 0 0 + N 0 1 1) / 2 := by
    rw [e00, e11, lt_div_iff₀ two_pos]
    have : 0 < (x - 1) ^ 2 / x := by have := sub_pos.2 hx1; positivity
    field_simp at this ⊢
    nlinarith
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * Real.arcosh (max 1 (|γ t 0 0 + γ t 1 1| / 2)) =
      2 * Real.arcosh ((N t 0 0 + N t 1 1) / 2) := by
    filter_upwards [hsum.continuousAt.eventually_const_lt hgt] with t ht
    rw [htr, abs_of_pos (by linarith), max_eq_right ht.le]
  have h5 : HasDerivAt (fun t => 2 * Real.arcosh ((N t 0 0 + N t 1 1) / 2))
      (2 * ((√(((N 0 0 0 + N 0 1 1) / 2) ^ 2 - 1))⁻¹ * ((d 0 0 + d 1 1) / 2))) 0 :=
    (HasDerivAt.comp (h₂ := Real.arcosh) (0 : ℝ) (Real.hasDerivAt_arcosh hgt) hsum).const_mul 2
  refine (h5.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : √(((N 0 0 0 + N 0 1 1) / 2) ^ 2 - 1) = (x - x⁻¹) / 2 := by
    rw [e00, e11, show ((x + x⁻¹) / 2) ^ 2 - 1 = ((x - x⁻¹) / 2) ^ 2 by field_simp; ring,
      Real.sqrt_sq]
    have := inv_lt_one_of_one_lt₀ hx1
    linarith
  have hx2 : x - x⁻¹ ≠ 0 := by
    have := inv_lt_one_of_one_lt₀ hx1
    linarith
  have hdd : d 1 1 = -(d 0 0 / x ^ 2) := by
    field_simp at hdet ⊢
    linarith
  have hB' : B.im = x * (2 * d 0 0 + x * A.im) := by
    rw [hdd] at hmob
    field_simp at hmob
    linarith
  have hone : (⟨1, one_pos⟩ : {r : ℝ // 0 < r}) • I = I := one_smul _ _
  rw [hsq, alongGeodesic, alongGeodesic, ← hB, hone, ← hA, hB', hdd]
  simp only [hxL]
  have hx3 : x ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- A matrix that moves a vertical half-line along itself. -/
theorem smul_eq_dil_smul {N : SL(2, ℝ)} {L : ℝ} (hL : 0 < L)
    (h : ∀ s : ℝ, N • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I =
      (⟨Real.exp (L * (s + 1)), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I) (w : ℍ) :
    N • w = dil (L / 2) • w := by
  have h1 (s : ℝ) : N 0 1 = -(Real.exp (L * (s + 1)) * Real.exp (L * s)) * N 1 0 ∧
      N 0 0 * Real.exp (L * s) = Real.exp (L * (s + 1)) * N 1 1 := by
    have h2 := congrArg UpperHalfPlane.coe (h s)
    rw [sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero _ _)] at h2
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp [-Complex.ofReal_exp] at hr hi
    exact ⟨by linarith, by linarith⟩
  have h2 := h1 0
  have h3 := h1 1
  simp only [mul_zero, zero_add, mul_one, Real.exp_zero] at h2 h3
  have hx : 1 < Real.exp L := Real.one_lt_exp_iff.2 hL
  have hx2 : Real.exp (L * (1 + 1)) = Real.exp L ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [hx2] at h3
  have h10 : N 1 0 = 0 := by
    have h4 : Real.exp L * (Real.exp L ^ 2 - 1) * N 1 0 = 0 := by linarith [h2.1, h3.1]
    refine (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (Real.exp_ne_zero _) ?_)
    nlinarith
  have h01 : N 0 1 = 0 := by rw [h2.1, h10, mul_zero]
  have hdet := sl2_det N
  rw [h10, mul_zero, sub_zero] at hdet
  have h11 : (N 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul_eq_one hdet
  refine UpperHalfPlane.ext ?_
  rw [sl2_smul_coe, dil_smul_coe, h10, h01, h2.2]
  simp [mul_div_cancel₀]
  field_simp

/-- A geodesic of the half-plane is continuous. -/
theorem continuous_smul_exp_smul_I (g : SL(2, ℝ)) (L : ℝ) : Continuous fun s : ℝ =>
    g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I :=
  (continuous_const_smul g).comp (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (by
    simp only [Function.comp_def, coe_pos_real_smul, coe_I]
    fun_prop))

/-- **The deck transformation of a closed geodesic**: the translation along it by its length. -/
theorem mul_dil_mul_inv_mem_deckGroup {p : ℍ → S} (hp : IsFiniteAreaUniformization p)
    {c : C(Circle, S)} {g : SL(2, ℝ)} {L : ℝ} (hL : 0 < L)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) :
    g * dil (L / 2) * g⁻¹ ∈ deckGroup p := by
  have hu := isUniformization_deckGroup hp.1.choose_spec
  let l : C(ℝ, ℍ) := ⟨_, continuous_smul_exp_smul_I g L⟩
  obtain ⟨M, hM, hMl⟩ := (hu.2.2.2 (l 0) (l 1)).1
    ((hc 0).symm.trans ((congrArg c (by simp)).trans (hc 1)))
  have hstep := hu.lift_add_one (l := l) (fun s => (hc s).symm) hM hMl
  have hdil := smul_eq_dil_smul (N := g⁻¹ * M * g) hL fun s => by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
    exact (hstep s).symm
  intro w
  rw [mul_smul, mul_smul, ← hdil, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul, hM]

/-- A square root of a differentiable function is differentiable where it does not vanish, if it
does not jump to the other root. -/
theorem differentiableAt_of_sq {j : ℝ → ℂ} (h : DifferentiableAt ℝ (fun t => j t ^ 2) 0)
    (h0 : j 0 ≠ 0) (hre : ∀ t, 0 ≤ (j t / j 0).re) : DifferentiableAt ℝ j 0 := by
  have h1 : DifferentiableAt ℝ (fun t => (j t / j 0) ^ 2) 0 := by
    simp only [div_pow]
    exact h.div_const _
  have hs : (j 0 / j 0) ^ 2 ∈ Complex.slitPlane := by simp [h0]
  have h2 : DifferentiableAt ℝ (fun t => j 0 * ((j t / j 0) ^ 2) ^ (2⁻¹ : ℂ)) 0 :=
    (DifferentiableAt.comp (g := fun z : ℂ => z ^ (2⁻¹ : ℂ)) (0 : ℝ)
      ((differentiableAt_id.cpow_const hs).restrictScalars ℝ) h1).const_mul _
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hs)] with t ht
  have hpos : 0 < (j t / j 0).re := by
    refine (hre t).lt_of_ne fun e => ?_
    have h3 : (j t / j 0) ^ 2 = -((j t / j 0).im ^ 2 : ℝ) := by
      rw [← Complex.re_add_im (j t / j 0), ← e]
      push_cast
      simp [mul_pow]
    rw [h3, ← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane] at ht
    nlinarith [sq_nonneg (j t / j 0).im]
  rw [Complex.sq_cpow_two_inv hpos, mul_div_cancel₀ _ h0]

/-- The coefficients of a differentiable real combination of a moving point and `1`. -/
theorem differentiableAt_coeff {r s : ℝ → ℝ} {a : ℝ → ℍ}
    (ha : DifferentiableAt ℝ (fun t => (a t : ℂ)) 0)
    (h : DifferentiableAt ℝ (fun t => (r t : ℂ) * a t + s t) 0) :
    DifferentiableAt ℝ r 0 ∧ DifferentiableAt ℝ s 0 := by
  have hr : DifferentiableAt ℝ r 0 := by
    refine ((Complex.imCLM.differentiableAt.comp (0 : ℝ) h).div
      (Complex.imCLM.differentiableAt.comp (0 : ℝ) ha) (a 0).im_ne_zero).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
    simp [(a t).im_ne_zero]
  refine ⟨hr, ((Complex.reCLM.differentiableAt.comp (0 : ℝ) h).sub
    (hr.mul (Complex.reCLM.differentiableAt.comp (0 : ℝ) ha))).congr_of_eventuallyEq
      (.of_forall fun t => ?_)⟩
  simp

/-- No point of the half-plane is conjugate to another. -/
theorem sub_conj_ne_zero (a b : ℍ) : (b : ℂ) - conj (a : ℂ) ≠ 0 := fun e => by
  have := congrArg Complex.im e
  simp at this
  linarith [a.im_pos, b.im_pos]

/-- The square of the denominator of a Möbius map, from its values at two points. -/
theorem denom_sq_eq (M : SL(2, ℝ)) {a b : ℍ} (h : a ≠ b) :
    ((M 1 0 : ℂ) * a + M 1 1) ^ 2 =
      (b - a) * (a - conj (a : ℂ)) * ((M • b : ℍ) - conj ((M • a : ℍ) : ℂ)) /
        (((M • b : ℍ) - (M • a : ℍ)) * ((M • a : ℍ) - conj ((M • a : ℍ) : ℂ)) *
          (b - conj (a : ℂ))) := by
  have ha : ((M • a : ℍ) : ℂ) * (M 1 0 * a + M 1 1) = M 0 0 * a + M 0 1 := coe_smul_mul_denom M a
  have hb : ((M • b : ℍ) : ℂ) * (M 1 0 * b + M 1 1) = M 0 0 * b + M 0 1 := coe_smul_mul_denom M b
  have hac := congrArg conj ha
  have hdet := complex_det_eq_one M
  have h1 : ((M • b : ℍ) : ℂ) - (M • a : ℍ) ≠ 0 :=
    sub_ne_zero.2 fun e => h (smul_left_cancel M (UpperHalfPlane.ext e)).symm
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1 (sub_conj_ne_zero _ _)) (sub_conj_ne_zero _ _))]
  simp only [map_mul, map_add, Complex.conj_ofReal] at hac
  generalize ((M • a : ℍ) : ℂ) = A at *
  generalize ((M • b : ℍ) : ℂ) = B at *
  generalize conj A = A' at *
  generalize conj (a : ℂ) = a' at *
  have r1 : (B - A) * (M 1 0 * b + M 1 1) * (M 1 0 * a + M 1 1) = b - a := by
    linear_combination (M 1 0 * a + M 1 1 : ℂ) * hb - (M 1 0 * b + M 1 1 : ℂ) * ha + (b - a) * hdet
  have r2 : (B - A') * (M 1 0 * b + M 1 1) * (M 1 0 * a' + M 1 1) = b - a' := by
    linear_combination (M 1 0 * a' + M 1 1 : ℂ) * hb - (M 1 0 * b + M 1 1 : ℂ) * hac +
      (b - a') * hdet
  have r3 : (A - A') * (M 1 0 * a + M 1 1) * (M 1 0 * a' + M 1 1) = a - a' := by
    linear_combination (M 1 0 * a' + M 1 1 : ℂ) * ha - (M 1 0 * a + M 1 1 : ℂ) * hac +
      (a - a') * hdet
  rw [← r1, ← r2, ← r3]
  ring

/-- Homeomorphisms of the half-plane that carry one covering to others carry the deck
transformations along, differentiably if their values are differentiable. -/
theorem exists_deck_of_family {q : ℝ → ℍ → S} (hq : ∀ t, IsFiniteAreaUniformization (q t))
    {f : ℝ → ℍ ≃ₜ ℍ} {W : ℍ → ℂ} (hf0 : ∀ z, f 0 z = z) (hqf : ∀ t z, q t (f t z) = q 0 z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0) {γ : SL(2, ℝ)}
    (hγ : γ ∈ deckGroup (q 0)) : ∃ δ : ℝ → SL(2, ℝ), δ 0 = γ ∧
      (∀ i j, DifferentiableAt ℝ (fun t => δ t i j) 0) ∧ ∀ t z, f t (γ • z) = δ t • f t z := by
  set d : SL(2, ℝ) → ℍ → ℂ := fun M z => M 1 0 * z + M 1 1 with hd
  have h (t : ℝ) : ∃ δ : SL(2, ℝ), (∀ z, f t (γ • z) = δ • f t z) ∧
      0 ≤ (d δ (f t I) / d γ I).re := by
    have hu := isUniformization_deckGroup (hq t).1.choose_spec
    have cov := isCoveringMap_of_orbits _ (q t) hu.2.1 hu.2.2.1 hu.2.2.2
    obtain ⟨δ, hδ, h1⟩ := (hu.2.2.2 (f t I) (f t (γ • I))).1 (by rw [hqf, hqf, hγ])
    have h2 (z : ℍ) : f t (γ • z) = δ • f t z := congrFun (cov.eq_of_comp_eq
      (g₁ := fun z => f t (γ • z)) (g₂ := fun z => δ • f t z)
      ((f t).continuous.comp (continuous_const_smul γ))
      ((continuous_const_smul δ).comp (f t).continuous)
      (funext fun z => by simp only [Function.comp_apply]; rw [hδ, hqf, hqf, hγ]) I h1.symm) z
    rcases le_total 0 (d δ (f t I) / d γ I).re with h3 | h3
    · exact ⟨δ, h2, h3⟩
    · refine ⟨-δ, fun z => (h2 z).trans (neg_smul_eq _ _).symm, ?_⟩
      have e : d (-δ) (f t I) = -d δ (f t I) := by
        simp [hd]
        ring
      rw [e, neg_div, Complex.neg_re]
      linarith
  choose δ hδ hre using h
  have hne (M : SL(2, ℝ)) (z : ℍ) : d M z ≠ 0 := sl2_denom_ne_zero M z
  have hδ0 : δ 0 = γ := by
    have h1 := sl2_eq_one_or_neg_one_of_eventually_fix (γ⁻¹ * δ 0) I (.of_forall fun z => by
      rw [mul_smul, inv_smul_eq_iff, ← hf0 (γ • z), hδ, hf0])
    rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, mul_one, mul_neg_one] at h1
    refine h1.resolve_right fun e => ?_
    have h2 := hre 0
    have e' : d (δ 0) (f 0 I) = -d γ I := by
      rw [hf0, e]
      simp [hd]
      ring
    rw [e', neg_div, div_self (hne _ _)] at h2
    norm_num at h2
  refine ⟨δ, hδ0, ?_, hδ⟩
  set w : ℍ := (⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • I with hw
  have hwI : I ≠ w := fun e => by
    have := congrArg UpperHalfPlane.im e
    rw [hw, UpperHalfPlane.pos_real_im] at this
    norm_num at this
  have ha := fun z => (hW z).differentiableAt
  have hc := fun z => Complex.conjCLE.differentiableAt.comp (0 : ℝ) (ha z)
  have hj : DifferentiableAt ℝ (fun t => d (δ t) (f t I)) 0 := by
    refine differentiableAt_of_sq ?_ (hne _ _) fun t => by
      rw [hδ0, hf0]
      exact hre t
    simp only [hd, fun t => denom_sq_eq (δ t) ((f t).injective.ne hwI), ← hδ]
    refine ((((ha w).sub (ha I)).mul ((ha I).sub (hc I))).mul ((ha (γ • w)).sub (hc (γ • I)))).div
      ((((ha (γ • w)).sub (ha (γ • I))).mul ((ha (γ • I)).sub (hc (γ • I)))).mul
        ((ha w).sub (hc I))) ?_
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.2 fun e => ?_) (sub_conj_ne_zero _ _))
      (sub_conj_ne_zero _ _)
    exact hwI (smul_left_cancel γ ((f 0).injective (UpperHalfPlane.ext e))).symm
  have h1 := differentiableAt_coeff (ha I) hj
  have h2 := differentiableAt_coeff (r := fun t => δ t 0 0) (s := fun t => δ t 0 1) (ha I)
    (((ha (γ • I)).mul hj).congr_of_eventuallyEq (.of_forall fun t => by
      simp only [Pi.mul_apply, hδ]
      exact (coe_smul_mul_denom (δ t) (f t I)).symm))
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h2.1, h2.2, h1.1, h1.2]

/-- The derivative of a family of conjugates: the velocity of maps that carry the deck
transformations along changes by infinitesimal isometries. -/
theorem exists_killing_of_family {f : ℝ → ℍ → ℍ} {W : ℍ → ℂ} (hf0 : ∀ z, f 0 z = z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0) {δ : ℝ → SL(2, ℝ)}
    (hδ : ∀ i j, DifferentiableAt ℝ (fun t => δ t i j) 0)
    (hf : ∀ t z, f t (δ 0 • z) = δ t • f t z) :
    ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] (δ 0 : GL (Fin 2) ℝ)) z - W z = a * (z : ℂ) ^ 2 + b * z + c := by
  have h := fun i j => (hδ i j).hasDerivAt
  set d : Fin 2 → Fin 2 → ℝ := fun i j => deriv (fun t => δ t i j) 0
  refine ⟨d 0 0 * δ 0 1 0 - δ 0 0 0 * d 1 0, d 0 0 * δ 0 1 1 + d 0 1 * δ 0 1 0 - δ 0 0 0 * d 1 1 -
    δ 0 0 1 * d 1 0, d 0 1 * δ 0 1 1 - δ 0 0 1 * d 1 1, fun z => ?_⟩
  have hc := fun i j => (h i j).ofReal_comp
  have h1 := (hW (δ 0 • z)).mul (((hc 1 0).mul (hW z)).add (hc 1 1))
  have h2 := ((hc 0 0).mul (hW z)).add (hc 0 1)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    have := sl2_denom_ne_zero (δ t) (f t z)
    simp only [Pi.mul_apply, Pi.add_apply, hf, sl2_smul_coe (δ t)]
    rw [div_mul_cancel₀ _ this]))
  simp only [Pi.add_apply, Pi.mul_apply, hf0] at h3
  have h4 : ((δ 0 • z : ℍ) : ℂ) * (δ 0 1 0 * z + δ 0 1 1) = δ 0 0 0 * z + δ 0 0 1 :=
    coe_smul_mul_denom (δ 0) z
  rw [slash_neg_two_apply]
  push_cast
  linear_combination (δ 0 1 0 * z + δ 0 1 1 : ℂ) * h3 -
    (d 1 0 * z + δ 0 1 0 * W z + d 1 1 : ℂ) * h4 + W z * complex_det_eq_one (δ 0)

/-- **The velocity of a family of metrics**: let `f t` be homeomorphisms of the half-plane that
carry the covering `q 0` to coverings `q t`, and the deck transformations along differentiably.
Then the derivative of `f t` at `t = 0` is a deformation with the velocity of the family. -/
theorem isVelocity_of_family [T2Space S] {q : ℝ → ℍ → S}
    (hq : ∀ t, IsFiniteAreaUniformization (q t)) {f : ℝ → ℍ ≃ₜ ℍ} {W : ℍ → ℂ}
    (hf0 : ∀ z, f 0 z = z) (hqf : ∀ t z, q t (f t z) = q 0 z)
    (hf : ∀ γ ∈ deckGroup (q 0), ∃ δ : ℝ → SL(2, ℝ), δ 0 = γ ∧
      (∀ i j, DifferentiableAt ℝ (fun t => δ t i j) 0) ∧ ∀ t z, f t (γ • z) = δ t • f t z)
    (hW : ∀ z, HasDerivAt (fun t => (f t z : ℂ)) (W z) 0)
    (hWc : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im})
    (hWb : ∃ C : ℝ, ∀ z : ℍ, ‖beltrami W z‖ ≤ C ∧ ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2)) :
    IsVelocity (fun t => FiniteAreaSpace.mk (q t) (hq t)) 0 1 (q 0) W := by
  refine ⟨⟨hq 0, rfl⟩, hWc, hWb, fun γ hγ => ?_, fun c g L hL hc => ?_⟩
  · obtain ⟨δ, rfl, hδ, h⟩ := hf γ hγ
    exact exists_killing_of_family hf0 hW hδ h
  have hγ := mul_dil_mul_inv_mem_deckGroup (hq 0) hL hc
  obtain ⟨δ, hδ0, hδ, h⟩ := hf _ hγ
  let l : C(ℝ, ℍ) := ⟨_, continuous_smul_exp_smul_I g L⟩
  refine (hasDerivAt_length_of_deformation (f := fun t => f t) hL hf0
    (fun t z => by rw [hδ0]; exact h t z) hW hδ hδ0).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [zero_add, smul_eq_mul, mul_one]
  refine FiniteAreaSpace.lengthFunction_mk (isUniformization_deckGroup (hq t).1.choose_spec) (hq t)
    (l := (f t : C(ℍ, ℍ)).comp l) (fun s => (hqf t _).trans (hc s).symm) (M := δ t) (fun z => ?_) ?_
  · obtain ⟨w, rfl⟩ := (f t).surjective z
    rw [← h, hqf, hqf, hγ]
  · have e : (g * dil (L / 2) * g⁻¹) • l 0 = l 1 := by
      rw [mul_smul, mul_smul]
      refine congrArg (g • ·) ?_
      simp only [l, ContinuousMap.coe_mk, inv_smul_smul]
      ext
      rw [dil_smul_coe]
      simp [mul_div_cancel₀]
    exact (h t _).symm.trans (congrArg (f t) e)

end FurtherNotions.WeilPetersson
