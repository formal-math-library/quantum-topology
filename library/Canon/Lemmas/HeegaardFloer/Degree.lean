/-
The winding of a function along the unit circle counts its transverse zeros with signs.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Winding and transverse zeros

Let `g` be a continuous complex function on the closed unit disc with finitely many zeros, all in
the open disc, at each of which `g` is real differentiable with an invertible derivative.  Then
the number of turns of `g` along the unit circle is the number of zeros at which the derivative
preserves the orientation minus the number of those at which it reverses it
(`HeegaardFloer.ModelDisk.hasWinding_sum_of_transverse`).

The zeros are removed one at a time: if `L` is the derivative of `g` at the zero `a`, the
quotient of `g` by `z ↦ L (z - a)` extends continuously by the value `1` at `a`, it has the
other zeros of `g` with derivatives that are complex multiples of those of `g`, and
`z ↦ L (z - a)` winds once in the direction given by the sign of the determinant of `L`.
-/

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

open Set Metric Complex

open scoped Real ComplexConjugate

/-! ### Some windings -/

/-- A non-zero constant does not wind. -/
theorem hasWinding_const {c : ℂ} (hc : c ≠ 0) : HasWinding (fun _ => c) 0 :=
  hasWinding_zero_of_forall_ne_zero continuousOn_const fun _ _ => hc

/-- A function with positive real part on the unit circle does not wind. -/
theorem hasWinding_of_re_pos {u : ℂ → ℂ} (hc : ContinuousOn u (sphere 0 1))
    (hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < (u z).re) : HasWinding u 0 := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have huc : Continuous fun t : ℝ => u (Complex.exp (t * I)) :=
    hc.comp_continuous (by fun_prop) hmem
  have hslit : ∀ t : ℝ, u (Complex.exp (t * I)) ∈ slitPlane := fun t =>
    Complex.mem_slitPlane_iff.2 (Or.inl (hre _ (Complex.norm_exp_ofReal_mul_I t)))
  have hargc : Continuous fun t : ℝ => arg (u (Complex.exp (t * I))) :=
    continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t : ℝ => u (Complex.exp (t * I)))
        (Complex.continuousAt_arg (hslit t)) huc.continuousAt
  refine ⟨fun t => arg (u (Complex.exp (t * I))), fun t => arg (u (Complex.exp (t * I))),
    hargc.continuousOn, hargc.continuousOn,
    fun t _ => exp_arg_mul_I (slitPlane_ne_zero (hslit t)),
    fun t _ => exp_arg_mul_I (slitPlane_ne_zero (hslit t)), ?_⟩
  simp only [exp_three_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I]
  push_cast
  ring

/-- The complex conjugate of a function winds the other way. -/
theorem HasWinding.conj {g : ℂ → ℂ} {n : ℤ} (hg : HasWinding g n) :
    HasWinding (fun z => conj (g z)) (-n) := by
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := hg
  refine ⟨fun t => -ϑ₁ t, fun t => -ϑ₂ t, c₁.neg, c₂.neg, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h := congrArg conj (h₁ t ht)
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_div₀, conj_ofReal] at h
    rw [RCLike.norm_conj]
    push_cast
    rw [neg_mul, ← mul_neg]
    exact h
  · have h := congrArg conj (h₂ t ht)
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_div₀, conj_ofReal] at h
    rw [RCLike.norm_conj]
    push_cast
    rw [neg_mul, ← mul_neg]
    exact h
  · push_cast
    linarith

/-- The function `z - a` with `|a| < 1` winds once. -/
theorem hasWinding_sub_const {a : ℂ} (ha : ‖a‖ < 1) : HasWinding (fun z => z - a) 1 := by
  have h0 : HasWinding (fun z : ℂ => 1 - conj a * z) 0 := by
    refine hasWinding_of_re_pos
      (by fun_prop : Continuous fun z : ℂ => 1 - conj a * z).continuousOn fun z hz => ?_
    have h1 : ‖conj a * z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj, hz, mul_one]
      exact ha
    have h2 := (abs_re_le_norm (conj a * z)).trans_lt h1
    rw [sub_re, one_re]
    linarith [(abs_lt.1 h2).2]
  have h := ((hasWinding_blaschke ha).mul h0).congr (h := fun z => z - a) fun z hz => by
    rw [blaschke, div_mul_cancel₀ _ (one_sub_conj_mul_ne_zero ha hz.le)]
  simpa using h

/-! ### Real linear maps of the plane -/

/-- The complex linear part `α` of a real linear map `v ↦ α v + β conj v` of the plane. -/
def clmHol (L : ℂ →L[ℝ] ℂ) : ℂ :=
  (L 1 - I * L I) / 2

/-- The conjugate linear part `β` of a real linear map `v ↦ α v + β conj v` of the plane. -/
def clmAnti (L : ℂ →L[ℝ] ℂ) : ℂ :=
  (L 1 + I * L I) / 2

/-- A real linear map `L` of the plane is the map `v ↦ clmHol L * v + clmAnti L * conj v`. -/
theorem clm_apply (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L v = clmHol L * v + clmAnti L * conj v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hL : L v = (v.re : ℝ) • L 1 + (v.im : ℝ) • L I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have h1 : v + conj v = 2 * (v.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have h2 : v - conj v = 2 * (v.im : ℂ) * I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  rw [hL, clmHol, clmAnti]
  simp only [Complex.real_smul]
  linear_combination (-(L 1) / 2) * h1 + (I * L I / 2) * h2 + (v.im * L I) * I_mul_I

/-- The determinant of the real linear map `v ↦ α v + β conj v` is `|α|² - |β|²`. -/
theorem clm_det (L : ℂ →L[ℝ] ℂ) : L.det = normSq (clmHol L) - normSq (clmAnti L) := by
  have h := LinearMap.det_toMatrix Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ)
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [clmHol, clmAnti, normSq_apply]
  ring

/-- A real linear map of the plane expands every vector at least by the factor
`| |α| - |β| |`. -/
theorem clm_norm_ge (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    |‖clmHol L‖ - ‖clmAnti L‖| * ‖v‖ ≤ ‖L v‖ := by
  have h := abs_norm_sub_norm_le (clmHol L * v) (-(clmAnti L * conj v))
  rw [sub_neg_eq_add, ← clm_apply, norm_neg, norm_mul, norm_mul, RCLike.norm_conj,
    ← sub_mul, abs_mul, abs_norm] at h
  exact h

/-- The parts of a real linear map with determinant other than zero have different moduli. -/
theorem clm_abs_pos {L : ℂ →L[ℝ] ℂ} (hdet : L.det ≠ 0) :
    0 < |‖clmHol L‖ - ‖clmAnti L‖| := by
  rw [abs_pos, sub_ne_zero]
  intro h
  apply hdet
  rw [clm_det, normSq_eq_norm_sq, normSq_eq_norm_sq, h, sub_self]

/-- A real linear map of the plane with nonzero determinant does not vanish at a nonzero vector. -/
theorem clm_apply_ne_zero {L : ℂ →L[ℝ] ℂ} (hdet : L.det ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    L v ≠ 0 := by
  intro h
  have h1 := clm_norm_ge L v
  rw [h, norm_zero] at h1
  have h2 := mul_pos (clm_abs_pos hdet) (norm_pos_iff.2 hv)
  linarith

/-- The determinant of a complex multiple of a real linear map of the plane. -/
theorem clm_det_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) : (c • L).det = normSq c * L.det := by
  have h1 : clmHol (c • L) = c * clmHol L := by
    simp only [clmHol, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : clmAnti (c • L) = c * clmAnti L := by
    simp only [clmAnti, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [clm_det, clm_det, h1, h2, map_mul, map_mul]
  ring

/-- For a real linear map `L` of the plane with determinant other than zero and `|a| < 1`, the
function `z ↦ L (z - a)` winds once along the unit circle, in the positive sense when the
determinant is positive and in the negative sense when it is negative. -/
theorem hasWinding_clm_sub {L : ℂ →L[ℝ] ℂ} {a : ℂ} (ha : ‖a‖ < 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hdet : 0 < ε * L.det) : HasWinding (fun z => L (z - a)) ε := by
  have hne : ∀ z : ℂ, ‖z‖ = 1 → z - a ≠ 0 := fun z hz h => by
    rw [sub_eq_zero.1 h] at hz
    linarith
  have hcne : ∀ z : ℂ, ‖z‖ = 1 → conj (z - a) ≠ 0 := fun z hz h =>
    hne z hz ((map_eq_zero _).1 h)
  have hconjc : Continuous fun z : ℂ => conj (z - a) :=
    Complex.continuous_conj.comp (continuous_id.sub continuous_const)
  rw [clm_det, normSq_eq_norm_sq, normSq_eq_norm_sq] at hdet
  rcases hε with rfl | rfl
  · -- the complex linear part dominates
    have hαβ : ‖clmAnti L‖ < ‖clmHol L‖ := by
      have h : ‖clmAnti L‖ ^ 2 < ‖clmHol L‖ ^ 2 := by
        simp only [Int.cast_one, one_mul] at hdet
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    have hα0 : clmHol L ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
    have hu : HasWinding
        (fun z : ℂ => 1 + clmAnti L / clmHol L * (conj (z - a) / (z - a))) 0 := by
      refine hasWinding_of_re_pos (continuousOn_const.add (continuousOn_const.mul
        (hconjc.continuousOn.div (continuous_id.sub continuous_const).continuousOn
          fun z hz => hne z (by simpa using hz)))) fun z hz => ?_
      have h1 : ‖clmAnti L / clmHol L * (conj (z - a) / (z - a))‖ < 1 := by
        rw [norm_mul, norm_div, norm_div, RCLike.norm_conj,
          div_self (norm_ne_zero_iff.2 (hne z hz)), mul_one,
          div_lt_one (norm_pos_iff.2 hα0)]
        exact hαβ
      have h2 := (abs_re_le_norm _).trans_lt h1
      rw [add_re, one_re]
      linarith [(abs_lt.1 h2).1]
    have h := (((hasWinding_const hα0).mul (hasWinding_sub_const ha)).mul hu).congr
      (h := fun z => L (z - a)) fun z hz => by
        have := hne z hz
        rw [clm_apply]
        field_simp
    simpa using h
  · -- the conjugate linear part dominates
    have hαβ : ‖clmHol L‖ < ‖clmAnti L‖ := by
      have h : ‖clmHol L‖ ^ 2 < ‖clmAnti L‖ ^ 2 := by
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hdet
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    have hβ0 : clmAnti L ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
    have hu : HasWinding
        (fun z : ℂ => 1 + clmHol L / clmAnti L * ((z - a) / conj (z - a))) 0 := by
      refine hasWinding_of_re_pos (continuousOn_const.add (continuousOn_const.mul
        ((continuous_id.sub continuous_const).continuousOn.div hconjc.continuousOn
          fun z hz => hcne z (by simpa using hz)))) fun z hz => ?_
      have h1 : ‖clmHol L / clmAnti L * ((z - a) / conj (z - a))‖ < 1 := by
        rw [norm_mul, norm_div, norm_div, RCLike.norm_conj,
          div_self (norm_ne_zero_iff.2 (hne z hz)), mul_one,
          div_lt_one (norm_pos_iff.2 hβ0)]
        exact hαβ
      have h2 := (abs_re_le_norm _).trans_lt h1
      rw [add_re, one_re]
      linarith [(abs_lt.1 h2).1]
    have h := (((hasWinding_const hβ0).mul (hasWinding_sub_const ha).conj).mul hu).congr
      (h := fun z => L (z - a)) fun z hz => by
        have := hcne z hz
        rw [clm_apply]
        field_simp
        ring
    simpa using h

/-! ### Removing a zero -/

/-- The quotient of `g` by `z ↦ L (z - a)`, with the value `1` at `a`. -/
def clmQuot (g : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ) (a z : ℂ) : ℂ :=
  1 + (g z - L (z - a)) / L (z - a)

/-- The quotient `clmQuot g L a` takes the value `1` at the point `a`. -/
theorem clmQuot_self (g : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ) (a : ℂ) : clmQuot g L a a = 1 := by
  simp [clmQuot]

/-- A function with a zero at `a` is `z ↦ L (z - a)` times its quotient. -/
theorem mul_clmQuot {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hdet : L.det ≠ 0) {a : ℂ} (ha : g a = 0)
    (z : ℂ) : L (z - a) * clmQuot g L a z = g z := by
  by_cases h : z = a
  · subst h
    simp [ha]
  · have := clm_apply_ne_zero hdet (sub_ne_zero.2 h)
    rw [clmQuot]
    field_simp
    ring

/-- The quotient of a continuous function by the derivative at a zero is continuous. -/
theorem continuousOn_clmQuot {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {a : ℂ} {s : Set ℂ}
    (hc : ContinuousOn g s) (hL : HasFDerivAt g L a) (ha : g a = 0) (hdet : L.det ≠ 0) :
    ContinuousOn (clmQuot g L a) s := by
  intro z hz
  by_cases h : z = a
  · subst h
    refine ContinuousAt.continuousWithinAt ?_
    have ho : (fun x => g x - L (x - z)) =o[nhds z] fun x => x - z := by
      have := hL.isLittleO
      simpa [ha] using this
    have hO : (fun x : ℂ => x - z) =O[nhds z] fun x => L (x - z) := by
      refine Asymptotics.IsBigO.of_bound (|‖clmHol L‖ - ‖clmAnti L‖|)⁻¹
        (Filter.Eventually.of_forall fun x => ?_)
      rw [inv_mul_eq_div, le_div_iff₀ (clm_abs_pos hdet), mul_comm]
      exact clm_norm_ge L (x - z)
    have ht := ((ho.trans_isBigO hO).tendsto_div_nhds_zero).const_add 1
    rw [add_zero] at ht
    unfold ContinuousAt
    rw [clmQuot_self]
    exact ht
  · have hF : L (z - a) ≠ 0 := clm_apply_ne_zero hdet (sub_ne_zero.2 h)
    have hFc : Continuous fun x : ℂ => L (x - a) :=
      L.continuous.comp (continuous_id.sub continuous_const)
    exact continuousWithinAt_const.add
      (((hc z hz).sub hFc.continuousWithinAt).div hFc.continuousWithinAt hF)

/-- At another zero of the function, the quotient has the derivative of the function divided
by the value of `z ↦ L (z - a)`. -/
theorem hasFDerivAt_clmQuot {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {a : ℂ} (hdet : L.det ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ≠ a) {L₀ : ℂ →L[ℝ] ℂ} (hL₀ : HasFDerivAt g L₀ z₀) (h0 : g z₀ = 0) :
    HasFDerivAt (clmQuot g L a) ((L (z₀ - a))⁻¹ • L₀) z₀ := by
  have hF : HasFDerivAt (fun z : ℂ => L (z - a)) L z₀ := by
    have h := L.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const a)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hFne : L (z₀ - a) ≠ 0 := clm_apply_ne_zero hdet (sub_ne_zero.2 hz₀)
  have hmul := hL₀.mul (hF.differentiableAt.inv hFne).hasFDerivAt
  rw [h0, zero_smul, zero_add] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
  have := clm_apply_ne_zero hdet (sub_ne_zero.2 hz)
  simp only [clmQuot, Pi.mul_apply, Pi.inv_apply]
  field_simp
  ring

/-! ### The count of transverse zeros -/

/-- **The winding counts the transverse zeros with signs.**  Let `g` be continuous on the
closed unit disc, with zero set the finite set `Z` of points of the open disc, and at every
`z₀ ∈ Z` real differentiable with a derivative whose determinant has the sign `ε z₀ = ±1`.
Then `g` winds `∑ z₀ ∈ Z, ε z₀` times along the unit circle. -/
theorem hasWinding_sum_of_transverse {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1))
    {Z : Finset ℂ} {ε : ℂ → ℤ} (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, g z = 0 ↔ z ∈ Z)
    (hcr : ∀ z₀ ∈ Z, ‖z₀‖ < 1 ∧ ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt g L z₀ ∧
      (ε z₀ = 1 ∨ ε z₀ = -1) ∧ 0 < ε z₀ * L.det) :
    HasWinding g (∑ z₀ ∈ Z, ε z₀) := by
  induction Z using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.sum_empty]
    exact hasWinding_zero_of_forall_ne_zero hc fun z hz h0 => by simpa using (hZ z hz).1 h0
  | insert a Z' ha ih =>
    obtain ⟨ha1, L, hL, hε, hdet⟩ := hcr a (Finset.mem_insert_self a Z')
    have hga : g a = 0 :=
      (hZ a (mem_closedBall_zero_iff.2 ha1.le)).2 (Finset.mem_insert_self a Z')
    have hdet0 : L.det ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hdet
      exact lt_irrefl _ hdet
    have hfac : ∀ z, L (z - a) * clmQuot g L a z = g z := mul_clmQuot hdet0 hga
    have hhc : ContinuousOn (clmQuot g L a) (closedBall 0 1) :=
      continuousOn_clmQuot hc hL hga hdet0
    have hZ' : ∀ z ∈ closedBall (0 : ℂ) 1, clmQuot g L a z = 0 ↔ z ∈ Z' := by
      intro z hz
      by_cases hza : z = a
      · subst hza
        rw [clmQuot_self]
        simp [ha]
      · have hF : L (z - a) ≠ 0 := clm_apply_ne_zero hdet0 (sub_ne_zero.2 hza)
        have h1 : g z = 0 ↔ clmQuot g L a z = 0 := by
          rw [← hfac z, mul_eq_zero]
          exact or_iff_right hF
        rw [← h1, hZ z hz, Finset.mem_insert]
        exact or_iff_right hza
    have hcr' : ∀ z₀ ∈ Z', ‖z₀‖ < 1 ∧ ∃ L' : ℂ →L[ℝ] ℂ, HasFDerivAt (clmQuot g L a) L' z₀ ∧
        (ε z₀ = 1 ∨ ε z₀ = -1) ∧ 0 < ε z₀ * L'.det := by
      intro z₀ hz₀
      obtain ⟨hz1, L₀, hL₀, hε₀, hdet₀⟩ := hcr z₀ (Finset.mem_insert_of_mem hz₀)
      have hza : z₀ ≠ a := fun e => ha (e ▸ hz₀)
      have hg0 : g z₀ = 0 :=
        (hZ z₀ (mem_closedBall_zero_iff.2 hz1.le)).2 (Finset.mem_insert_of_mem hz₀)
      have hF : L (z₀ - a) ≠ 0 := clm_apply_ne_zero hdet0 (sub_ne_zero.2 hza)
      refine ⟨hz1, (L (z₀ - a))⁻¹ • L₀, hasFDerivAt_clmQuot hdet0 hza hL₀ hg0, hε₀, ?_⟩
      rw [clm_det_smul, ← mul_assoc, mul_comm (ε z₀ : ℝ), mul_assoc]
      exact mul_pos (normSq_pos.2 (inv_ne_zero hF)) hdet₀
    rw [Finset.sum_insert ha]
    exact ((hasWinding_clm_sub ha1 hε hdet).mul (ih hhc hZ' hcr')).congr fun z _ => hfac z

end ModelDisk

end HeegaardFloer
