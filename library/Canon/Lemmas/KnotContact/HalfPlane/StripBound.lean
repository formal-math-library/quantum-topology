/-
Exponential bounds, with derivatives, of functions on the end of a strip.
-/
import Canon.KnotContact.PuncturedDisc
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential bounds at the end of a strip

`IsExpBound n γ g` bounds the derivatives of `g` up to order `n` by a multiple of `exp (γ s)` where
the real part `s` is large; `IsExpBelow γ g` asks, in every order, for a rate less than `γ`.

## Main statements

* `KnotContact.IsExpBound.succ`: a bound for a function and for the two coefficients of its
  derivative gives one order more.
* `KnotContact.IsExpBound.mul`: the rates of a product add.
* `KnotContact.isExpBound_exp`, `KnotContact.isExpBound_inv_exp_add`: the exponential, and
  `1 / (exp w + c)`.
-/

open scoped ContDiff Topology
open Complex (I)

noncomputable section

namespace KnotContact

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The strip has unique derivatives. -/
theorem uniqueDiffOn_endStrip : UniqueDiffOn ℝ endStrip := by
  have ho : IsOpen {w : ℂ | 0 < w.im ∧ w.im < Real.pi} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  refine uniqueDiffOn_convex ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le Real.pi)) ?_
  refine ⟨((Real.pi / 2 : ℝ) : ℂ) * I, interior_maximal (t := {w : ℂ | 0 < w.im ∧ w.im < Real.pi})
    (fun w hw => by exact ⟨(show 0 < w.im ∧ _ from hw).1.le, (show _ ∧ w.im < Real.pi from hw).2.le⟩) ho ?_⟩
  simp [Real.pi_pos]

/-- The derivatives of `g` up to order `n` exist on the strip and are at most a multiple of
`exp (γ s)` where the real part `s` is large. -/
def IsExpBound (n : ℕ) (γ : ℝ) (g : ℂ → F) : Prop :=
  ContDiffOn ℝ n g endStrip ∧
    ∀ i ≤ n, ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ w.re →
      ‖iteratedFDerivWithin ℝ i g endStrip w‖ ≤ C * Real.exp (γ * w.re)

/-- In every order the rate is less than `γ`. -/
def IsExpBelow (γ : ℝ) (g : ℂ → F) : Prop :=
  ∀ n, ∃ δ : ℝ, 0 < δ ∧ IsExpBound n (γ - δ) g

theorem IsExpBound.mono {n m : ℕ} {γ γ' : ℝ} {g : ℂ → F} (h : IsExpBound n γ g) (hm : m ≤ n)
    (hγ : γ ≤ γ') : IsExpBound m γ' g := by
  refine ⟨h.1.of_le (by exact_mod_cast hm), fun i hi => ?_⟩
  obtain ⟨C, R, hC⟩ := h.2 i (hi.trans hm)
  refine ⟨max C 0, max R 0, fun w hw hr => (hC w hw (le_of_max_le_left hr)).trans ?_⟩
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right hγ (le_of_max_le_right hr)

theorem IsExpBound.congr {n : ℕ} {γ : ℝ} {g g' : ℂ → F} (h : IsExpBound n γ g)
    (e : Set.EqOn g' g endStrip) : IsExpBound n γ g' := by
  refine ⟨h.1.congr e, fun i hi => ?_⟩
  obtain ⟨C, R, hC⟩ := h.2 i hi
  exact ⟨C, R, fun w hw hr => by rw [iteratedFDerivWithin_congr e hw]; exact hC w hw hr⟩

/-- Only the values far out count, once the function is smooth on the strip. -/
theorem IsExpBound.congr_far {n : ℕ} {γ R : ℝ} {g g' : ℂ → F} (h : IsExpBound n γ g)
    (hs : ContDiffOn ℝ n g' endStrip) (e : ∀ w ∈ endStrip, R ≤ w.re → g' w = g w) :
    IsExpBound n γ g' := by
  refine ⟨hs, fun i hi => ?_⟩
  obtain ⟨C, R', hC⟩ := h.2 i hi
  refine ⟨C, max R' (R + 1), fun w hw hr => ?_⟩
  have hev : g' =ᶠ[𝓝[endStrip] w] g := by
    have : {v : ℂ | R < v.re} ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show R < w.re by linarith [le_of_max_le_right hr])
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with v hv hvs
    exact e v hvs hv.le
  rw [hev.iteratedFDerivWithin_eq (e w hw (by linarith [le_of_max_le_right hr])) i]
  exact hC w hw (le_of_max_le_left hr)

theorem IsExpBound.add {n : ℕ} {γ : ℝ} {g g' : ℂ → F} (h : IsExpBound n γ g)
    (h' : IsExpBound n γ g') : IsExpBound n γ (g + g') := by
  refine ⟨h.1.add h'.1, fun i hi => ?_⟩
  obtain ⟨C, R, hC⟩ := h.2 i hi
  obtain ⟨C', R', hC'⟩ := h'.2 i hi
  refine ⟨C + C', max R R', fun w hw hr => ?_⟩
  have hc : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi
  rw [iteratedFDerivWithin_add_apply ((h.1 w hw).of_le hc) ((h'.1 w hw).of_le hc)
    uniqueDiffOn_endStrip hw, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (hC w hw (le_of_max_le_left hr)) (hC' w hw (le_of_max_le_right hr)))

theorem IsExpBound.clm_comp {n : ℕ} {γ : ℝ} {g : ℂ → F} (h : IsExpBound n γ g) (L : F →L[ℝ] G) :
    IsExpBound n γ fun w => L (g w) := by
  refine ⟨L.contDiff.comp_contDiffOn h.1, fun i hi => ?_⟩
  obtain ⟨C, R, hC⟩ := h.2 i hi
  refine ⟨‖L‖ * C, R, fun w hw hr => ?_⟩
  refine (L.norm_iteratedFDerivWithin_comp_left (h.1 w hw) uniqueDiffOn_endStrip hw
    (by exact_mod_cast hi)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC w hw hr) (norm_nonneg _)

theorem IsExpBound.bilinear {n : ℕ} {γ γ' : ℝ} {g : ℂ → F} {g' : ℂ → G}
    (h : IsExpBound n γ g) (h' : IsExpBound n γ' g') (B : F →L[ℝ] G →L[ℝ] H) :
    IsExpBound n (γ + γ') fun w => B (g w) (g' w) := by
  refine ⟨B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn h.1 h'.1, fun i hi => ?_⟩
  choose C R hC using fun j : Fin (i + 1) => h.2 j (by omega)
  choose C' R' hC' using fun j : Fin (i + 1) => h'.2 j (by omega)
  refine ⟨‖B‖ * ∑ j : Fin (i + 1), (i.choose j : ℝ) * |C j| * |C' ⟨i - j, by omega⟩|,
    max (⨆ j, R j) (⨆ j, R' j), fun w hw hr => ?_⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear h.1 h'.1 uniqueDiffOn_endStrip hw
    (by exact_mod_cast hi)).trans ?_
  rw [mul_assoc, Finset.sum_mul, Finset.sum_range]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) B.opNorm_nonneg
  have h1 := hC j w hw ((le_ciSup (Set.finite_range R).bddAbove j).trans (le_of_max_le_left hr))
  have h2 := hC' ⟨i - j, by omega⟩ w hw
    ((le_ciSup (Set.finite_range R').bddAbove _).trans (le_of_max_le_right hr))
  have h1' := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self (C j)) (Real.exp_pos _).le)
  have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [add_mul, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left h2' (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _))
    (by positivity)).trans (le_of_eq ?_)
  ring

theorem IsExpBound.mul {n : ℕ} {γ γ' : ℝ} {g g' : ℂ → ℂ}
    (h : IsExpBound n γ g) (h' : IsExpBound n γ' g') :
    IsExpBound n (γ + γ') fun w => g w * g' w :=
  h.bilinear h' (ContinuousLinearMap.mul ℝ ℂ)

theorem isExpBound_zero_of_le {γ : ℝ} {g : ℂ → F} (hc : ContinuousOn g endStrip) {C R : ℝ}
    (h : ∀ w ∈ endStrip, R ≤ w.re → ‖g w‖ ≤ C * Real.exp (γ * w.re)) : IsExpBound 0 γ g := by
  refine ⟨contDiffOn_zero.2 hc, fun i hi => ⟨C, R, fun w hw hr => ?_⟩⟩
  obtain rfl : i = 0 := Nat.le_zero.1 hi
  rw [norm_iteratedFDerivWithin_zero]
  exact h w hw hr

theorem IsExpBound.norm_le {n : ℕ} {γ : ℝ} {g : ℂ → F} (h : IsExpBound n γ g) :
    ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ w.re → ‖g w‖ ≤ C * Real.exp (γ * w.re) := by
  obtain ⟨C, R, hC⟩ := h.2 0 (Nat.zero_le _)
  exact ⟨C, R, fun w hw hr => by simpa [norm_iteratedFDerivWithin_zero] using hC w hw hr⟩

theorem IsExpBound.const_mul {n : ℕ} {γ : ℝ} {g : ℂ → ℂ} (h : IsExpBound n γ g) (c : ℂ) :
    IsExpBound n γ fun w => c * g w :=
  h.clm_comp (ContinuousLinearMap.mul ℝ ℂ c)

/-- One order more, from bounds of the function and of its derivative. -/
theorem IsExpBound.succ {n : ℕ} {γ : ℝ} {g : ℂ → F} {g' : ℂ → ℂ →L[ℝ] F}
    (h0 : IsExpBound 0 γ g) (hd : ∀ w ∈ endStrip, HasFDerivWithinAt g (g' w) endStrip w)
    (h' : IsExpBound n γ g') : IsExpBound (n + 1) γ g := by
  have he : Set.EqOn (fderivWithin ℝ g endStrip) g' endStrip := fun w hw =>
    (hd w hw).fderivWithin (uniqueDiffOn_endStrip w hw)
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin uniqueDiffOn_endStrip]
    exact ⟨fun w hw => (hd w hw).differentiableWithinAt, by simp, h'.1.congr he⟩
  · rcases i with - | i
    · exact h0.2 0 le_rfl
    · obtain ⟨C, R, hC⟩ := h'.2 i (Nat.le_of_succ_le_succ hi)
      refine ⟨C, R, fun w hw hr => ?_⟩
      rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_endStrip hw,
        iteratedFDerivWithin_congr he hw]
      exact hC w hw hr

/-- The linear map on `ℂ` with the values `a` at `1` and `b` at `I`. -/
def derivMap (a b : F) : ℂ →L[ℝ] F :=
  ContinuousLinearMap.smulRightL ℝ ℂ F Complex.reCLM a +
    ContinuousLinearMap.smulRightL ℝ ℂ F Complex.imCLM b

theorem derivMap_apply (a b : F) (v : ℂ) : derivMap a b v = v.re • a + v.im • b := rfl

/-- A linear map on `ℂ` is that of its values at `1` and `I`. -/
theorem derivMap_self (L : ℂ →L[ℝ] F) : derivMap (L 1) (L I) = L := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [derivMap_apply, ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

theorem IsExpBound.derivMap {n : ℕ} {γ : ℝ} {a b : ℂ → F} (ha : IsExpBound n γ a)
    (hb : IsExpBound n γ b) : IsExpBound n γ fun w => KnotContact.derivMap (a w) (b w) :=
  (ha.clm_comp (ContinuousLinearMap.smulRightL ℝ ℂ F Complex.reCLM)).add
    (hb.clm_comp (ContinuousLinearMap.smulRightL ℝ ℂ F Complex.imCLM))

/-- One order more, from bounds of the function and of its two partial derivatives. -/
theorem IsExpBound.succ_of_partials {n : ℕ} {γ : ℝ} {g a b : ℂ → F} (h0 : IsExpBound 0 γ g)
    (hd : ∀ w ∈ endStrip, HasFDerivWithinAt g (KnotContact.derivMap (a w) (b w)) endStrip w)
    (ha : IsExpBound n γ a) (hb : IsExpBound n γ b) : IsExpBound (n + 1) γ g :=
  h0.succ hd (ha.derivMap hb)

/-- The exponential of `c w`. -/
theorem isExpBound_exp (c : ℝ) (n : ℕ) : IsExpBound n c fun w : ℂ => Complex.exp (c * w) := by
  have h0 : IsExpBound 0 c fun w : ℂ => Complex.exp (c * w) :=
    isExpBound_zero_of_le (by fun_prop) (C := 1) (R := 0) fun w _ _ => by
      simp [Complex.norm_exp]
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine h0.succ_of_partials (fun w _ => ?_) (ih.const_mul c) (ih.const_mul (c * I))
    have := ((((hasDerivAt_id w).const_mul (c : ℂ)).cexp).hasFDerivAt.restrictScalars ℝ)
    refine this.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [derivMap_apply]
    apply Complex.ext <;> simp <;> ring

/-- The exponential of a conjugate. -/
theorem isExpBound_conj_exp (n : ℕ) :
    IsExpBound n 1 fun w : ℂ => (starRingEnd ℂ) (Complex.exp w) := by
  simpa using (isExpBound_exp 1 n).clm_comp Complex.conjCLE.toContinuousLinearMap

/-- A constant. -/
theorem isExpBound_const (n : ℕ) (c : ℂ) : IsExpBound n 0 fun _ : ℂ => c := by
  simpa using (isExpBound_exp 0 n).const_mul c

/-- The inverse of `exp w + c`, where this does not vanish. -/
theorem isExpBound_inv_exp_add {c : ℂ} (hc : ∀ w ∈ endStrip, Complex.exp w + c ≠ 0) (n : ℕ) :
    IsExpBound n (-1) fun w => (Complex.exp w + c)⁻¹ := by
  have h0 : IsExpBound 0 (-1) fun w => (Complex.exp w + c)⁻¹ := by
    refine isExpBound_zero_of_le ((Complex.continuous_exp.add continuous_const).continuousOn.inv₀ hc)
      (C := 2) (R := Real.log (2 * ‖c‖ + 1)) fun w hw hr => ?_
    have he : 2 * ‖c‖ + 1 ≤ Real.exp w.re :=
      (Real.log_le_iff_le_exp (by positivity)).1 hr
    have h1 : Real.exp w.re / 2 ≤ ‖Complex.exp w + c‖ := by
      have := norm_sub_le_norm_add (Complex.exp w) c
      rw [Complex.norm_exp] at this
      linarith
    rw [norm_inv, neg_one_mul, Real.exp_neg, show (2 : ℝ) * (Real.exp w.re)⁻¹ =
      (Real.exp w.re / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) h1
  induction n with
  | zero => exact h0
  | succ n ih =>
    have ha : IsExpBound n (-1) fun w =>
        -((Complex.exp w + c)⁻¹ * (Complex.exp w + c)⁻¹ * Complex.exp w) := by
      have := ((ih.mul ih).mul (isExpBound_exp 1 n)).const_mul (-1)
      simpa using this
    refine h0.succ_of_partials (fun w hw => ?_) ha (ha.const_mul I)
    have := ((((Complex.hasDerivAt_exp w).add_const c).inv (hc w hw)).hasFDerivAt.restrictScalars ℝ)
    refine this.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [derivMap_apply]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im v]
    field_simp
    ring

theorem IsExpBelow.mono {γ γ' : ℝ} {g : ℂ → F} (h : IsExpBelow γ g) (hγ : γ ≤ γ') :
    IsExpBelow γ' g := fun n => by
  obtain ⟨δ, hδ, hb⟩ := h n
  exact ⟨δ, hδ, hb.mono le_rfl (by linarith)⟩

theorem IsExpBelow.congr {γ : ℝ} {g g' : ℂ → F} (h : IsExpBelow γ g)
    (e : Set.EqOn g' g endStrip) : IsExpBelow γ g' := fun n => by
  obtain ⟨δ, hδ, hb⟩ := h n
  exact ⟨δ, hδ, hb.congr e⟩

theorem IsExpBelow.add {γ : ℝ} {g g' : ℂ → F} (h : IsExpBelow γ g) (h' : IsExpBelow γ g') :
    IsExpBelow γ (g + g') := fun n => by
  obtain ⟨δ, hδ, hb⟩ := h n
  obtain ⟨δ', hδ', hb'⟩ := h' n
  exact ⟨min δ δ', lt_min hδ hδ', (hb.mono le_rfl (by linarith [min_le_left δ δ'])).add
    (hb'.mono le_rfl (by linarith [min_le_right δ δ']))⟩

theorem IsExpBelow.clm_comp {γ : ℝ} {g : ℂ → F} (h : IsExpBelow γ g) (L : F →L[ℝ] G) :
    IsExpBelow γ fun w => L (g w) := fun n => by
  obtain ⟨δ, hδ, hb⟩ := h n
  exact ⟨δ, hδ, hb.clm_comp L⟩

theorem IsExpBelow.mul {γ γ' : ℝ} {g g' : ℂ → ℂ} (h : IsExpBelow γ g)
    (h' : ∀ n, IsExpBound n γ' g') : IsExpBelow (γ + γ') fun w => g w * g' w := fun n => by
  obtain ⟨δ, hδ, hb⟩ := h n
  exact ⟨δ, hδ, by simpa [sub_add_eq_add_sub] using hb.mul (h' n)⟩

theorem isExpBelow_of_bound {γ γ' : ℝ} {g : ℂ → F} (h : ∀ n, IsExpBound n γ' g) (hγ : γ' < γ) :
    IsExpBelow γ g := fun n => ⟨γ - γ', by linarith, by simpa using h n⟩

theorem IsExpBelow.contDiffOn {γ : ℝ} {g : ℂ → F} (h : IsExpBelow γ g) :
    ContDiffOn ℝ ∞ g endStrip := contDiffOn_infty.2 fun n => (h n).choose_spec.2.1

/-- The derivative is as small as the function. -/
theorem IsExpBelow.fderiv {γ : ℝ} {g : ℂ → F} (h : IsExpBelow γ g) :
    IsExpBelow γ (fderivWithin ℝ g endStrip) := fun n => by
  obtain ⟨δ, hδ, hb⟩ := h (n + 1)
  refine ⟨δ, hδ, hb.1.fderivWithin uniqueDiffOn_endStrip (by norm_cast), fun i hi => ?_⟩
  obtain ⟨C, R, hC⟩ := hb.2 (i + 1) (by omega)
  exact ⟨C, R, fun w hw hr => by
    rw [norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_endStrip hw]; exact hC w hw hr⟩

/-- Decay at the end of the strip is the rate below zero. -/
theorem isExpBelow_zero_iff {g : ℂ → F} :
    IsExpBelow 0 g ↔ ContDiffOn ℝ ∞ g endStrip ∧ IsExpDecaying 1 g := by
  constructor
  · refine fun h => ⟨h.contDiffOn, fun n => ?_⟩
    obtain ⟨δ, hδ, hb⟩ := h n
    obtain ⟨C, R, hC⟩ := hb.2 n le_rfl
    exact ⟨δ, hδ, C, R, fun w hw hr => by simpa using hC w hw (by simpa using hr)⟩
  · rintro ⟨hs, hd⟩ n
    choose δ hδ C R hC using fun i : Fin (n + 1) => hd i
    obtain ⟨i₀, hmin⟩ := Finite.exists_min δ
    refine ⟨δ i₀, hδ i₀, hs.of_le (by exact_mod_cast le_top), fun i hi => ?_⟩
    let j : Fin (n + 1) := ⟨i, by omega⟩
    refine ⟨max (C j) 0, max (R j) 0, fun w hw hr => ?_⟩
    have := hC j w hw (by simpa using le_of_max_le_left hr)
    simp only [one_mul] at this
    refine this.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_max_right _ _))
    rw [zero_sub]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hmin j)) (le_of_max_le_right hr)

end KnotContact

end
