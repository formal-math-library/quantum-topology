/-
Complex gauge transformations which make the self-dual curvature smaller.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexStep
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KernelFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Number.TestForm

/-!
# Steps in the norms for right sides

The self-dual curvature of a twisted connection is a multiple of the Kähler form, and test functions
are the Laplacians of bounded functions.  Then a hermitian transformation makes the coefficient of
the Kähler form smaller, in the norm for right sides of Laplace equations, and a unitary one makes
the divergence smaller and does not change the self-dual curvature.

## Main definitions

* `FurtherProofs.PropertyP.IsComplexStep e s q B w p r`: the complex gauge transformation with the
  parts `p` and `r` adds the test form `w` to the connection `B`.
* `FurtherProofs.PropertyP.HasKaehlerCurvature he s B φ`: the self-dual curvature of `B` is the
  multiple of the Kähler form by `φ`.
* `FurtherProofs.PropertyP.HasLaplaceBound he κ q A K`: the Laplace equation has solutions with
  the bound `K`.

## Main results

* `FurtherProofs.PropertyP.exists_hermitian_step`: hermitian steps.
* `FurtherProofs.PropertyP.exists_unitary_step`: unitary steps.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The sizes of the errors of a hermitian step. -/
private theorem hermitian_error_le {K c r ρ a : ℝ≥0} (hK : 1 ≤ K) (hc : c ≤ 1)
    (h : 2 ^ 9 * K ^ 2 * (c * (r * (r + 1))) ≤ 1) (ha : a = K * (c * r)) :
    (ρ + 64 * a ^ 2 + 64 * (a * c)) * r + (1 + 64 * a) * (c * r / 8) + 64 * a ^ 2 ≤
      (ρ + c / 2) * r ∧
    (64 * a + 64 * (a * c)) * r + 64 * a * (c * r / 8) + 64 * a ^ 2 ≤
      2 ^ 8 * K ^ 2 * (c * r ^ 2) := by
  have hu : a ≤ K ^ 2 * (c * (r * (r + 1))) := ha ▸ mul_le_mul' (le_self_pow₀ hK two_ne_zero)
    (mul_le_mul_right (le_mul_of_one_le_right' le_add_self) c)
  have hKr : K * (c * r ^ 2) ≤ K ^ 2 * (c * r ^ 2) :=
    mul_le_mul_left (le_self_pow₀ hK two_ne_zero) _
  have h1 : a * r = K * (c * r ^ 2) := by rw [ha]; ring
  have h2 : a ^ 2 ≤ K ^ 2 * (c * r ^ 2) := by
    have h3 : a ^ 2 = c * (K ^ 2 * (c * r ^ 2)) := by rw [ha]; ring
    exact h3.trans_le (mul_le_of_le_one_left' hc)
  have h3 : a * r * c ≤ a * r := mul_le_of_le_one_right' hc
  have h4 : a ^ 2 * (r + 1) = c * r * (K ^ 2 * (c * (r * (r + 1)))) := by rw [ha]; ring
  rw [← NNReal.coe_le_coe] at h hu hKr h2 h3
  rw [← NNReal.coe_inj] at h1 h4
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast at h hu hKr h1 h2 h3 h4 ⊢
  have hcr : (0 : ℝ) ≤ c * r := by positivity
  constructor
  · have h5 : (K ^ 2 * (c * (r * (r + 1))) : ℝ) ≤ 1 / 512 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hcr
    have h7 := mul_le_mul_of_nonneg_left (hu.trans h5) hcr
    linarith
  · have h5 : (0 : ℝ) ≤ K ^ 2 * (c * r ^ 2) := by positivity
    linarith

/-- Functions bounded by a sum with a square of a field. -/
theorem sourceNorm_le_add {M X : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} {κ : X → Measure M} {U V W Z : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    [SecondCountableTopology Z] {h : M → U} {f : M → V} {g : M → W} {v : M → Z} {a b c : ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) (hv : Continuous v)
    (hh : ∀ x, ‖h x‖ ≤ a * ‖f x‖ + b * ‖g x‖ + c * ‖v x‖ ^ 2) : sourceNorm μ κ h ≤
      a * sourceNorm μ κ f + b * sourceNorm μ κ g + c * fieldNorm μ κ v ^ 2 := by
  refine (sourceNorm_le_sum (c := 1) (g := ![fun x => a * ‖f x‖, fun x => b * ‖g x‖,
    fun x => c * ‖v x‖ ^ 2]) (fun i => ?_) fun x => ?_).trans ?_
  · fin_cases i
    exacts [continuous_const.mul hf.norm, continuous_const.mul hg.norm,
      continuous_const.mul (hv.norm.pow 2)]
  · rw [NNReal.coe_one, one_mul, Fin.sum_univ_three]
    refine (hh x).trans_eq ?_
    simp
  · rw [ENNReal.coe_one, one_mul, Fin.sum_univ_three]
    refine add_le_add (add_le_add (sourceNorm_le_mul fun x => ?_)
      (sourceNorm_le_mul fun x => ?_)) ?_
    · simp
    · simp
    · rw [sq]
      exact sourceNorm_le_fieldNorm_mul hv hv fun x => by simp [sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {B : Fin 4 → M → ℍ[ℝ]}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The square root of `1 + σ ‖f‖²` is a smooth function. -/
theorem exists_root {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {σ : ℝ} (hσ : |σ| ≤ 1)
    (hfx : ∀ x, ‖f x‖ ≤ 1 / 2) : ∃ c : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ c ∧
      (∀ x, c x ^ 2 = 1 + σ * ‖f x‖ ^ 2) ∧ ∀ x, 0 ≤ c x := by
  have h1 : ∀ x, 0 < 1 + σ * ‖f x‖ ^ 2 := fun x => by
    have h2 := abs_le.1 hσ
    have h3 : ‖f x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (f x), hfx x]
    nlinarith [sq_nonneg ‖f x‖]
  refine ⟨fun x => √(1 + σ * ‖f x‖ ^ 2), fun x => ?_, fun x => Real.sq_sqrt (h1 x).le,
    fun x => Real.sqrt_nonneg _⟩
  have h2 : ContDiffAt ℝ ∞ (fun v : ℍ[ℝ] => √(1 + σ * ‖v‖ ^ 2)) (f x) :=
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt).sqrt (h1 x).ne'
  exact h2.comp_contMDiffAt (hf x)

/-- Left multiplication of test forms. -/
theorem IsTestForm.formLeft {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hsG : ∀ (g : G) x, s (g • x) = s x) {w : M → FormSpace} (hw : IsTestForm I q w) :
    IsTestForm I q fun x => formLeft (s x) (w x) where
  contMDiff := (isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply hw.contMDiff
  hasCompactSupport := hw.hasCompactSupport.mono fun x hx h0 => hx (by simp [h0])
  isCarried := ⟨fun x => formLeft_mem_imaginaryForms _ (hw.isCarried.mem x), fun g x => by
    rw [hsG, hw.isCarried.smul, twistForm, mapForm_formLeft]⟩

/-- The coefficient of the Kähler form is a test function. -/
theorem isTwistedTest_of_formLeft {s φ : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x)
    (h : IsTestForm I q fun x => formLeft (s x) (functionForm (φ x))) : IsTwistedTest I q φ := by
  have h1 := isTestForm_iff.1 ((h.formLeft hs hsG).smul (-1)) 0
  refine (congrArg (IsTwistedTest I q) (funext fun x => ?_)).mp h1
  simp [components, formLeft_formLeft, hs2, formLeft_neg_one]

/-- A complex gauge transformation from the connection `B` to `B + w` which is trivial far out. -/
structure IsComplexStep (e : Fin 4 → (x : M) → TangentSpace I x) (s : M → ℍ[ℝ]) (q : G → ℍ[ℝ])
    (B : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace) (p r : M → ℍ[ℝ]) : Prop where
  isTestForm : IsTestForm I q w
  isComplexGauge : IsComplexGauge e s (B + components w) B p r
  isTwisted_left : IsTwisted q p
  isTwisted_right : IsTwisted q r

/-- The trivial step. -/
theorem isComplexStep_zero (e : Fin 4 → (x : M) → TangentSpace I x) (s : M → ℍ[ℝ]) (q : G → ℍ[ℝ])
    (hq : ∀ g, q g ≠ 0) (B : Fin 4 → M → ℍ[ℝ]) : IsComplexStep e s q B 0 1 0 where
  isTestForm := ⟨contMDiff_const, HasCompactSupport.zero, fun x => zero_mem _, fun g x => by simp⟩
  isComplexGauge := by
    refine ⟨contMDiff_const, contMDiff_const, fun x => by simp, fun x => inner_zero_right _,
      fun x => ?_⟩
    have h1 : ∀ c : ℍ[ℝ], ∀ i, frameDeriv e i (fun _ : M => c) x = 0 := fun c i =>
      frameDeriv_fun_const e i c x
    have h2 : toForm (homDeriv e (B + components (0 : M → FormSpace)) B 1) x = 0 := by
      ext i : 1
      have h3 : (B + components (0 : M → FormSpace)) i x = B i x := add_zero _
      rw [toForm_apply, homDeriv_apply, h3, Pi.one_apply, mul_one, one_mul, add_sub_cancel_right]
      exact h1 1 i
    have h3 : toForm (homDeriv e (B + components (0 : M → FormSpace)) B 0) x = 0 := by
      ext i : 1
      rw [toForm_apply, homDeriv_apply, Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero]
      exact h1 0 i
    rw [h2, h3, map_zero, add_zero]
  isTwisted_left g x := by simp [hq g]
  isTwisted_right := isTwisted_zero

/-- Steps compose. -/
theorem IsComplexStep.trans {s : M → ℍ[ℝ]} (hs2 : ∀ x, s x * s x = -1) (ht : IsTwist e q)
    {w w' : M → FormSpace} {p r p' r' : M → ℍ[ℝ]} (h : IsComplexStep e s q B w p r)
    (h' : IsComplexStep e s q (B + components w) w' p' r') :
    IsComplexStep e s q B (w + w') (fun x => p' x * p x - r' x * r x)
      fun x => p' x * r x + r' x * p x where
  isTestForm := h.isTestForm.add h'.isTestForm
  isComplexGauge := by
    have h1 : B + components (w + w') = B + components w + components w' :=
      (add_assoc B (components w) (components w')).symm
    rw [h1]
    exact h'.isComplexGauge.trans h.isComplexGauge hs2
  isTwisted_left := (h'.isTwisted_left.mul ht.ne_zero h.isTwisted_left).sub
    (h'.isTwisted_right.mul ht.ne_zero h.isTwisted_right)
  isTwisted_right := (h'.isTwisted_left.mul ht.ne_zero h.isTwisted_right).add
    (h'.isTwisted_right.mul ht.ne_zero h.isTwisted_left)

/-- Twisted functions of determinant one are steps. -/
theorem isComplexStep_complexShift [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {s : M → ℍ[ℝ]} (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (hs2 : ∀ x, s x * s x = -1) (hsG : ∀ (g : G) x, s (g • x) = s x) (hB : IsConnection I q B)
    {p r : M → ℍ[ℝ]} (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hr : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ r)
    (hpt : IsTwisted q p) (hrt : IsTwisted q r) (h1 : ∀ x, ‖p x‖ ^ 2 = 1 + ‖r x‖ ^ 2)
    (h2 : ∀ x, ⟪p x, r x⟫ = 0) {f : M → ℍ[ℝ]} (hf : HasCompactSupport f)
    (hfw : ∀ x, ‖complexShift e s p r B x‖ ≤ 4 * ‖covForm e B f x‖) [T2Space M] :
    IsComplexStep e s q B (complexShift e s p r B) p r where
  isTestForm :=
    { contMDiff := contMDiff_complexShift (fun i => (hB i).1) he hs hp hr
      hasCompactSupport := (hasCompactSupport_covForm B hf).mono fun x hx h0 => hx
        (norm_le_zero_iff.1 ((hfw x).trans_eq (by rw [h0, norm_zero, mul_zero])))
      isCarried := isCarried_complexShift ht hsG hB hp hr hpt hrt h1 h2 hs2 }
  isComplexGauge := isComplexGauge_add hs2 hp hr h1 h2
  isTwisted_left := hpt
  isTwisted_right := hrt

/-- Real functions with values in the multiples of the identity. -/
theorem isTwisted_smul_one (ht : IsTwist e q) {f : M → ℍ[ℝ]} (hf : IsTwisted q f) {c : M → ℝ}
    {σ : ℝ} (hcf : ∀ x, c x ^ 2 = 1 + σ * ‖f x‖ ^ 2) (hc0 : ∀ x, 0 ≤ c x) :
    IsTwisted q fun x => c x • (1 : ℍ[ℝ]) := fun g x => by
  have h1 : ‖f (g • x)‖ = ‖f x‖ := by
    rw [hf, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, one_mul, mul_one]
  have h2 : c (g • x) = c x := by
    refine (sq_eq_sq₀ (hc0 _) (hc0 _)).1 ?_
    rw [hcf, hcf, h1]
  simp only [h2, mul_smul_comm, mul_one, smul_mul_assoc, mul_inv_cancel₀ (ht.ne_zero g)]

/-- The self-dual curvature of the connection `B` is the multiple `φ` of the Kähler form. -/
def HasKaehlerCurvature [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) (s : M → ℍ[ℝ])
    (B : Fin 4 → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]) : Prop :=
  ∀ x, selfDualForm (selfDualCurvature he B) x = formLeft (s x) (functionForm (φ x))

section Norm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] {X : Type*}

/-- Every test function is the Laplacian of another one up to small errors, with the bound `K` for
the solution. -/
def HasLaplaceBound (he : IsLocalFrameOn I E ∞ e univ) (κ : X → Measure M) (q : G → ℍ[ℝ])
    (A : Fin 4 → M → ℍ[ℝ]) (K : ℝ≥0) : Prop :=
  ∀ (r : M → ℍ[ℝ]) (n ε : ℝ≥0), IsTwistedTest I q r → 0 < n → 0 < ε →
    sourceNorm (frameVolume e) κ r ≤ n → ∃ f, IsTwistedTest I q f ∧
      sourceNorm (frameVolume e) κ (fun x => covLaplacian he A f x - r x) ≤ ε ∧
        (∀ y, ‖f y‖ ≤ K * n) ∧ fieldNorm (frameVolume e) κ (covForm e A f) ≤ K * n

variable {he : IsLocalFrameOn I E ∞ e univ} {κ : X → Measure M} {K : ℝ≥0} {s φ : M → ℍ[ℝ]}
  (ht : IsTwist e q) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
  (hsG : ∀ (g : G) x, s (g • x) = s x) (h0 : ∀ x, leftCommutator he s x = 0)
  (hB : IsConnection I q B) (hK : HasLaplaceBound he κ q B K) (hK1 : 1 ≤ K)
  (hφ : HasKaehlerCurvature he s B φ)
  (hφt : IsTwistedTest I q φ) {r : ℝ≥0} (hr : 0 < r) (hφr : sourceNorm (frameVolume e) κ φ ≤ r)

include ht hs hs2 hsG h0 hB hK hK1 hφ hφt hr hφr

/-- **A hermitian step** makes the self-dual curvature smaller. -/
theorem exists_hermitian_step [T2Space M] {c ρ : ℝ≥0} (hc : 0 < c) (hρ : ρ + c = 1)
    (hcr : 2 ^ 9 * K ^ 2 * (c * (r * (r + 1))) ≤ 1) : ∃ (w : M → FormSpace) (p t φ' : M → ℍ[ℝ]),
      IsComplexStep e s q B w p t ∧ (∀ x, ‖p x - 1‖ ≤ K * (c * r) ∧ ‖t x‖ ≤ K * (c * r)) ∧
      HasKaehlerCurvature he s (B + components w) φ' ∧
      sourceNorm (frameVolume e) κ φ' ≤ ((ρ + c / 2) * r : ℝ≥0) ∧
      fieldNorm (frameVolume e) κ w ≤ (4 * (K * (c * r)) : ℝ≥0) ∧
      sourceNorm (frameVolume e) κ (covDivergence he B (components w)) ≤
        (2 ^ 8 * K ^ 2 * (c * r ^ 2) : ℝ≥0) := by
  have hB' := fun i => (hB i).1
  have hB0 := fun i => (hB i).2.1
  have hcr0 : 0 < c * r := by positivity
  obtain ⟨f, hf, hf1, hf2, hf3⟩ := hK _ (c * r) (c * r / 8) (hφt.smul c) hcr0 (by positivity)
    ((sourceNorm_le_mul (c := c) (g := φ) fun x => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.coe_nonneg]).trans
        ((mul_le_mul_right hφr _).trans_eq (ENNReal.coe_mul _ _).symm))
  set a := K * (c * r) with hadef
  rw [← ENNReal.coe_mul, ← hadef] at hf3
  have ha : a ≤ K ^ 2 * (c * (r * (r + 1))) := mul_le_mul' (le_self_pow₀ hK1 two_ne_zero)
    (mul_le_mul_right (le_mul_of_one_le_right' le_add_self) c)
  have hKcr : a ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe] at hcr ha ⊢
    push_cast at hcr ha ⊢
    linarith
  have hfx : ∀ x, ‖f x‖ ≤ 1 / 2 := fun x => (hf2 x).trans (by exact_mod_cast hKcr)
  obtain ⟨k, hk, hkf, hk0⟩ := exists_root hf.contMDiff (σ := 1) (by simp) hfx
  set w := complexShift e s (fun y => k y • (1 : ℍ[ℝ])) f B with hw
  have hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => k y • (1 : ℍ[ℝ]) := hk.smul contMDiff_const
  have hw4 : ∀ x, ‖w x‖ ≤ 4 * ‖covForm e B f x‖ := fun x =>
    norm_complexShift_root_le hs2 hB0 hf.contMDiff hk hkf (hk0 x) (hfx x)
  choose φ' h1 h2 h3 using fun x => exists_selfDualForm_root_eq hs hs2 (h0 x) hB' hB0 hf.contMDiff
    hf.re_eq_zero hk hkf (hk0 x) (hfx x) (hφ x) hw
  have hfa : ∀ x, ‖f x‖ ≤ a := fun x => by exact_mod_cast hf2 x
  have hL : ∀ x, ‖covLaplacian he B f x‖ ≤
      ‖covLaplacian he B f x - ((c : ℝ) • φ) x‖ + c * ‖φ x‖ := fun x => by
    refine (norm_le_norm_sub_add _ (((c : ℝ) • φ) x)).trans_eq ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.coe_nonneg]
  have hdc : Continuous fun x => covLaplacian he B f x - ((c : ℝ) • φ) x :=
    (contMDiff_covLaplacian he hB' hf.contMDiff).continuous.sub
      (hφt.contMDiff.continuous.const_smul _)
  have hDc : Continuous (covForm e B f) :=
    continuous_covForm he (fun i => (hB' i).continuous) hf.contMDiff
  have herr := hermitian_error_le (ρ := ρ) hK1 (le_add_self.trans_eq hρ) hcr (a := a) rfl
  refine ⟨w, _, f, φ', isComplexStep_complexShift he ht hs hs2 hsG hB hp hf.contMDiff
    (isTwisted_smul_one ht hf.isTwisted hkf hk0) hf.isTwisted (fun x => ?_) (fun x => ?_)
      hf.hasCompactSupport hw4, fun x => ⟨?_, by exact_mod_cast hf2 x⟩, h1, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs, hkf, one_mul]
  · rw [Quaternion.inner_def, smul_mul_assoc, one_mul, Quaternion.re_smul, Quaternion.re_star,
      hf.re_eq_zero, smul_zero]
  · have h4 : k x - 1 ≤ ‖f x‖ := by nlinarith [hkf x, hfx x, norm_nonneg (f x), hk0 x]
    have h5 : 0 ≤ k x - 1 := by nlinarith [hkf x, norm_nonneg (f x), hk0 x]
    have h6 : k x • (1 : ℍ[ℝ]) - 1 = (k x - 1) • 1 := by rw [sub_smul, one_smul]
    rw [h6, norm_smul, norm_one, mul_one, Real.norm_of_nonneg h5]
    exact h4.trans (by exact_mod_cast hf2 x)
  · refine (sourceNorm_le_add (a := ρ + 64 * a ^ 2 + 64 * (a * c)) (b := 1 + 64 * a) (c := 64)
      (f := φ) (g := fun x => covLaplacian he B f x - ((c : ℝ) • φ) x) (v := covForm e B f)
        hφt.contMDiff.continuous hdc hDc fun x => ?_).trans ?_
    · have h4 : φ' x = φ' x - (φ x - covLaplacian he B f x) + (ρ : ℝ) • φ x -
          (covLaplacian he B f x - ((c : ℝ) • φ) x) := by
        have h5 : (ρ : ℝ) = 1 - c := eq_sub_of_add_eq (by exact_mod_cast hρ)
        rw [Pi.smul_apply, h5]
        module
      have h5 := hL x
      have h6 := mul_le_mul (hfa x) (add_le_add (mul_le_mul_of_nonneg_right (hfa x)
        (norm_nonneg (φ x))) h5) (by positivity) a.coe_nonneg
      rw [h4]
      refine (norm_sub_le_of_le (norm_add_le_of_le (h2 x) (norm_smul _ _).le) le_rfl).trans ?_
      rw [Real.norm_of_nonneg ρ.coe_nonneg]
      push_cast
      linarith
    · refine (add_le_add (add_le_add (mul_le_mul_right hφr _) (mul_le_mul_right hf1 _))
        (mul_le_mul_right (pow_le_pow_left₀ zero_le hf3 2) _)).trans ?_
      exact_mod_cast herr.1
  · refine (fieldNorm_le_sum (c := 4) (g := fun _ : Unit => covForm e B f) (fun _ => hDc)
      fun x => ?_).trans ?_
    · simpa using hw4 x
    · simpa using mul_le_mul_right hf3 4
  · refine (sourceNorm_le_add (a := 64 * a + 64 * (a * c)) (b := 64 * a) (c := 64)
      (f := φ) (g := fun x => covLaplacian he B f x - ((c : ℝ) • φ) x) (v := covForm e B f)
        hφt.contMDiff.continuous hdc hDc fun x => ?_).trans ?_
    · have h5 := hL x
      have h6 := mul_le_mul (hfa x) (add_le_add_right h5 ‖φ x‖) (by positivity) a.coe_nonneg
      refine (h3 x).trans ?_
      push_cast
      linarith
    · refine (add_le_add (add_le_add (mul_le_mul_right hφr _) (mul_le_mul_right hf1 _))
        (mul_le_mul_right (pow_le_pow_left₀ zero_le hf3 2) _)).trans ?_
      exact_mod_cast herr.2

omit hφt hφr in
/-- **A unitary step** makes the divergence smaller and leaves the size of the curvature. -/
theorem exists_unitary_step [T2Space M] {γ : M → ℍ[ℝ]} (hγ : IsTwistedTest I q γ)
    (hγr : sourceNorm (frameVolume e) κ γ ≤ r) (hKr : 2 ^ 11 * K ^ 2 * r ≤ 1) :
    ∃ (w : M → FormSpace) (p φ' : M → ℍ[ℝ]), IsComplexStep e s q B w p 0 ∧
      (∀ x, ‖p x - 1‖ ≤ 2 * (K * r)) ∧
      HasKaehlerCurvature he s (B + components w) φ' ∧ (∀ x, ‖φ' x‖ = ‖φ x‖) ∧
      fieldNorm (frameVolume e) κ w ≤ (2 * (K * r) : ℝ≥0) ∧
      sourceNorm (frameVolume e) κ (fun x => γ x + covDivergence he B (components w) x) ≤
        (r / 4 : ℝ≥0) := by
  have hB' := fun i => (hB i).1
  have hB0 := fun i => (hB i).2.1
  obtain ⟨f, hf, hf1, hf2, hf3⟩ := hK γ r (r / 8) hγ hr (by positivity) hγr
  set a := K * r with hadef
  rw [← ENNReal.coe_mul, ← hadef] at hf3
  have hfa : ∀ x, ‖f x‖ ≤ a := fun x => by exact_mod_cast hf2 x
  have ha : 2 ^ 11 * (K * a) ≤ 1 := (le_of_eq (by rw [hadef]; ring)).trans hKr
  have hfx : ∀ x, ‖f x‖ ≤ 1 / 2 := fun x => by
    have h1 : a ≤ K * a := le_mul_of_one_le_left' hK1
    rw [← NNReal.coe_le_coe] at h1 ha
    push_cast at h1 ha
    linarith [hfa x]
  obtain ⟨k, hk, hkf, hk0⟩ := exists_root hf.contMDiff (σ := -1) (by simp) hfx
  set p : M → ℍ[ℝ] := (fun y => k y • (1 : ℍ[ℝ])) + f with hp
  set w := complexShift e s p 0 B with hw
  choose φ' h1 h2 h3 h4 using fun x => exists_selfDualForm_unit_eq hs hs2 (h0 x) hB' hB0
    hf.contMDiff hf.re_eq_zero hk hkf (hk0 x) (hfx x) (hφ x) hw
  have hdc : Continuous fun x => covLaplacian he B f x - γ x :=
    (contMDiff_covLaplacian he hB' hf.contMDiff).continuous.sub hγ.contMDiff.continuous
  have hDc : Continuous (covForm e B f) :=
    continuous_covForm he (fun i => (hB' i).continuous) hf.contMDiff
  refine ⟨w, p, φ', isComplexStep_complexShift he ht hs hs2 hsG hB
    ((hk.smul contMDiff_const).add hf.contMDiff) contMDiff_const
      ((isTwisted_smul_one ht hf.isTwisted hkf hk0).add hf.isTwisted) isTwisted_zero (fun x => ?_)
        (fun x => inner_zero_right _) hf.hasCompactSupport fun x => (h3 x).trans ?_, fun x => ?_,
          h1, h2, ?_, ?_⟩
  · rw [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).2
      (norm_smul_one_add (hf.re_eq_zero x) (hkf x))
  · linarith [norm_nonneg (covForm e B f x)]
  · refine (norm_smul_one_add_sub_le (hkf x) (hk0 x) (hfx x)).trans ?_
    exact_mod_cast mul_le_mul_of_nonneg_left (hfa x) zero_le_two
  · refine (fieldNorm_le_sum (c := 2) (g := fun _ : Unit => covForm e B f) (fun _ => hDc)
      fun x => ?_).trans ?_
    · simpa using h3 x
    · simpa using mul_le_mul_right hf3 2
  · refine (sourceNorm_le_add (a := 64 * a) (b := 1 + 64 * a) (c := 64) (f := γ)
      (g := fun x => covLaplacian he B f x - γ x) (v := covForm e B f) hγ.contMDiff.continuous hdc
        hDc fun x => ?_).trans ?_
    · have h5 : γ x + covDivergence he B (components w) x = covDivergence he B (components w) x +
          covLaplacian he B f x - (covLaplacian he B f x - γ x) := by abel
      have h6 := mul_le_mul (hfa x) (norm_le_norm_sub_add (covLaplacian he B f x) (γ x))
        (norm_nonneg _) a.coe_nonneg
      rw [h5]
      refine (norm_sub_le_of_le (h4 x) le_rfl).trans ?_
      push_cast
      linarith
    · refine (add_le_add (add_le_add (mul_le_mul_right hγr _) (mul_le_mul_right hf1 _))
        (mul_le_mul_right (pow_le_pow_left₀ zero_le hf3 2) _)).trans ?_
      have h5 : 64 * a * r + (1 + 64 * a) * (r / 8) + 64 * a ^ 2 ≤ r / 4 := by
        have h6 : a ≤ K * a := le_mul_of_one_le_left' hK1
        have h7 : a ^ 2 = r * (K * a) := by rw [hadef]; ring
        rw [← NNReal.coe_le_coe] at h6 ha ⊢
        rw [← NNReal.coe_inj] at h7
        push_cast at h6 h7 ha ⊢
        have h8 : (K * a : ℝ) ≤ 1 / 2048 := by linarith
        have h9 := mul_le_mul_of_nonneg_left h8 r.coe_nonneg
        have h10 := mul_le_mul_of_nonneg_left (h6.trans h8) r.coe_nonneg
        linarith
      exact_mod_cast h5

end Norm

end FurtherProofs.PropertyP
