/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Profile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twisting the pants of Seifert blocks along the fibre

The fibre coordinate of the pants may be turned by a map of the pants to the circle.  When its
degrees `k i` at the three ends have sum zero, the blocks become blocks of the same manifold with
`α i - k i β i` and `a i - k i b i` in place of `α i` and `a i`.

## Main results

* `FloerTheory.PoincareTopology.blocks_twist`: the new blocks.
-/

open Set Metric Function Filter Topology Manifold3
open scoped Manifold ContDiff
open Manifold3.SeifertBlocks (domain ring)

noncomputable section

namespace FloerTheory.PoincareTopology

/-- The unit vector of a complex number, as a complex number. -/
def direction (w : ℂ) : ℂ := (‖w‖⁻¹ : ℝ) • w

/-- The direction of a positive multiple of a point of the unit circle. -/
theorem direction_ofReal_mul {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    direction ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [direction, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

/-- Directions have norm one. -/
theorem norm_direction {w : ℂ} (hw : w ≠ 0) : ‖direction w‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- The direction is smooth away from zero. -/
theorem contDiffAt_direction {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ direction w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

/-- A cut-off which is one on the circles round `0` and zero beyond `3/8`. -/
def cutInner (z : ℂ) : ℝ := Real.smoothTransition ((9 / 64 - Complex.normSq z) * 64)

/-- A cut-off which is one on the circles round the outer end and zero within `5/4`. -/
def cutOuter (z : ℂ) : ℝ := Real.smoothTransition ((Complex.normSq z - 25 / 16) * 4)

/-- The square of the norm is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ Complex.normSq := by
  have h : ContDiff ℝ ∞ fun z : ℂ => z.re * z.re + z.im * z.im :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  rw [show (fun z : ℂ => z.re * z.re + z.im * z.im) = fun z => Complex.normSq z from
    funext fun z => (Complex.normSq_apply z).symm] at h
  exact h

/-- The inner cut-off is smooth. -/
theorem contDiff_cutInner : ContDiff ℝ ∞ cutInner :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_normSq).mul contDiff_const)

/-- The outer cut-off is smooth. -/
theorem contDiff_cutOuter : ContDiff ℝ ∞ cutOuter :=
  Real.smoothTransition.contDiff.comp ((contDiff_normSq.sub contDiff_const).mul contDiff_const)

/-- The inner cut-off vanishes from the norm `3/8` on. -/
theorem cutInner_eq_zero {z : ℂ} (h : 3 / 8 ≤ ‖z‖) : cutInner z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [Complex.normSq_eq_norm_sq]; nlinarith)

/-- The inner cut-off is one on the small circles. -/
theorem cutInner_eq_one {z : ℂ} (h : 8 * ‖z‖ ^ 2 ≤ 1) : cutInner z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [Complex.normSq_eq_norm_sq]; linarith)

/-- The outer cut-off vanishes up to the norm `5/4`. -/
theorem cutOuter_eq_zero {z : ℂ} (h : ‖z‖ ≤ 5 / 4) : cutOuter z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z])

/-- The outer cut-off is one from the norm `3/2` on. -/
theorem cutOuter_eq_one {z : ℂ} (h : 3 / 2 ≤ ‖z‖) : cutOuter z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [Complex.normSq_eq_norm_sq]; nlinarith)

/-- The vector which turns once round `0`, and not round the third end. -/
def innerVector (z : ℂ) : ℂ :=
  ((1 - cutInner (z - (3 / 4 : ℝ))) : ℂ) * z + (cutInner (z - (3 / 4 : ℝ)) : ℂ)

/-- The vector which turns once round `3/4`, and not round `0`. -/
def thirdVector (z : ℂ) : ℂ :=
  ((1 - cutInner z) : ℂ) * (z - ((3 / 4 * (1 - cutOuter z) : ℝ) : ℂ)) - (cutInner z : ℂ)

/-- The first vector has no zero on the pants. -/
theorem innerVector_ne_zero {z : ℂ} (hz : z ∈ domain) : innerVector z ≠ 0 := fun h => by
  rcases le_or_gt (3 / 8) ‖z - ((3 / 4 : ℝ) : ℂ)‖ with h1 | h1
  · rw [innerVector, cutInner_eq_zero h1] at h
    exact hz.2 (Or.inl (by simpa using h))
  · have hre := (Complex.abs_re_le_norm (z - ((3 / 4 : ℝ) : ℂ))).trans_lt h1
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at hre
    have h0 := congrArg Complex.re h
    simp [innerVector] at h0
    have e0 := Real.smoothTransition.nonneg ((9 / 64 - Complex.normSq (z - ((3 / 4 : ℝ) : ℂ))) * 64)
    have e1 := Real.smoothTransition.le_one ((9 / 64 - Complex.normSq (z - ((3 / 4 : ℝ) : ℂ))) * 64)
    push_cast at e0 e1
    simp only [cutInner] at h0
    nlinarith

/-- The second vector has no zero on the pants. -/
theorem thirdVector_ne_zero {z : ℂ} (hz : z ∈ domain) : thirdVector z ≠ 0 := fun h => by
  rcases le_or_gt (3 / 8) ‖z‖ with h1 | h1
  · rw [thirdVector, cutInner_eq_zero h1] at h
    have hz' : z = ((3 / 4 * (1 - cutOuter z) : ℝ) : ℂ) := by
      simp at h
      push_cast
      linear_combination h
    have hc := Real.smoothTransition.nonneg ((Complex.normSq z - 25 / 16) * 4)
    have hc' := Real.smoothTransition.le_one ((Complex.normSq z - 25 / 16) * 4)
    change 0 ≤ cutOuter z at hc
    change cutOuter z ≤ 1 at hc'
    have hn : ‖z‖ ≤ 5 / 4 := by
      rw [hz', Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      linarith
    rw [cutOuter_eq_zero hn] at hz'
    exact hz.2 (Or.inr (by simpa using hz'))
  · have hre := (Complex.abs_re_le_norm z).trans_lt h1
    rw [abs_lt] at hre
    rw [thirdVector, cutOuter_eq_zero (h1.le.trans (by norm_num))] at h
    have h0 := congrArg Complex.re h
    simp at h0
    have e0 := Real.smoothTransition.nonneg ((9 / 64 - Complex.normSq z) * 64)
    have e1 := Real.smoothTransition.le_one ((9 / 64 - Complex.normSq z) * 64)
    simp only [cutInner] at h0
    nlinarith

/-- The map to the circle with degrees `-k₁ - k₂`, `k₁`, `k₂` at the three ends. -/
def turnMap (k₁ k₂ : ℤ) (z : ℂ) : ℂ :=
  direction (innerVector z) ^ (-k₁) *
    (direction (thirdVector z) * Complex.exp (((Real.pi * cutInner z : ℝ) : ℂ) * Complex.I)) ^ (-k₂)

/-- The turning map has norm one. -/
theorem norm_turnMap (k₁ k₂ : ℤ) {z : ℂ} (hz : z ∈ domain) : ‖turnMap k₁ k₂ z‖ = 1 := by
  simp only [turnMap, norm_mul, norm_zpow, norm_direction (innerVector_ne_zero hz),
    norm_direction (thirdVector_ne_zero hz), Complex.norm_exp_ofReal_mul_I, one_mul, one_zpow]

/-- The turning map is smooth on the pants. -/
theorem contDiffAt_turnMap (k₁ k₂ : ℤ) {z : ℂ} (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ (turnMap k₁ k₂) z := by
  have hreal : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun z => (f z : ℂ) := fun f hf =>
    Complex.ofRealCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ fun z : ℂ => cutInner (z - ((3 / 4 : ℝ) : ℂ)) :=
    contDiff_cutInner.comp (contDiff_id.sub contDiff_const)
  have h1 : ContDiff ℝ ∞ innerVector :=
    ((contDiff_const.sub (hreal _ hi)).mul contDiff_id).add (hreal _ hi)
  have h2 : ContDiff ℝ ∞ thirdVector :=
    ((contDiff_const.sub (hreal _ contDiff_cutInner)).mul (contDiff_id.sub
      (hreal _ (contDiff_const.mul (contDiff_const.sub contDiff_cutOuter))))).sub
      (hreal _ contDiff_cutInner)
  have he : ContDiff ℝ ∞ fun z => Complex.exp (((Real.pi * cutInner z : ℝ) : ℂ) * Complex.I) :=
    ((hreal _ (contDiff_const.mul contDiff_cutInner)).mul contDiff_const).cexp
  have hd1 := norm_direction (innerVector_ne_zero hz)
  have hd2 := norm_direction (thirdVector_ne_zero hz)
  have hzpow : ∀ (w : ℂ) (n : ℤ), w ≠ 0 → ContDiffAt ℝ ∞ (fun y : ℂ => y ^ n) w := by
    intro w n hw
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simp only [zpow_natCast]
      exact contDiffAt_id.pow m
    · simp only [zpow_neg, zpow_natCast]
      exact (contDiffAt_id.pow m).inv (pow_ne_zero _ hw)
  have ha : ContDiffAt ℝ ∞ (fun y => direction (innerVector y)) z :=
    (contDiffAt_direction (innerVector_ne_zero hz)).comp z h1.contDiffAt
  have hb : ContDiffAt ℝ ∞ (fun y => direction (thirdVector y) *
      Complex.exp (((Real.pi * cutInner y : ℝ) : ℂ) * Complex.I)) z :=
    ((contDiffAt_direction (thirdVector_ne_zero hz)).comp z h2.contDiffAt).mul he.contDiffAt
  exact ((hzpow _ _ (norm_ne_zero_iff.1 (by rw [hd1]; norm_num))).comp z ha).mul
    (ContDiffAt.comp (g := fun w : ℂ => w ^ (-k₂)) z (hzpow _ _
      (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hd2]; norm_num)) (Complex.exp_ne_zero _))) hb)

/-- The value of the turning map where both vectors are known. -/
theorem turnMap_of_eq (k₁ k₂ : ℤ) {z : ℂ} {θ₁ θ₂ : ℝ}
    (h₁ : direction (innerVector z) = Complex.exp ((θ₁ : ℂ) * Complex.I))
    (h₂ : direction (thirdVector z) * Complex.exp (((Real.pi * cutInner z : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    turnMap k₁ k₂ z = Complex.exp (((-(k₁ : ℝ) * θ₁ - k₂ * θ₂ : ℝ) : ℂ) * Complex.I) := by
  rw [turnMap, h₁, h₂, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- On the circles round the ends the turning map is a power of the angle. -/
theorem turnMap_ring {k : Fin 3 → ℤ} (hk : k 0 + k 1 + k 2 = 0) (i : Fin 3) (u χ : ℝ) :
    turnMap (k 1) (k 2) (ring i u χ) = Complex.exp (((k i : ℝ) * χ : ℝ) * Complex.I) := by
  obtain ⟨hρ, -⟩ := SeifertBlocks.innerRadius_mem u
  have hρ2 := SeifertBlocks.eight_mul_innerRadius_sq_lt u
  obtain ⟨hR, -⟩ := SeifertBlocks.outerRadius_mem u
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hneg : -(χ : ℂ) * Complex.I = ((-χ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hone : (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp
  have hdone : direction 1 = 1 ∧ direction (-1) = -1 := by simp [direction]
  fin_cases i
  · obtain ⟨z, hz⟩ : ∃ z, z = (SeifertBlocks.outerRadius u : ℂ) *
        Complex.exp ((χ : ℂ) * Complex.I) := ⟨_, rfl⟩
    change turnMap _ _ ((SeifertBlocks.outerRadius u : ℂ) *
      Complex.exp ((χ : ℂ) * Complex.I)) = _
    rw [← hz]
    have hn : ‖z‖ = SeifertBlocks.outerRadius u := by
      rw [hz]; exact SeifertBlocks.norm_mul_exp (by linarith) _
    have hs : 3 / 8 ≤ ‖z - ((3 / 4 : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le z ((3 / 4 : ℝ) : ℂ)
      rw [h34] at this
      linarith
    have hd : direction z = Complex.exp ((χ : ℂ) * Complex.I) := by
      rw [hz]; exact direction_ofReal_mul (by linarith) χ
    have e0 : cutInner z = 0 := cutInner_eq_zero (by linarith)
    rw [turnMap_of_eq (θ₁ := χ) (θ₂ := χ) _ _
      (by rw [innerVector, cutInner_eq_zero hs]; simp [hd])
      (by rw [thirdVector, e0, cutOuter_eq_one (by linarith)]; simp [hd])]
    congr 3
    have : (k 0 : ℝ) = -(k 1 : ℝ) - k 2 := by exact_mod_cast (by linarith : k 0 = -k 1 - k 2)
    simp only [Fin.zero_eta, this]
    ring
  · obtain ⟨z, hz⟩ : ∃ z, z = (SeifertBlocks.innerRadius u : ℂ) *
        Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    change turnMap _ _ ((SeifertBlocks.innerRadius u : ℂ) *
      Complex.exp (-(χ : ℂ) * Complex.I)) = _
    rw [hneg, ← hz]
    have hn : ‖z‖ = SeifertBlocks.innerRadius u := by
      rw [hz]; exact SeifertBlocks.norm_mul_exp hρ.le _
    have hs : 3 / 8 ≤ ‖z - ((3 / 4 : ℝ) : ℂ)‖ := by
      have := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) z
      rw [h34, norm_sub_rev] at this
      nlinarith
    have hd : direction z = Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) := by
      rw [hz]; exact direction_ofReal_mul hρ _
    have e1 : cutInner z = 1 := cutInner_eq_one (by rw [hn]; linarith)
    rw [turnMap_of_eq (θ₁ := -χ) (θ₂ := 0) _ _
      (by rw [innerVector, cutInner_eq_zero hs]; simp [hd])
      (by rw [thirdVector, e1, ← hone]; simp [hdone.2, Complex.exp_pi_mul_I])]
    congr 3
    simp only [Fin.mk_one]
    ring
  · obtain ⟨z, hz⟩ : ∃ z, z = ((3 / 4 : ℝ) : ℂ) + (SeifertBlocks.innerRadius u : ℂ) *
        Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
    change turnMap _ _ (((3 / 4 : ℝ) : ℂ) + (SeifertBlocks.innerRadius u : ℂ) *
      Complex.exp (-(χ : ℂ) * Complex.I)) = _
    rw [hneg, ← hz]
    have hz' : z - ((3 / 4 : ℝ) : ℂ) = (SeifertBlocks.innerRadius u : ℂ) *
        Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) := by rw [hz, add_sub_cancel_left]
    have hn : ‖z - ((3 / 4 : ℝ) : ℂ)‖ = SeifertBlocks.innerRadius u := by
      rw [hz']; exact SeifertBlocks.norm_mul_exp hρ.le _
    have hlo : 3 / 8 ≤ ‖z‖ := by
      have := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) z
      rw [h34, norm_sub_rev] at this
      nlinarith
    have hhi : ‖z‖ ≤ 5 / 4 := by
      have := norm_sub_norm_le z ((3 / 4 : ℝ) : ℂ)
      rw [h34] at this
      nlinarith
    have hd : direction (z - ((3 / 4 : ℝ) : ℂ)) = Complex.exp (((-χ : ℝ) : ℂ) * Complex.I) := by
      rw [hz']; exact direction_ofReal_mul hρ _
    have e0 : cutInner z = 0 := cutInner_eq_zero hlo
    have e1 : cutInner (z - ((3 / 4 : ℝ) : ℂ)) = 1 := cutInner_eq_one (by rw [hn]; linarith)
    rw [turnMap_of_eq (θ₁ := 0) (θ₂ := -χ) _ _
      (by rw [innerVector, e1, ← hone]; simp [hdone.1])
      (by rw [thirdVector, e0, cutOuter_eq_zero hhi, sub_zero, mul_one]
          simp only [Complex.ofReal_zero, sub_zero, one_mul, hd]
          simp)]
    congr 3
    simp only [Fin.reduceFinMk]
    ring

/-- Adding a real function of the second coordinate to the first keeps the orientation. -/
theorem preservesAt_addFst {f : ℂ → ℝ} {x : ℝ × ℂ} (hf : DifferentiableAt ℝ f x.2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun y => (y.1 + f y.2, y.2)) x := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have hd : HasFDerivAt (fun y : ℝ × ℂ => (y.1 + f y.2, y.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ + (fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    (hasFDerivAt_fst.add (hf.hasFDerivAt.comp x hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  refine lt_of_lt_of_eq one_pos ?_
  change _ = LinearMap.det ((_ : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **Blocks with the fibre coordinate of the pants turned.** -/
theorem blocks_twist (B : SeifertBlocks o α β a b) {k : Fin 3 → ℤ} (hk : k 0 + k 1 + k 2 = 0) :
    Nonempty (SeifertBlocks o (fun i => α i - k i * β i) β (fun i => a i - k i * b i) b) := by
  set g := turnMap (k 1) (k 2)
  set f : ℂ → ℝ := fun z => Complex.arg (g z)
  have harg : ∀ {z}, z ∈ domain → Complex.exp ((f z : ℂ) * Complex.I) = g z := fun {z} hz => by
    have h := Complex.norm_mul_exp_arg_mul_I (g z)
    rwa [norm_turnMap _ _ hz, Complex.ofReal_one, one_mul] at h
  have hmod : ∀ {φ φ' : ℝ}, Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((φ' : ℂ) * Complex.I) →
      ∃ l : ℤ, φ - φ' = l * (2 * Real.pi) := fun {φ φ'} h => by
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨l, ?_⟩
    have h' := congrArg Complex.im hl
    simp at h'
    linarith
  set Pn : ℝ × ℂ → M := fun x => B.pants (x.1 + f x.2, x.2)
  -- a smooth branch at each point
  have hloc : ∀ x : ℝ × ℂ, x.2 ∈ domain → ∃ f₀ : ℂ → ℝ, ContDiffAt ℝ ∞ f₀ x.2 ∧
      Pn =ᶠ[𝓝 x] fun y => B.pants (y.1 + f₀ y.2, y.2) := by
    intro x hx
    have hg0 : g x.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_turnMap _ _ hx]; norm_num)
    refine ⟨fun z => f x.2 + Complex.arg (g z / g x.2), ?_, ?_⟩
    · have hl : ContDiffAt ℝ ∞ Complex.log (g x.2 / g x.2) :=
        ((Complex.contDiffAt_log (n := ∞) (by rw [div_self hg0]; exact Complex.one_mem_slitPlane))
          ).restrict_scalars ℝ
      have hq : ContDiffAt ℝ ∞ (fun z => g z / g x.2) x.2 := by
        simp only [div_eq_mul_inv]
        exact (contDiffAt_turnMap (k 1) (k 2) hx).mul contDiffAt_const
      have harg₀ : ContDiffAt ℝ ∞ Complex.arg (g x.2 / g x.2) := by
        have h := Complex.imCLM.contDiff.contDiffAt.comp _ hl
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun w => (Complex.log_im w).symm)
      exact contDiffAt_const.add (ContDiffAt.comp (g := Complex.arg) x.2 harg₀ hq)
    · filter_upwards [(isOpen_univ.prod SeifertBlocks.isOpen_domain).mem_nhds
        (⟨mem_univ _, hx⟩ : x ∈ (univ : Set ℝ) ×ˢ domain)] with y hy
      refine (B.pants_eq_iff _ _ _ _ hy.2 hy.2).2 ⟨rfl, ?_⟩
      obtain ⟨l, hl⟩ := hmod (φ := f y.2) (φ' := f x.2 + Complex.arg (g y.2 / g x.2)) (by
        have h := Complex.norm_mul_exp_arg_mul_I (g y.2 / g x.2)
        rw [norm_div, norm_turnMap _ _ hy.2, norm_turnMap _ _ hx, div_one, Complex.ofReal_one,
          one_mul] at h
        rw [harg hy.2, Complex.ofReal_add, add_mul, Complex.exp_add, harg hx, h,
          mul_div_cancel₀ _ hg0])
      exact ⟨l, by linarith⟩
  refine ⟨{
    pants := Pn
    torus := B.torus
    det := fun i => by linear_combination B.det i
    contMDiffOn_pants := fun x hx => ?_
    preservesAt_pants := fun x hx => ?_
    pants_eq_iff := fun φ φ' z z' hz hz' => ?_
    contMDiff_torus := B.contMDiff_torus
    preserves_torus := B.preserves_torus
    torus_eq_iff := B.torus_eq_iff
    torus_exp := fun i t u θ => ?_
    torus_zero_ne := fun i t φ z hz => B.torus_zero_ne i t _ z hz
    cover := fun m => ?_ }⟩
  · obtain ⟨f₀, hf₀, he⟩ := hloc x hx.2
    refine (ContMDiffAt.congr_of_eventuallyEq ?_ he).contMDiffWithinAt
    have hmem : (x.1 + f₀ x.2, x.2) ∈ (univ : Set ℝ) ×ˢ domain := ⟨mem_univ _, hx.2⟩
    exact (B.contMDiffOn_pants.contMDiffAt
      ((isOpen_univ.prod SeifertBlocks.isOpen_domain).mem_nhds hmem)).comp x
      ((contDiffAt_fst.add (hf₀.comp x contDiffAt_snd)).prodMk contDiffAt_snd).contMDiffAt
  · obtain ⟨f₀, hf₀, he⟩ := hloc x hx.2
    have hmem : (x.1 + f₀ x.2, x.2) ∈ (univ : Set ℝ) ×ˢ domain := ⟨mem_univ _, hx.2⟩
    exact (Manifold.Orientation.PreservesAt.comp (g := B.pants)
      (f := fun y : ℝ × ℂ => (y.1 + f₀ y.2, y.2)) (B.preservesAt_pants _ hmem)
      (preservesAt_addFst (hf₀.differentiableAt (by simp)))
      ((B.contMDiffOn_pants.contMDiffAt
        ((isOpen_univ.prod SeifertBlocks.isOpen_domain).mem_nhds hmem)).mdifferentiableAt (by simp))
      (((contDiffAt_fst.add (hf₀.comp x contDiffAt_snd)).prodMk
        contDiffAt_snd).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq he.symm
  · rw [B.pants_eq_iff _ _ _ _ hz hz']
    constructor
    · rintro ⟨rfl, l, hl⟩
      exact ⟨rfl, l, by linarith⟩
    · rintro ⟨rfl, l, hl⟩
      exact ⟨rfl, l, by linarith⟩
  · rw [B.torus_exp]
    set χ : ℝ := (β i : ℝ) * θ + (b i : ℝ) * t with hχ
    obtain ⟨l, hl⟩ := hmod (φ := f (ring i u χ)) (φ' := (k i : ℝ) * χ)
      (by rw [harg (SeifertBlocks.ring_mem_domain i u χ), ← turnMap_ring hk i u χ])
    refine (B.pants_eq_iff _ _ _ _ (SeifertBlocks.ring_mem_domain i u χ)
      (SeifertBlocks.ring_mem_domain i u χ)).2 ⟨rfl, -l, ?_⟩
    push_cast
    linear_combination -hl + (k i : ℝ) * hχ
  · rcases B.cover m with ⟨φ, z, hz, h⟩ | h
    · exact Or.inl ⟨φ - f z, z, hz, by simpa [Pn] using h⟩
    · exact Or.inr h

end FloerTheory.PoincareTopology

end
