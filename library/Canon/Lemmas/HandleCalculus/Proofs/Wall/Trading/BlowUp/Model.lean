/-
The model of a field on a blown-up four-space.
-/
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The model of a blown-up field

Four-space has coordinates `(z, w)` and the height is the real part of `w`.  The two maps
`(u, z) ↦ (z, u z)` and `(s, w) ↦ (s w, w)` are the charts of its blowing up at the origin.  The
field `(B z w̄, A)`, with `A` real and positive, is vertical off a small ball and lifts smoothly
to both charts; near the origin of the first it is the linear field `(z̄, ū)`, with a saddle of
index two, and the second has no critical point of the height.  The field commutes with the
rotations of `z` and keeps the imaginary part of `w`.

## Main definitions

* `HandleCalculus.Wall.BlowUp.collapseA`, `collapseB`: the two charts.
* `HandleCalculus.Wall.BlowUp.field`, `liftA`, `liftB`: the field and its lifts.
* `HandleCalculus.Wall.BlowUp.saddle`: the coordinates of the box at the saddle.
-/

open Set Function Filter Topology Real Complex
open scoped ContDiff ComplexConjugate

noncomputable section

namespace HandleCalculus.Wall.BlowUp

/-- Four-space in two complex coordinates. -/
abbrev C2 : Type := ℂ × ℂ

/-- The chart `(s, w) ↦ (s w, w)`. -/
def collapseA (p : C2) : C2 := (p.1 * p.2, p.2)

/-- The chart `(u, z) ↦ (z, u z)`. -/
def collapseB (p : C2) : C2 := (p.2, p.1 * p.2)

/-- The squared length. -/
def rad (q : C2) : ℝ := normSq q.1 + normSq q.2

/-- The cut-off: `1` up to `1 / 16`, `0` from `1 / 8`. -/
def bump (r : ℝ) : ℝ := smoothTransition (2 - 16 * r)

/-- The factor which makes the field linear at the saddle. -/
def stretch (x : ℝ) : ℝ := 1 + smoothTransition (2 - 4 * x) * x

/-- The speed of the height along the field. -/
def rise (q : C2) : ℝ :=
  bump (rad q) * stretch (normSq q.2 / normSq q.1) * ((normSq q.1 ^ 2 + normSq q.2) / rad q) +
    (1 - bump (rad q))

/-- The field downstairs. -/
def field (q : C2) : C2 :=
  (((bump (rad q) * stretch (normSq q.2 / normSq q.1) / rad q : ℝ) : ℂ) * (q.1 * conj q.2),
    (rise q : ℂ))

/-- The common factor of the lift to the chart `(u, z)`. -/
def factorB (p : C2) : ℝ :=
  bump (normSq p.2 * (1 + normSq p.1)) * (stretch (normSq p.1) / (1 + normSq p.1))

/-- The lift of the field to the chart `(u, z)`. -/
def liftB (p : C2) : C2 :=
  ((factorB p : ℂ) * conj p.2 + ((1 - bump (normSq p.2 * (1 + normSq p.1)) : ℝ) : ℂ) / p.2,
    (factorB p : ℂ) * conj p.1)

/-- The common factor of the lift to the chart `(s, w)`. -/
def factorA (p : C2) : ℝ :=
  bump (normSq p.2 * (1 + normSq p.1)) * (stretch (1 / normSq p.1) / (1 + normSq p.1))

/-- The lift of the field to the chart `(s, w)`. -/
def liftA (p : C2) : C2 :=
  (-((factorA p * normSq p.1 ^ 2 : ℝ) : ℂ) * (p.1 * conj p.2) -
      ((1 - bump (normSq p.2 * (1 + normSq p.1)) : ℝ) : ℂ) / p.2 * p.1,
    ((factorA p * (normSq p.1 ^ 2 * normSq p.2 + 1) +
      (1 - bump (normSq p.2 * (1 + normSq p.1))) : ℝ) : ℂ))

/-- The cut-off lies between zero and one. -/
theorem bump_mem (r : ℝ) : 0 ≤ bump r ∧ bump r ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The cut-off is one near the origin. -/
theorem bump_eq_one {r : ℝ} (h : r ≤ 1 / 16) : bump r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The cut-off vanishes far from the origin. -/
theorem bump_eq_zero {r : ℝ} (h : 1 / 8 ≤ r) : bump r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The factor is at least one. -/
theorem one_le_stretch {x : ℝ} (h : 0 ≤ x) : 1 ≤ stretch x :=
  le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) h)

/-- The factor near zero. -/
theorem stretch_of_le {x : ℝ} (h : x ≤ 1 / 4) : stretch x = 1 + x := by
  rw [stretch, smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The factor far from zero. -/
theorem stretch_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : stretch x = 1 := by
  rw [stretch, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- The cut-off is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The factor is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  contDiff_const.add
    ((smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      contDiff_id)

/-- The squared modulus is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ (normSq : ℂ → ℝ) := by
  rw [show (normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
  exact contDiff_norm_sq ℝ

/-- The squared radius of a point of the chart `(u, z)`. -/
theorem rad_collapseB (p : C2) : rad (collapseB p) = normSq p.2 * (1 + normSq p.1) := by
  simp only [rad, collapseB, map_mul]
  ring

/-- The squared radius of a point of the chart `(s, w)`. -/
theorem rad_collapseA (p : C2) : rad (collapseA p) = normSq p.2 * (1 + normSq p.1) := by
  simp only [rad, collapseA, map_mul]
  ring

/-- The cut-off read in either chart is smooth. -/
theorem contDiff_bumpChart : ContDiff ℝ ∞ fun p : C2 => bump (normSq p.2 * (1 + normSq p.1)) :=
  contDiff_bump.comp ((contDiff_normSq.comp contDiff_snd).mul
    (contDiff_const.add (contDiff_normSq.comp contDiff_fst)))

/-- A real factor followed by division is smooth where the divisor is not zero, and where the
factor vanishes identically. -/
theorem contDiff_ofReal_div {f : C2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ p : C2, p.2 = 0 → f =ᶠ[𝓝 p] 0) :
    ContDiff ℝ ∞ fun p : C2 => ((f p : ℝ) : ℂ) / p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((h0 p hp).mono fun x hx => by simp [hx])
  · simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf.contDiffAt).mul
      (contDiffAt_snd.inv hp)

/-- Near the line `z = 0` of either chart the cut-off is one. -/
theorem bumpChart_eventuallyEq {p : C2} (hp : p.2 = 0) :
    (fun x : C2 => 1 - bump (normSq x.2 * (1 + normSq x.1))) =ᶠ[𝓝 p] 0 := by
  have hc : ContinuousAt (fun x : C2 => normSq x.2 * (1 + normSq x.1)) p := by fun_prop
  filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds
    (show normSq p.2 * (1 + normSq p.1) < 1 / 16 by simp [hp]))] with x hx
  simp [bump_eq_one (le_of_lt hx)]

/-- The factor of the second chart is smooth. -/
theorem contDiff_factorA : ContDiff ℝ ∞ factorA := by
  refine contDiff_bumpChart.mul (ContDiff.div ?_
    (contDiff_const.add (contDiff_normSq.comp contDiff_fst)) fun p =>
      (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg p.1)).ne')
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.1 = 0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_normSq.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show normSq p.1 < 2 by simp [hp]))] with x (hx : normSq x.1 < 2)
    rcases (normSq_nonneg x.1).eq_or_lt with h | h
    · simp [← h, stretch]
    · exact stretch_of_ge ((div_le_div_iff₀ two_pos h).2 (by linarith))
  · exact contDiff_stretch.contDiffAt.comp p (contDiffAt_const.div
      (contDiff_normSq.comp contDiff_fst).contDiffAt (by simpa using hp))

/-- The factor of the first chart is smooth. -/
theorem contDiff_factorB : ContDiff ℝ ∞ factorB :=
  contDiff_bumpChart.mul ((contDiff_stretch.comp (contDiff_normSq.comp contDiff_fst)).div
    (contDiff_const.add (contDiff_normSq.comp contDiff_fst)) fun p =>
      (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg p.1)).ne')

/-- The lift to the first chart is smooth. -/
theorem contDiff_liftB : ContDiff ℝ ∞ liftB :=
  (((Complex.ofRealCLM.contDiff.comp contDiff_factorB).mul
      (Complex.conjCLE.contDiff.comp contDiff_snd)).add
    (contDiff_ofReal_div (contDiff_const.sub contDiff_bumpChart)
      fun _ hp => bumpChart_eventuallyEq hp)).prodMk
    ((Complex.ofRealCLM.contDiff.comp contDiff_factorB).mul
      (Complex.conjCLE.contDiff.comp contDiff_fst))

/-- The lift to the second chart is smooth. -/
theorem contDiff_liftA : ContDiff ℝ ∞ liftA :=
  ((((Complex.ofRealCLM.contDiff.comp
      (contDiff_factorA.mul ((contDiff_normSq.comp contDiff_fst).pow 2))).neg).mul
      (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd))).sub
    ((contDiff_ofReal_div (contDiff_const.sub contDiff_bumpChart)
      fun _ hp => bumpChart_eventuallyEq hp).mul contDiff_fst)).prodMk
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_factorA.mul ((((contDiff_normSq.comp contDiff_fst).pow 2).mul
        (contDiff_normSq.comp contDiff_snd)).add contDiff_const)).add
      (contDiff_const.sub contDiff_bumpChart)))

/-- The differential of the first chart. -/
theorem fderiv_collapseB (p v : C2) :
    fderiv ℝ collapseB p v = (v.2, p.1 * v.2 + p.2 * v.1) := by
  have h : HasFDerivAt collapseB _ p := (hasFDerivAt_snd (𝕜 := ℝ)).prodMk
    ((hasFDerivAt_fst (𝕜 := ℝ)).mul' (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [h.fderiv]
  simp [mul_comm]

/-- The differential of the second chart. -/
theorem fderiv_collapseA (p v : C2) :
    fderiv ℝ collapseA p v = (p.1 * v.2 + p.2 * v.1, v.2) := by
  have h : HasFDerivAt collapseA _ p := ((hasFDerivAt_fst (𝕜 := ℝ)).mul'
    (hasFDerivAt_snd (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
  rw [h.fderiv]
  simp [mul_comm]

/-- The first lift covers the field. -/
theorem fderiv_collapseB_liftB {p : C2} (hp : p.2 ≠ 0) :
    fderiv ℝ collapseB p (liftB p) = field (collapseB p) := by
  obtain ⟨u, z⟩ := p
  have hz : (0 : ℝ) < normSq z := normSq_pos.2 hp
  have hu : 0 < 1 + normSq u := add_pos_of_pos_of_nonneg one_pos (normSq_nonneg u)
  rw [fderiv_collapseB]
  simp only [field, rise, rad_collapseB, liftB, factorB]
  simp only [collapseB, map_mul]
  rw [mul_div_cancel_right₀ _ hz.ne']
  refine Prod.ext ?_ ?_
  · push_cast
    rw [← Complex.mul_conj z]
    have hu' : ((1 : ℂ) + (normSq u : ℂ)) ≠ 0 := by exact_mod_cast hu.ne'
    have hcz : conj z ≠ 0 := by simpa using hp
    have hzz : (z : ℂ) ≠ 0 := hp
    field_simp
  · push_cast
    have hu' : ((1 : ℂ) + (normSq u : ℂ)) ≠ 0 := by exact_mod_cast hu.ne'
    have hz' : (normSq z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    field_simp
    rw [← Complex.mul_conj u, ← Complex.mul_conj z]
    ring

/-- The second lift covers the field. -/
theorem fderiv_collapseA_liftA {p : C2} (hp : p.2 ≠ 0) :
    fderiv ℝ collapseA p (liftA p) = field (collapseA p) := by
  obtain ⟨s, w⟩ := p
  have hw : (0 : ℝ) < normSq w := normSq_pos.2 hp
  have hs : 0 < 1 + normSq s := add_pos_of_pos_of_nonneg one_pos (normSq_nonneg s)
  rw [fderiv_collapseA]
  simp only [field, rise, rad_collapseA, liftA, factorA]
  simp only [collapseA, map_mul]
  rw [div_mul_cancel_right₀ hw.ne', inv_eq_one_div]
  have hs' : ((1 : ℂ) + (normSq s : ℂ)) ≠ 0 := by exact_mod_cast hs.ne'
  have hw' : (normSq w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  refine Prod.ext ?_ ?_
  · push_cast
    field_simp
    rw [← Complex.mul_conj w]
    ring
  · push_cast
    field_simp

/-- The height rises along the field off the origin. -/
theorem rise_pos {q : C2} (hq : q ≠ 0) : 0 < rise q := by
  have h1 := normSq_nonneg q.1
  have h2 := normSq_nonneg q.2
  have hn : 0 < (normSq q.1 ^ 2 + normSq q.2) / rad q := by
    by_cases h : q.1 = 0
    · have h' : 0 < normSq q.2 := normSq_pos.2 fun h' => hq (Prod.ext h h')
      exact div_pos (by positivity) (by rw [rad]; linarith)
    · have h' : 0 < normSq q.1 := normSq_pos.2 h
      exact div_pos (by positivity) (by rw [rad]; linarith)
  obtain ⟨hb, hb'⟩ := bump_mem (rad q)
  have hs := one_le_stretch (div_nonneg h2 h1)
  rw [rise]
  rcases hb.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos h (one_pos.trans_le hs)) hn) (by linarith)

/-- The height rises at a rate bounded below where it is negative. -/
theorem le_rise {q : C2} (hq : q.2.re < 0) : min 1 (8 * q.2.re ^ 2) ≤ rise q := by
  have h1 := normSq_nonneg q.1
  have h2 : q.2.re ^ 2 ≤ normSq q.2 := by
    rw [normSq_apply]
    nlinarith
  have hr : 0 < rad q := by rw [rad]; nlinarith
  obtain ⟨hb, hb'⟩ := bump_mem (rad q)
  set m := min 1 (8 * q.2.re ^ 2)
  rw [rise]
  rcases le_or_gt (1 / 8) (rad q) with h | h
  · rw [bump_eq_zero h]
    simp [m]
  · have hn : 8 * q.2.re ^ 2 ≤ (normSq q.1 ^ 2 + normSq q.2) / rad q := by
      rw [le_div_iff₀ hr]
      nlinarith
    have hs := one_le_stretch (div_nonneg (normSq_nonneg q.2) h1)
    have hm := (min_le_right 1 (8 * q.2.re ^ 2)).trans hn
    have hm' : m ≤ stretch (normSq q.2 / normSq q.1) * ((normSq q.1 ^ 2 + normSq q.2) / rad q) :=
      hm.trans (le_mul_of_one_le_left (le_trans (by positivity) hn) hs)
    have hm1 : m ≤ 1 := min_le_left _ _
    rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hm' hb, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 hb')]

/-- The field is vertical off the small ball. -/
theorem field_of_le {q : C2} (hq : 1 / 8 ≤ rad q) : field q = (0, 1) := by
  simp [field, rise, bump_eq_zero hq]

/-- The rotation of the first coordinate. -/
def rotate (θ : _root_.Circle) (q : C2) : C2 := ((θ : ℂ) * q.1, q.2)

/-- The field commutes with the rotations. -/
theorem field_rotate (θ : _root_.Circle) (q : C2) : field (rotate θ q) = rotate θ (field q) := by
  have h : normSq ((θ : ℂ) * q.1) = normSq q.1 := by
    rw [map_mul, _root_.Circle.normSq_coe, one_mul]
  simp only [field, rise, rotate, rad, h]
  refine Prod.ext ?_ rfl
  ring

/-- Near the saddle the first lift is linear. -/
theorem liftB_eq_linear {p : C2} (hu : normSq p.1 ≤ 1 / 4) (hz : normSq p.2 ≤ 1 / 32) :
    liftB p = (conj p.2, conj p.1) := by
  have h1 : normSq p.2 * (1 + normSq p.1) ≤ 1 / 16 := by
    nlinarith [normSq_nonneg p.1, normSq_nonneg p.2]
  have hf : factorB p = 1 := by
    rw [factorB, bump_eq_one h1, stretch_of_le hu, one_mul,
      div_self (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg p.1)).ne']
  simp [liftB, hf, bump_eq_one h1]

/-- The height rises along the first lift off the saddle. -/
theorem height_liftB_pos {p : C2} (hp : p ≠ 0) :
    0 < (p.1 * (liftB p).2 + p.2 * (liftB p).1).re := by
  by_cases hz : p.2 = 0
  · have hu : 0 < normSq p.1 := normSq_pos.2 fun h => hp (Prod.ext h hz)
    have hs := one_le_stretch hu.le
    simp only [liftB, factorB, hz, map_zero, zero_mul, bump_eq_one (show (0 : ℝ) ≤ 1 / 16 by
      norm_num), one_mul]
    rw [mul_left_comm, Complex.mul_conj, add_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (div_pos (by linarith) (by linarith)) hu
  · have h := congrArg (fun q : C2 => q.2.re) (fderiv_collapseB_liftB hz)
    simp only [fderiv_collapseB, field, Complex.ofReal_re] at h
    rw [h]
    exact rise_pos fun h0 => hz (Prod.ext_iff.1 h0).1

/-- The height rises along the second lift. -/
theorem height_liftA_pos (p : C2) : 0 < (liftA p).2.re := by
  obtain ⟨hb, hb'⟩ := bump_mem (normSq p.2 * (1 + normSq p.1))
  have h1 := normSq_nonneg p.1
  have h2 := normSq_nonneg p.2
  have hs := one_le_stretch (x := 1 / normSq p.1) (by positivity)
  simp only [liftA, Complex.ofReal_re, factorA]
  rcases hb.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · refine add_pos_of_pos_of_nonneg (mul_pos (mul_pos h (div_pos (by linarith) (by linarith))) ?_)
      (by linarith)
    positivity

/-- The box at the saddle: the map to the chart `(u, z)` from the coordinates of the box, of which
the field contracts the first and expands the second. -/
def saddle : C2 ≃L[ℝ] C2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (conj (p.2 - p.1) / 32, (p.1 + p.2) / 32)
      invFun := fun q => (16 * (q.2 - conj q.1), 16 * (q.2 + conj q.1))
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub] <;> ring
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_ <;> simp [Complex.real_smul, Complex.conj_ofReal] <;> ring
      left_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> simp [map_div₀, map_ofNat] <;> ring
      right_inv := fun q => by
        refine Prod.ext ?_ ?_ <;> simp [map_mul, map_ofNat] <;> ring }

/-- The box in coordinates. -/
theorem saddle_apply (p : C2) : saddle p = (conj (p.2 - p.1) / 32, (p.1 + p.2) / 32) :=
  rfl

/-- In the coordinates of the box the first lift is the field `(-x, y)`: it contracts the first
coordinate and expands the second. -/
theorem liftB_saddle {p : C2} (hu : normSq (saddle p).1 ≤ 1 / 4)
    (hz : normSq (saddle p).2 ≤ 1 / 32) : liftB (saddle p) = saddle (-p.1, p.2) := by
  rw [liftB_eq_linear hu hz, saddle_apply, saddle_apply]
  refine Prod.ext ?_ ?_ <;> simp [map_div₀, map_ofNat] <;> ring

/-- Points of the box read downstairs. -/
theorem collapseB_saddle (p : C2) :
    collapseB (saddle p) = ((p.1 + p.2) / 32,
      (((normSq p.2 - normSq p.1) / 1024 : ℝ) : ℂ) +
        ((2 * (conj p.2 * p.1).im / 1024 : ℝ) : ℂ) * Complex.I) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
    simp [collapseB, saddle_apply, normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

end HandleCalculus.Wall.BlowUp

end
