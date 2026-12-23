/-
Fields of directions over the plane which avoid one direction inside and the opposite one outside.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Screw

/-!
# Fields of directions over the plane

Let `u` be a field of unit vectors of three-space over the plane which inside the unit disc is
nowhere the opposite of the first coordinate vector, outside nowhere this vector itself, and far
away its opposite. Up to homotopy it is determined by the winding number of its last two
coordinates along the unit circle.

## Main results

* `FurtherProofs.KuperbergFramed.hopfDir`: the direction with given homogeneous coordinates.
* `FurtherProofs.KuperbergFramed.IsDiscField`: the fields of directions.
* `FurtherProofs.KuperbergFramed.IsDiscField.exists_path`: the homotopy.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The direction of three-space with the homogeneous coordinates `c` and `p`. -/
def hopfDir (c p : ℂ) : VecThree :=
  (Complex.normSq c + Complex.normSq p)⁻¹ •
    !₂[Complex.normSq c - Complex.normSq p, 2 * (conj c * p).re, 2 * (conj c * p).im]

variable {c p : ℂ} {u : VecThree}

/-- The sum of the squares of the coordinates. -/
theorem normSq_add_pos (h : c ≠ 0 ∨ p ≠ 0) : 0 < Complex.normSq c + Complex.normSq p := by
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg p)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg c) (Complex.normSq_pos.2 h)

/-- Directions are unit vectors. -/
theorem norm_hopfDir (h : c ≠ 0 ∨ p ≠ 0) : ‖hopfDir c p‖ = 1 := by
  have h1 := normSq_add_pos h
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [hopfDir, norm_smul, mul_pow, norm_sq_three, Real.norm_eq_abs, sq_abs, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero 2 h1.ne')]
  simp [Complex.normSq_apply]
  ring

/-- Proportional coordinates give the same direction. -/
theorem hopfDir_mul {a : ℂ} (ha : a ≠ 0) (c p : ℂ) : hopfDir (a * c) (a * p) = hopfDir c p := by
  have h1 := Complex.normSq_pos.2 ha
  by_cases h : c ≠ 0 ∨ p ≠ 0
  · have h2 := normSq_add_pos h
    ext i
    fin_cases i
    · simp [hopfDir]
      field_simp
    · simp [hopfDir]
      field_simp
      rw [Complex.normSq_apply]
      ring
    · simp [hopfDir]
      field_simp
      rw [Complex.normSq_apply]
      ring
  · push Not at h
    rw [h.1, h.2, mul_zero]

/-- Directions with nonzero coordinates depend continuously on the coordinates. -/
theorem continuousOn_hopfDir {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (h : ∀ x ∈ S, f x ≠ 0 ∨ g x ≠ 0) :
    ContinuousOn (fun x => hopfDir (f x) (g x)) S := by
  have h1 := Complex.continuous_normSq.comp_continuousOn hf
  have h2 := Complex.continuous_normSq.comp_continuousOn hg
  have h3 := (Complex.continuous_conj.comp_continuousOn hf).mul hg
  refine ((h1.add h2).inv₀ fun x hx => (normSq_add_pos (h x hx)).ne').smul ?_
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  exacts [h1.sub h2, continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h3),
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3)]

/-- The direction depends smoothly on the second coordinate. -/
theorem contDiff_hopfDir_one : ContDiff ℝ ∞ (hopfDir 1) := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h1 : ContDiff ℝ ∞ Complex.normSq := by
    have h : (Complex.normSq : ℂ → ℝ) = fun z => z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    exact h ▸ (hre.mul hre).add (him.mul him)
  refine ((contDiff_const.add h1).inv fun z => (normSq_add_pos (Or.inl one_ne_zero)).ne').smul
    (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  exacts [contDiff_const.sub h1, contDiff_const.mul (hre.comp (contDiff_const.mul contDiff_id)),
    contDiff_const.mul (him.comp (contDiff_const.mul contDiff_id))]

/-- The direction is the first coordinate vector when the second coordinate vanishes. -/
theorem hopfDir_eq_single_iff (h : c ≠ 0 ∨ p ≠ 0) :
    hopfDir c p = EuclideanSpace.single 0 1 ↔ p = 0 := by
  have h1 := normSq_add_pos h
  constructor
  · intro h2
    have h3 : (Complex.normSq c + Complex.normSq p)⁻¹ * (Complex.normSq c - Complex.normSq p) = 1 :=
      (congrFun (congrArg WithLp.ofLp h2) 0).trans (by simp)
    rw [inv_mul_eq_one₀ h1.ne'] at h3
    exact Complex.normSq_eq_zero.1 (by linarith)
  · rintro rfl
    have h2 : Complex.normSq c ≠ 0 := by simpa using h1.ne'
    ext i
    fin_cases i <;> simp [hopfDir, h2]

/-- With first coordinate zero the direction is the opposite of the first coordinate vector. -/
theorem hopfDir_zero (hp : p ≠ 0) : hopfDir 0 p = -EuclideanSpace.single 0 1 := by
  have h2 := (Complex.normSq_pos.2 hp).ne'
  ext i
  fin_cases i <;> simp [hopfDir, h2]

/-- The last two coordinates of a vector as a complex number. -/
def lastTwo (u : VecThree) : ℂ := ⟨u 1, u 2⟩

/-- They depend continuously on the vector. -/
theorem continuous_lastTwo : Continuous lastTwo :=
  Complex.equivRealProdCLM.symm.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ)
    (1 : Fin 3)).continuous.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

/-- The coordinates of a direction which is not the opposite of the first coordinate vector. -/
theorem hopfDir_one_lastTwo (hu : ‖u‖ = 1) (h : u 0 ≠ -1) :
    hopfDir 1 (lastTwo u / (1 + u 0 : ℝ)) = u := by
  have h1 := norm_sq_three u
  rw [hu] at h1
  have h2 : 1 + u 0 ≠ 0 := fun h3 => h (by linarith)
  have h3 : ((1 + u 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  have h4 : Complex.normSq (1 + u 0 : ℝ) + Complex.normSq (lastTwo u) = 2 * (1 + u 0) := by
    simp [Complex.normSq_apply, lastTwo]
    linear_combination -h1
  rw [← hopfDir_mul h3, mul_one, mul_div_cancel₀ _ h3, hopfDir, h4]
  ext i
  fin_cases i
  · simp [Complex.normSq_apply, lastTwo]
    field_simp
    linear_combination h1
  · simp [lastTwo]
    field_simp
  · simp [lastTwo]
    field_simp

/-- The coordinates of a direction which is not the first coordinate vector. -/
theorem hopfDir_lastTwo_one (hu : ‖u‖ = 1) (h : u 0 ≠ 1) :
    hopfDir (conj (lastTwo u / (1 - u 0 : ℝ))) 1 = u := by
  have h1 := norm_sq_three u
  rw [hu] at h1
  have h2 : 1 - u 0 ≠ 0 := fun h3 => h (by linarith)
  have h3 : ((1 - u 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  have h4 : Complex.normSq (conj (lastTwo u)) + Complex.normSq (1 - u 0 : ℝ) = 2 * (1 - u 0) := by
    simp [Complex.normSq_apply, lastTwo]
    linear_combination -h1
  rw [← hopfDir_mul h3, mul_one, map_div₀, Complex.conj_ofReal, mul_div_cancel₀ _ h3, hopfDir, h4]
  ext i
  fin_cases i
  · simp [Complex.normSq_apply, lastTwo]
    field_simp
    linear_combination -h1
  · simp [lastTwo]
    field_simp
  · simp [lastTwo]
    field_simp

/-- The tent function: one at one, zero off the ball of radius one half. -/
def tent (r : ℝ) : ℝ := max 0 (1 - 2 * |r - 1|)

/-- The tent is continuous. -/
theorem continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

/-- A function on the unit circle times the tent is continuous in the plane. -/
theorem continuous_tent_mul {X : Type*} [TopologicalSpace X] {h : X × ℂ → ℂ}
    (hh : ContinuousOn h (univ ×ˢ Metric.sphere 0 1)) :
    Continuous fun q : X × ℂ => (tent ‖q.2‖ : ℂ) * h (q.1, q.2 / ‖q.2‖) := by
  have ht : Continuous fun q : X × ℂ => (tent ‖q.2‖ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_tent.comp continuous_snd.norm)
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    have h1 : ∀ᶠ r : X × ℂ in 𝓝 q, ‖r.2‖ < 1 / 2 :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simp [hq])
    filter_upwards [h1] with r hr
    have h2 : tent ‖r.2‖ = 0 := by
      rw [tent, max_eq_left]
      rw [abs_of_nonpos (by linarith)]
      linarith
    simp [h2]
  · have ho : IsOpen {r : X × ℂ | r.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    refine ht.continuousAt.mul (ContinuousOn.continuousAt (s := {r : X × ℂ | r.2 ≠ 0}) ?_
      (ho.mem_nhds hq))
    refine hh.comp (continuousOn_fst.prodMk (continuousOn_snd.div
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_snd.norm) fun r hr => ?_))
      fun r hr => ⟨mem_univ _, ?_⟩
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hr)
    · simp [norm_ne_zero_iff.2 hr]

/-- The path between two functions `p` and `p'` of the plane which on the unit circle multiplies
by the exponential of a function. -/
def blend (p p' G : ℂ → ℂ) (q : unitInterval × ℂ) : ℂ :=
  (1 - (q.1 : ℝ) : ℂ) * p q.2 + (q.1 : ℝ) * p' q.2 + (tent ‖q.2‖ : ℂ) *
    (p (q.2 / ‖q.2‖) * Complex.exp ((q.1 : ℝ) * G (q.2 / ‖q.2‖)) -
      (1 - (q.1 : ℝ) : ℂ) * p (q.2 / ‖q.2‖) - (q.1 : ℝ) * p' (q.2 / ‖q.2‖))

variable {f f' G : ℂ → ℂ} {S : Set ℂ}

/-- The path is continuous. -/
theorem continuousOn_blend (hf : ContinuousOn f S) (hf' : ContinuousOn f' S)
    (hS : Metric.sphere 0 1 ⊆ S) (hG : ContinuousOn G (Metric.sphere 0 1)) :
    ContinuousOn (blend f f' G) {q | q.2 ∈ S} := by
  have ht : Continuous fun q : unitInterval × ℂ => ((q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have h1 : ContinuousOn (fun q : unitInterval × ℂ => f q.2) {q | q.2 ∈ S} :=
    hf.comp continuousOn_snd fun q hq => hq
  have h2 : ContinuousOn (fun q : unitInterval × ℂ => f' q.2) {q | q.2 ∈ S} :=
    hf'.comp continuousOn_snd fun q hq => hq
  have h3 : univ ×ˢ Metric.sphere 0 1 ⊆ {q : unitInterval × ℂ | q.2 ∈ S} := fun q hq => hS hq.2
  refine (((continuousOn_const.sub ht.continuousOn).mul h1).add (ht.continuousOn.mul h2)).add
    (continuous_tent_mul (h := fun q : unitInterval × ℂ =>
      f q.2 * Complex.exp ((q.1 : ℝ) * G q.2) - (1 - (q.1 : ℝ) : ℂ) * f q.2 -
        (q.1 : ℝ) * f' q.2) ?_).continuousOn
  have h4 : ContinuousOn (fun q : unitInterval × ℂ => G q.2) (univ ×ˢ Metric.sphere 0 1) :=
    hG.comp continuousOn_snd fun q hq => hq.2
  exact (((h1.mono h3).mul (Complex.continuous_exp.comp_continuousOn
    (ht.continuousOn.mul h4))).sub ((continuousOn_const.sub ht.continuousOn).mul (h1.mono h3))).sub
      (ht.continuousOn.mul (h2.mono h3))

/-- The path starts at the first function. -/
theorem blend_zero (z : ℂ) : blend f f' G (0, z) = f z := by
  simp [blend]

/-- The path ends at the second function. -/
theorem blend_one (h : ∀ z ∈ Metric.sphere 0 1, f' z = f z * Complex.exp (G z)) (z : ℂ) :
    blend f f' G (1, z) = f' z := by
  by_cases hz : z = 0
  · simp [blend, hz, tent]
  · have h1 := h (z / ‖z‖) (by simp [hz])
    simp [blend, ← h1]

/-- The path on the unit circle. -/
theorem blend_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (t : unitInterval) :
    blend f f' G (t, z) = f z * Complex.exp ((t : ℝ) * G z) := by
  simp [blend, hz, tent]

/-- A field of directions over the plane which inside the unit disc is nowhere the opposite of the
first coordinate vector, outside nowhere this vector, and its opposite from the radius `R` on. -/
structure IsDiscField (u : ℂ → VecThree) (R : ℝ) : Prop where
  continuous : Continuous u
  norm_eq : ∀ z, ‖u z‖ = 1
  inside : ∀ z, ‖z‖ ≤ 1 → u z 0 ≠ -1
  outside : ∀ z, 1 ≤ ‖z‖ → u z 0 ≠ 1
  far : ∀ z, R ≤ ‖z‖ → u z = -EuclideanSpace.single 0 1

namespace IsDiscField

variable {v v' : ℂ → VecThree} {R : ℝ}

/-- The affine coordinate inside the disc. -/
def inner (v : ℂ → VecThree) (z : ℂ) : ℂ := lastTwo (v z) / (1 + v z 0 : ℝ)

/-- The affine coordinate outside the disc. -/
def outer (v : ℂ → VecThree) (z : ℂ) : ℂ := lastTwo (v z) / (1 - v z 0 : ℝ)

/-- The coordinate inside is continuous. -/
theorem continuousOn_inner (hv : IsDiscField v R) :
    ContinuousOn (inner v) (Metric.closedBall 0 1) := by
  have h0 : Continuous fun z => v z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hv.continuous
  refine (continuous_lastTwo.comp hv.continuous).continuousOn.div
    (Complex.continuous_ofReal.comp (continuous_const.add h0)).continuousOn fun z hz h => ?_
  exact hv.inside z (mem_closedBall_zero_iff.1 hz) (by linarith [Complex.ofReal_eq_zero.1 h])

/-- The coordinate outside is continuous. -/
theorem continuousOn_outer (hv : IsDiscField v R) : ContinuousOn (outer v) {z | 1 ≤ ‖z‖} := by
  have h0 : Continuous fun z => v z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hv.continuous
  refine (continuous_lastTwo.comp hv.continuous).continuousOn.div
    (Complex.continuous_ofReal.comp (continuous_const.sub h0)).continuousOn fun z hz h => ?_
  exact hv.outside z hz (by linarith [Complex.ofReal_eq_zero.1 h])

/-- On the circle the coordinates are inverse to each other up to conjugation. -/
theorem inner_mul_conj_outer (hv : IsDiscField v R) {z : ℂ} (hz : ‖z‖ = 1) :
    inner v z * conj (outer v z) = 1 := by
  have h1 := norm_sq_three (v z)
  rw [hv.norm_eq] at h1
  have h2 : 1 + v z 0 ≠ 0 := fun h => hv.inside z hz.le (by linarith)
  have h3 : 1 - v z 0 ≠ 0 := fun h => hv.outside z hz.ge (by linarith)
  rw [inner, outer, map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
    ← Complex.ofReal_mul, div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (mul_ne_zero h2 h3))]
  refine congrArg _ ?_
  simp [lastTwo, Complex.normSq_apply]
  linear_combination -h1

/-- The coordinate outside in terms of the one inside. -/
theorem outer_eq (hv : IsDiscField v R) {z : ℂ} (hz : ‖z‖ = 1) :
    outer v z = (conj (inner v z))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Complex.conj_conj (outer v z), ← map_mul, hv.inner_mul_conj_outer hz, map_one]

/-- The denominator inside is positive. -/
theorem one_add_pos (hv : IsDiscField v R) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < 1 + v z 0 := by
  have h1 := norm_sq_three (v z)
  rw [hv.norm_eq] at h1
  have h2 : -1 ≤ v z 0 := by nlinarith [sq_nonneg (v z 1), sq_nonneg (v z 2)]
  linarith [h2.lt_of_ne' (hv.inside z hz)]

/-- **Two fields of directions with the same winding number along the unit circle are homotopic**,
through fields which are constant far away. -/
theorem exists_path (hv : IsDiscField v R) (hv' : IsDiscField v' R) (hR : 2 ≤ R) {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.sphere 0 1))
    (h : ∀ z ∈ Metric.sphere 0 1, (‖lastTwo (v z)‖ : ℂ) * lastTwo (v' z) =
      ‖lastTwo (v' z)‖ * (Complex.exp (g z * Complex.I) * lastTwo (v z))) :
    ∃ V : unitInterval × ℂ → VecThree, Continuous V ∧ (∀ q, ‖V q‖ = 1) ∧
      (∀ t z, R ≤ ‖z‖ → V (t, z) = -EuclideanSpace.single 0 1) ∧ (∀ z, V (0, z) = v z) ∧
        ∀ z, V (1, z) = v' z := by
  have hsphere : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall
  have hne : ∀ {v : ℂ → VecThree}, IsDiscField v R → ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      inner v z ≠ 0 := fun hv z hz h0 => by
    have h1 := hv.inner_mul_conj_outer (mem_sphere_zero_iff_norm.1 hz)
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let k : ℂ → ℝ := fun z => Real.log (‖inner v' z‖ / ‖inner v z‖)
  have hk : ContinuousOn k (Metric.sphere 0 1) :=
    (((hv'.continuousOn_inner.mono hsphere).norm).div ((hv.continuousOn_inner.mono hsphere).norm)
      fun z hz => norm_ne_zero_iff.2 (hne hv z hz)).log fun z hz =>
        div_ne_zero (norm_ne_zero_iff.2 (hne hv' z hz)) (norm_ne_zero_iff.2 (hne hv z hz))
  have hin : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      inner v' z = inner v z * Complex.exp (k z + g z * Complex.I) := fun z hz => by
    have hz1 := (mem_sphere_zero_iff_norm.1 hz).le
    have h1 := hv.one_add_pos hz1
    have h2 := hv'.one_add_pos hz1
    have h3 : ‖inner v z‖ ≠ 0 := norm_ne_zero_iff.2 (hne hv z hz)
    have h4 : ‖inner v' z‖ ≠ 0 := norm_ne_zero_iff.2 (hne hv' z hz)
    have h5 : ‖lastTwo (v z)‖ ≠ 0 := fun h => h3 (by rw [inner, norm_div, h, zero_div])
    have h6 := h z hz
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    rw [inner, inner, norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos h1, abs_of_pos h2]
    have h1' : ((1 + v z 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    have h2' : ((1 + v' z 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    have h5' : (‖lastTwo (v z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h5
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div]
    field_simp
    linear_combination h6
  have hout : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      outer v' z = outer v z * Complex.exp (-k z + g z * Complex.I) := fun z hz => by
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    rw [hv.outer_eq hz1, hv'.outer_eq hz1, hin z hz, map_mul, mul_inv, ← Complex.exp_conj,
      ← Complex.exp_neg]
    congr 2
    simp
    ring
  let V : unitInterval × ℂ → VecThree := fun q => if ‖q.2‖ ≤ 1 then
      hopfDir 1 (blend (inner v) (inner v') (fun z => k z + g z * Complex.I) q)
    else hopfDir (conj (blend (outer v) (outer v') (fun z => -k z + g z * Complex.I) q)) 1
  have hkC : ContinuousOn (fun z => (k z : ℂ)) (Metric.sphere 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hk
  have hgC : ContinuousOn (fun z => (g z : ℂ) * Complex.I) (Metric.sphere 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const
  refine ⟨V, ?_, fun q => ?_, fun t z hz => ?_, fun z => ?_, fun z => ?_⟩
  · refine continuous_if_le continuous_snd.norm continuous_const ?_ ?_ fun q hq => ?_
    · refine continuousOn_hopfDir continuousOn_const ((continuousOn_blend hv.continuousOn_inner
        hv'.continuousOn_inner hsphere (hkC.add hgC)).mono fun q hq => ?_) fun q hq =>
          Or.inl one_ne_zero
      exact mem_closedBall_zero_iff.2 hq
    · exact continuousOn_hopfDir (Complex.continuous_conj.comp_continuousOn
        ((continuousOn_blend hv.continuousOn_outer hv'.continuousOn_outer
          (fun z hz => (mem_sphere_zero_iff_norm.1 hz).ge) (hkC.neg.add hgC)))) continuousOn_const
            fun q hq => Or.inr one_ne_zero
    · have h1 := blend_of_norm_eq_one (f := inner v) (f' := inner v')
        (G := fun z => k z + g z * Complex.I) hq q.1
      have h2 := blend_of_norm_eq_one (f := outer v) (f' := outer v')
        (G := fun z => -k z + g z * Complex.I) hq q.1
      have h3 : inner v q.2 * Complex.exp ((q.1 : ℝ) * (k q.2 + g q.2 * Complex.I)) ≠ 0 :=
        mul_ne_zero (hne hv _ (mem_sphere_zero_iff_norm.2 hq)) (Complex.exp_ne_zero _)
      rw [h1, h2, ← hopfDir_mul h3 (conj _), mul_one]
      refine congrArg (hopfDir · _) ?_
      rw [map_mul, mul_mul_mul_comm, hv.inner_mul_conj_outer hq, one_mul, ← Complex.exp_conj,
        ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp
      ring
  · simp only [V]
    split_ifs
    exacts [norm_hopfDir (Or.inl one_ne_zero), norm_hopfDir (Or.inr one_ne_zero)]
  · have h0 : lastTwo (-EuclideanSpace.single 0 1) = 0 := Complex.ext (by simp [lastTwo])
      (by simp [lastTwo])
    have h1 : outer v z = 0 := by rw [outer, hv.far z hz, h0, zero_div]
    have h2 : outer v' z = 0 := by rw [outer, hv'.far z hz, h0, zero_div]
    have h3 : tent ‖z‖ = 0 := by
      rw [tent, max_eq_left]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h4 : ¬‖z‖ ≤ 1 := by linarith
    simp only [V, blend, h1, h2, h3, h4, if_false]
    simp [hopfDir_zero]
  · simp only [V, blend_zero]
    split_ifs with hz
    exacts [hopfDir_one_lastTwo (hv.norm_eq z) (hv.inside z hz),
      hopfDir_lastTwo_one (hv.norm_eq z) (hv.outside z (not_le.1 hz).le)]
  · simp only [V, blend_one hin, blend_one hout]
    split_ifs with hz
    exacts [hopfDir_one_lastTwo (hv'.norm_eq z) (hv'.inside z hz),
      hopfDir_lastTwo_one (hv'.norm_eq z) (hv'.outside z (not_le.1 hz).le)]

end IsDiscField

end FurtherProofs.KuperbergFramed

end
