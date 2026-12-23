/-
The holonomy of a winding connection around an axis, in `SO(3)` and in the twisted lift.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel

/-!
# Holonomy of a winding connection around an axis

On space let `c J dθ` be the connection whose components turn about the axis `x₁ = x₂ = 0` with
the constant winding `c`, cut off near that axis.  Around a circle that links the axis once its
parallel transport is the rotation by `-2π c`: transport solves `u' = -B(γ')u`.  In the lift with
monodromy `-1` around the axis it is minus the quaternion of half that angle.  Both holonomies are
unique.

## Main results

* `GaugeAnalysis.CylinderExamples.isHolonomy_windingConnection_iff`: the rotation.
* `GaugeAnalysis.CylinderExamples.isSpinHolonomy_windingConnection_iff`: the quaternion.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.CircleModel

/-- A point of the plane of the disc. -/
abbrev Disc : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Half angles -/

/-- Half angles add. -/
theorem halfAngle_add (s t : ℝ) : halfAngle (s + t) = halfAngle s * halfAngle t := by
  have e : (s + t) / 2 = s / 2 + t / 2 := by ring
  ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, e, Real.cos_add, Real.sin_add]
  all_goals ring

/-- The half angle of no turn. -/
theorem halfAngle_zero : halfAngle 0 = 1 := by
  ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK]

/-- The half angle moves by half the first imaginary unit. -/
theorem hasDerivAt_halfAngle (θ : ℝ) :
    HasDerivAt halfAngle ((1 / 2 : ℝ) • (unitI * halfAngle θ)) θ := by
  have e : halfAngle = fun s => Real.cos (s / 2) • (1 : ℍ[ℝ]) + Real.sin (s / 2) • unitI := by
    funext s
    ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, unitI_re, unitI_imI,
      unitI_imJ, unitI_imK]
  have h := (((Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).smul_const
    (1 : ℍ[ℝ])).add
    (((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).smul_const unitI)
  rw [e]
  refine h.congr_deriv ?_
  ext <;> simp [unitI_re, unitI_imI, unitI_imJ, unitI_imK, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The quaternion over a multiple of the generator is that multiple of half the first unit. -/
theorem spinValue_smul_generator (a : ℝ) :
    spinValue (a • generator) = (a / 2) • unitI := by
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, unitI_re, unitI_imI, unitI_imJ, unitI_imK,
    generator, ofMatrix_apply]

/-- A quantity that is continuous on an interval with derivative zero inside is constant. -/
theorem eq_of_deriv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f b = f a := by
  obtain rfl | hab := hab.eq_or_lt
  · rfl
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have e : EqOn f (fun _ => f ((a + b) / 2)) (Ioo a b) := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht hm
  have e' : EqOn f (fun _ => f ((a + b) / 2)) (Icc a b) :=
    e.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  exact (e' ⟨hab.le, le_rfl⟩).trans (e' ⟨le_rfl, hab.le⟩).symm

/-! ### The connection and the circles -/

/-- A solid torus around the first axis: its core is the circle of radius `2` that links it. -/
def linkingTorus (t : ℝ) (y : Disc) : Coord 3 :=
  pt (y 1) ((2 + y 0) * Real.cos t) ((2 + y 0) * Real.sin t)

/-- The inverse square of the distance from the axis, cut off near it: at `s` it is `1 / s` for
`1 / 2 ≤ s`, and `0` for `s ≤ 1 / 4`. -/
def turnWeight (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 1) / s

/-- The weight is smooth. -/
theorem contDiff_turnWeight : ContDiff ℝ ∞ turnWeight := contDiff_iff_contDiffAt.2 fun s => by
  by_cases hs : s = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show s < 1 / 4 by rw [hs]; norm_num)] with r hr
    rw [turnWeight, Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hr]), zero_div]
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).div contDiffAt_id hs

/-- The connection `c J dθ` about the first axis, cut off near it. -/
def windingConnection (c : ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => (c * turnWeight (x 1 ^ 2 + x 2 ^ 2) * ![0, -x 2, x 1] μ) • generator

/-- Without winding it is the product connection. -/
theorem windingConnection_zero : windingConnection 0 = fun _ _ _ => 0 := by
  funext _ x μ
  simp [windingConnection, zero_smul_end]

/-- It is a bifold connection of the trivial bundle. -/
theorem isConnection_windingConnection (c : ℝ) :
    trivialBundle.IsConnection (windingConnection c) := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have hw : ContDiff ℝ ∞ fun x : Coord 3 => c * turnWeight (x 1 ^ 2 + x 2 ^ 2) :=
    contDiff_const.mul (contDiff_turnWeight.comp (((hk 1).pow 2).add ((hk 2).pow 2)))
  refine ⟨fun i μ => ?_, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · have hv : ContDiff ℝ ∞ fun x : Coord 3 => ![0, -x 2, x 1] μ := by
      fin_cases μ
      exacts [contDiff_const, (hk 2).neg, hk 1]
    exact ((hw.mul hv).smul contDiff_const).contDiffOn
  · simp only [windingConnection]
    rw [star_smul, star_generator, star_trivial, smul_neg]
  · intro i j U ψ hl r hr _ μ
    obtain ⟨e, he⟩ := smoothAtlas_lift hl hr
    have hj : jacobian ψ r = 1 := by
      rw [← jacobian_id r]
      ext a b
      simp [jacobian, e.fderiv_eq]
    fin_cases μ <;> simp [hj, he, trivialBundle, pderiv, windingConnection, Matrix.one_apply,
      zero_smul_end]

/-- The circles of the solid torus are smooth. -/
theorem contDiff_linkingTorus : ContDiff ℝ ∞ fun p : ℝ × Disc => linkingTorus p.1 p.2 := by
  have c : ∀ k : Fin 2, ContDiff ℝ ∞ fun p : ℝ × Disc => p.2 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_snd
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact c 1
  · exact (contDiff_const.add (c 0)).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (contDiff_const.add (c 0)).mul (Real.contDiff_sin.comp contDiff_fst)

/-- A circle of the solid torus is once continuously differentiable. -/
theorem contDiff_linkingCircle (y : Disc) : ContDiff ℝ 1 fun t => linkingTorus t y :=
  (contDiff_linkingTorus.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)

/-- The circles close up. -/
theorem linkingTorus_two_pi (y : Disc) : linkingTorus (2 * Real.pi) y = linkingTorus 0 y := by
  simp [linkingTorus]

/-- The velocity of a circle. -/
theorem hasDerivAt_linkingCircle (y : Disc) (t : ℝ) :
    HasDerivAt (fun s => linkingTorus s y)
      (pt 0 (-((2 + y 0) * Real.sin t)) ((2 + y 0) * Real.cos t)) t := by
  have h : HasDerivAt (fun s => ![y 1, (2 + y 0) * Real.cos s, (2 + y 0) * Real.sin s])
      ![0, -((2 + y 0) * Real.sin t), (2 + y 0) * Real.cos t] t := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact hasDerivAt_const t (y 1)
    · simpa using (Real.hasDerivAt_cos t).const_mul (2 + y 0)
    · simpa using (Real.hasDerivAt_sin t).const_mul (2 + y 0)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- Along a circle of radius at least one the connection has the constant winding. -/
theorem winding_velocity (c : ℝ) {y : Disc} (hy : -1 ≤ y 0) {a b t : ℝ} (ht : t ∈ Ioo a b)
    {γ : ℝ → Coord 3} (hγ : ∀ s ∈ Icc a b, γ s = linkingTorus s y) :
    ∑ μ, deriv γ t μ * (c * turnWeight (γ t 1 ^ 2 + γ t 2 ^ 2) * ![0, -γ t 2, γ t 1] μ) = c := by
  have e : γ =ᶠ[𝓝 t] fun s => linkingTorus s y := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hγ s hs
  rw [e.deriv_eq, (hasDerivAt_linkingCircle y t).deriv, hγ t (Ioo_subset_Icc_self ht)]
  set r := 2 + y 0 with hr
  have hr1 : 1 ≤ r := by linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hs : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
  simp only [Fin.sum_univ_three, linkingTorus, pt_zero, pt_one, pt_two, ← hr, hs, turnWeight,
    Matrix.cons_val]
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  have hi : 1 / r ^ 2 * r ^ 2 = 1 := by field_simp
  linear_combination (c * (1 / r ^ 2) * r ^ 2) * Real.cos_sq_add_sin_sq t + c * hi

/-- The equation of transport along a circle. -/
theorem winding_coefficient (c : ℝ) {y : Disc} (hy : -1 ≤ y 0) {a b t : ℝ} (ht : t ∈ Ioo a b)
    {γ : ℝ → Coord 3} (hγ : ∀ s ∈ Icc a b, γ s = linkingTorus s y) :
    ∀ i : (smoothAtlas 3).Index,
      -(∑ μ, deriv γ t μ • windingConnection c i (γ t) μ) = (-c) • generator ∧
      -(∑ μ, deriv γ t μ • spinValue (windingConnection c i (γ t) μ)) = (-c / 2) • unitI := by
  intro i
  have h := winding_velocity c hy ht hγ
  refine ⟨?_, ?_⟩
  · simp only [windingConnection, smul_smul, ← Finset.sum_smul, h]
    exact (neg_smul c generator).symm
  · simp only [windingConnection, spinValue_smul_generator, smul_smul, ← Finset.sum_smul,
      mul_div_assoc', ← Finset.sum_div, h, ← neg_smul, neg_div]

/-- Off the axis, away from one half plane. -/
theorem linkingTorus_mem_slit {y : Disc} (hy : -1 ≤ y 0) {σ t : ℝ}
    (h : Real.sin t ≠ 0 ∨ 0 < σ * Real.cos t) : linkingTorus t y ∈ slit σ := by
  have hr : 0 < 2 + y 0 := by linarith
  rcases h with h | h
  · exact Or.inl (mul_ne_zero hr.ne' h)
  · refine Or.inr ?_
    have := mul_pos hr h
    simp only [linkingTorus, pt_one]
    linarith

/-! ### Holonomy -/

/-- Around the axis the connection turns by minus its winding. -/
theorem isHolonomy_windingConnection_iff (c : ℝ) {y : Disc} (hy : -1 ≤ y 0) (v : End3) :
    IsHolonomy trivialBundle (windingConnection c) (fun t => linkingTorus t y) ()
      (linkingTorus 0 y) v ↔ v = rotation (-(c * (2 * Real.pi))) := by
  constructor
  · rintro ⟨u, h0, h1, -, h3⟩
    obtain ⟨hcont, hd⟩ := h3 0 (2 * Real.pi) () (fun t => linkingTorus t y) le_rfl le_rfl
      (contDiff_linkingCircle y).contDiffOn fun t _ => ⟨⟨mem_univ _, isFree_empty _⟩, rfl⟩
    have hR : ∀ t, HasDerivAt (fun s => rotation (c * s))
        (c • (generator * rotation (c * t))) t := fun t => by
      have := (hasDerivAt_rotation (c * t)).scomp t ((hasDerivAt_id t).const_mul c)
      simpa [Function.comp_def] using this
    have key := eq_of_deriv_eq_zero Real.two_pi_pos.le
      (f := fun s => rotation (c * s) * u s () (linkingTorus s y))
      ((continuous_iff_continuousAt.2 fun t => (hR t).continuousAt).continuousOn.mul hcont)
      fun t ht => by
        have h := (hR t).mul (hd t ht)
        rw [(winding_coefficient c hy ht (γ := fun s => linkingTorus s y) (fun s _ => rfl) ()).1]
          at h
        refine h.congr_deriv ?_
        rw [generator_rotation]
        refine ContinuousLinearMap.ext fun v => ?_
        simp
    simp only [linkingTorus_two_pi, h1, h0, mul_zero, rotation_zero, mul_one] at key
    calc v = rotation (-(c * (2 * Real.pi))) * (rotation (c * (2 * Real.pi)) * v) := by
          rw [← mul_assoc, ← rotation_add, neg_add_cancel, rotation_zero, one_mul]
      _ = rotation (-(c * (2 * Real.pi))) := by rw [key, mul_one]
  · rintro rfl
    refine ⟨fun t _ _ => rotation (-(c * t)), by simp [rotation_zero], rfl,
      fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm, fun a b j γ _ _ _ hγ => ?_⟩
    have hd : ∀ t, HasDerivAt (fun s => rotation (-(c * s)))
        ((-c) • (generator * rotation (-(c * t)))) t := fun t => by
      have := (hasDerivAt_rotation (-(c * t))).scomp t ((hasDerivAt_id t).const_mul c).neg
      refine this.congr_deriv ?_
      rw [mul_one]
    refine ⟨(continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn,
      fun t ht => ?_⟩
    rw [(winding_coefficient c hy ht (γ := γ) (fun s hs => (hγ s hs).2) j).1]
    refine (hd t).congr_deriv ?_
    exact ContinuousLinearMap.ext fun v => rfl

/-- In the lift with monodromy `-1` around the axis it turns by half as much, and changes sign. -/
theorem isSpinHolonomy_windingConnection_iff (c : ℝ) {y : Disc} (hy : -1 ≤ y 0) (v : ℍ[ℝ]) :
    IsSpinHolonomy twistedLift (windingConnection c) (fun t => linkingTorus t y) (piece 1)
      (linkingTorus 0 y) v ↔ v = -halfAngle (-(c * (2 * Real.pi))) := by
  have hr : 0 < 2 + y 0 := by linarith
  have p1 : piece 1 ∈ twistedLift.pieces := Or.inl rfl
  have p2 : piece (-1) ∈ twistedLift.pieces := Or.inr rfl
  have hpi := Real.pi_pos
  have hH : ∀ t, HasDerivAt (fun s => halfAngle (c * s))
      (c • ((1 / 2 : ℝ) • (unitI * halfAngle (c * t)))) t := fun t => by
    have := (hasDerivAt_halfAngle (c * t)).scomp t ((hasDerivAt_id t).const_mul c)
    simpa [Function.comp_def] using this
  constructor
  · rintro ⟨u, h0, h1, hg, h3⟩
    have seg : ∀ (σ : ℝ), piece σ ∈ twistedLift.pieces → ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
        (∀ t ∈ Icc a b, Real.sin t ≠ 0 ∨ 0 < σ * Real.cos t) →
        halfAngle (c * b) * u b (piece σ) (linkingTorus b y) =
          halfAngle (c * a) * u a (piece σ) (linkingTorus a y) := fun σ hσ a b ha hab hb hin => by
      obtain ⟨hcont, hd⟩ := h3 a b (piece σ) (fun t => linkingTorus t y) hσ ha hb
        (contDiff_linkingCircle y).contDiffOn
        fun t ht => ⟨linkingTorus_mem_slit hy (hin t ht), rfl⟩
      refine eq_of_deriv_eq_zero hab
        ((continuous_iff_continuousAt.2 fun t => (hH t).continuousAt).continuousOn.mul hcont)
        fun t ht => ?_
      have h := (hH t).mul (hd t ht)
      rw [(winding_coefficient c hy ht (γ := fun s => linkingTorus s y) (fun s _ => rfl) _).2] at h
      refine h.congr_deriv ?_
      have comm : unitI * halfAngle (c * t) = halfAngle (c * t) * unitI := by
        ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, unitI_re,
          unitI_imI, unitI_imJ, unitI_imK, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul]
      rw [comm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, ← add_smul]
      rw [show c * (1 / 2) + -c / 2 = (0 : ℝ) by ring, zero_smul]
    have s1 := seg 1 p1 0 (Real.pi / 2) le_rfl (by linarith) (by linarith) fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | h
      · exact Or.inr (by simp)
      · exact Or.inl (Real.sin_pos_of_pos_of_lt_pi h (by linarith [ht.2])).ne'
    have s2 := seg (-1) p2 (Real.pi / 2) (3 * Real.pi / 2) (by linarith) (by linarith)
      (by linarith) fun t ht => by
        by_cases h : Real.sin t = 0
        · refine Or.inr ?_
          have : Real.cos t ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
          have h2 := Real.sin_sq_add_cos_sq t
          rw [h] at h2
          have : Real.cos t = -1 := by nlinarith
          linarith
        · exact Or.inl h
    have s3 := seg 1 p1 (3 * Real.pi / 2) (2 * Real.pi) (by linarith) (by linarith) le_rfl
      fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | h
        · exact Or.inr (by simp)
        · refine Or.inl ?_
          rw [show t = t - 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi]
          exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.1])).ne
    have top : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have bot : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, top]
    have m : ∀ σ t, Real.sin t ≠ 0 → linkingTorus t y ∈ (piece σ).2 := fun σ t h =>
      linkingTorus_mem_slit hy (Or.inl h)
    have g1 := hg (Real.pi / 2) ⟨by linarith, by linarith⟩ (piece 1) p1 (piece (-1)) p2
      (linkingTorus (Real.pi / 2) y) (m _ _ (by simp))
      (linkingTorus (Real.pi / 2) y) (m _ _ (by simp)) rfl rfl
    have g2 := hg (3 * Real.pi / 2) ⟨by linarith, by linarith⟩ (piece (-1)) p2 (piece 1) p1
      (linkingTorus (3 * Real.pi / 2) y) (m _ _ (by simp [bot]))
      (linkingTorus (3 * Real.pi / 2) y) (m _ _ (by simp [bot])) rfl rfl
    have e1 : twistedLift.lift (piece 1) (piece (-1)) (linkingTorus (Real.pi / 2) y)
        (linkingTorus (Real.pi / 2) y) = 1 := by
      simp [twistedLift, slit_ne, heightSign, linkingTorus, top, hr]
    have e2 : twistedLift.lift (piece (-1)) (piece 1) (linkingTorus (3 * Real.pi / 2) y)
        (linkingTorus (3 * Real.pi / 2) y) = -1 := by
      simp [twistedLift, Ne.symm slit_ne, heightSign, linkingTorus, bot,
        show ¬ 2 < -y 0 by linarith]
    rw [e1, one_mul] at g1
    rw [e2, neg_one_mul] at g2
    rw [g2, mul_neg, s2, g1, s1, mul_zero, halfAngle_zero, h0, one_mul, linkingTorus_two_pi,
      h1] at s3
    calc v = halfAngle (-(c * (2 * Real.pi))) * (halfAngle (c * (2 * Real.pi)) * v) := by
          rw [← mul_assoc, ← halfAngle_add, neg_add_cancel, halfAngle_zero, one_mul]
      _ = -halfAngle (-(c * (2 * Real.pi))) := by rw [s3, mul_neg, mul_one]
  · rintro rfl
    classical
    refine ⟨fun t q _ => (if q = piece 1 ∧ Real.pi < t then (-1 : ℝ) else 1) • halfAngle (-(c * t)),
      by simp [halfAngle_zero, not_lt.2 hpi.le], by simp [Real.pi_pos], ?_, ?_⟩
    · intro t ht q hq o ho x hx z hz hxc hzc
      replace hxc : x = linkingTorus t y := hxc
      replace hzc : z = linkingTorus t y := hzc
      subst hxc hzc
      by_cases e : q = o
      · subst e
        simp [twistedLift]
      · have hs : Real.sin t ≠ 0 := fun h0 => by
          have hz2 : linkingTorus t y 2 ≠ 0 := by
            rcases hq with rfl | rfl <;> rcases ho with rfl | rfl
            exacts [absurd rfl e, height_ne_zero hx hz, height_ne_zero hz hx, absurd rfl e]
          simp [linkingTorus, h0] at hz2
        have hsign : heightSign (linkingTorus t y) =
            ((if Real.pi < t then (-1 : ℝ) else 1) : ℍ[ℝ]) := by
          rw [heightSign]
          rcases lt_trichotomy t Real.pi with h | h | h
          · have : 0 < Real.sin t :=
              lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 h.le) (Ne.symm hs)
            simp [linkingTorus, this, hr, not_lt.2 h.le]
          · exact absurd (by rw [h, Real.sin_pi]) hs
          · have h2 : Real.sin (t - 2 * Real.pi) ≤ 0 :=
              Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)
            rw [Real.sin_sub_two_pi] at h2
            rw [if_neg (show ¬ 0 < linkingTorus t y 2 from
              fun hp => (not_lt.2 h2) (pos_of_mul_pos_right hp hr.le)), if_pos h]
            simp
        have hl : twistedLift.lift q o (linkingTorus t y) (linkingTorus t y) =
            heightSign (linkingTorus t y) := by simp [twistedLift, e]
        rw [hl, hsign]
        rcases hq with rfl | rfl <;> rcases ho with rfl | rfl
        · exact absurd rfl e
        · simp only [Ne.symm slit_ne, false_and, if_false, true_and, one_smul]
          split_ifs <;> simp
        · simp only [Ne.symm slit_ne, false_and, if_false, true_and, one_smul]
          split_ifs <;> simp
        · exact absurd rfl e
    · intro a b q γ hq ha hb _ hγ
      obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ s ∈ Icc a b,
          (if q = piece 1 ∧ Real.pi < s then (-1 : ℝ) else 1) = k := by
        by_cases e : q = piece 1
        · subst e
          have hπ : ∀ s ∈ Icc a b, s ≠ Real.pi := fun s hs hsπ => by
            obtain ⟨hm, hc⟩ := hγ s hs
            rw [show γ s = linkingTorus s y from hc, hsπ] at hm
            rcases hm with h | h <;> simp [linkingTorus] at h
            linarith
          by_cases hab : Real.pi < a
          · exact ⟨-1, fun s hs => if_pos ⟨rfl, hab.trans_le hs.1⟩⟩
          · refine ⟨1, fun s hs => if_neg fun h => hπ Real.pi ⟨not_lt.1 hab, ?_⟩ rfl⟩
            exact h.2.le.trans hs.2
        · exact ⟨1, fun s _ => if_neg fun h => e h.1⟩
      have hd : ∀ t, HasDerivAt (fun s => k • halfAngle (-(c * s)))
          (k • ((-c) • ((1 / 2 : ℝ) • (unitI * halfAngle (-(c * t)))))) t := fun t => by
        have := ((hasDerivAt_halfAngle (-(c * t))).scomp t
          ((hasDerivAt_id t).const_mul c).neg).const_smul k
        simpa [Function.comp_def, Pi.smul_def] using this
      refine ⟨(continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn.congr
        fun s hs => by simp only [hk s hs], fun t ht => ?_⟩
      rw [(winding_coefficient c hy ht (γ := γ) (fun s hs => (hγ s hs).2) q.1).2]
      refine ((hd t).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        simp only [hk s hs]
      · simp only [hk t (Ioo_subset_Icc_self ht), smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring

end GaugeAnalysis.CylinderExamples

end
