/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.HorosphereRegion
import Canon.Topology.Isotopy
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The cusp cylinder

The map `(x, y) ↦ y exp (2 π i x)` is an isometric covering of the plane without the origin by
the hyperbolic plane: the quotient by the translation `x ↦ x + 1`, in which the point of height
`y` goes to the circle of radius `y`, a cusp at infinity. An isometry of this structure does not
lower the radius. The exchange `z ↦ 1 / conj z` of the two ends is homotopic to the identity and
no isometry onto the exchanged structure is isotopic to the identity.

## Main definitions and results

* `Hyperbolic.CuspCylinder.proj`, `Hyperbolic.CuspCylinder.isIsometricCovering_proj`: the covering.
* `Hyperbolic.CuspCylinder.invert`, `Hyperbolic.CuspCylinder.scale`: two homeomorphisms.
* `Hyperbolic.CuspCylinder.not_isotopicB_of_isIsometry_invert`: no isometry onto the structure
  of the exchanged ends is isotopic to the identity.
* `Hyperbolic.CuspCylinder.not_isIsometry_refl_scale`: the scaled structure is another one.
-/

open Set Topology Filter
open scoped Real ComplexConjugate unitInterval

noncomputable section

namespace Hyperbolic.CuspCylinder

/-- The homeomorphism `(x, y) ↦ log y + 2 π i x` from the hyperbolic plane to the complex
numbers. -/
def logCoord : Space 2 ≃ₜ ℂ where
  toFun a := ⟨Real.log (HalfSpaceModel.height (n := 1) a), 2 * π * (a : HalfSpaceModel 1).1 0⟩
  invFun w := HalfSpaceModel.planePoint (w.im / (2 * π)) (Real.exp w.re) (Real.exp_pos _)
  left_inv a := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have hy : 0 < HalfSpaceModel.height (n := 1) a := (a : HalfSpaceModel 1).2
    fin_cases i
    · simp [HalfSpaceModel.planePoint, Real.pi_ne_zero]
    · simp [HalfSpaceModel.planePoint, HalfSpaceModel.height]
      exact Real.exp_log hy
  right_inv w := by
    refine Complex.ext ?_ ?_
    · simp [HalfSpaceModel.height_planePoint]
    · simp [HalfSpaceModel.planePoint]
      field_simp
  continuous_toFun := by
    have h : Continuous fun a : HalfSpaceModel 1 =>
        (⟨Real.log a.height, 2 * π * a.1 0⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((HalfSpaceModel.continuous_height.log fun a => a.2.ne').prodMk (continuous_const.mul
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))
    exact h
  continuous_invFun := by
    have h : Continuous fun w : ℂ =>
        (HalfSpaceModel.planePoint (w.im / (2 * π)) (Real.exp w.re) (Real.exp_pos _)) := by
      refine continuous_induced_rng.2 ?_
      have h' : Continuous fun w : ℂ =>
          (!₂[w.im / (2 * π), Real.exp w.re] : EuclideanSpace ℝ (Fin 2)) :=
        (PiLp.continuous_toLp 2 _).comp (by fun_prop)
      refine h'.congr fun w => PiLp.ext fun i => ?_
      change _ = (EuclideanSpace.single 0 (w.im / (2 * π)) +
        EuclideanSpace.single 1 (Real.exp w.re) : EuclideanSpace ℝ (Fin 2)) i
      fin_cases i <;> simp
    exact h

/-- The real part of the coordinate is the logarithm of the height. -/
theorem logCoord_re (a : Space 2) :
    (logCoord a).re = Real.log (HalfSpaceModel.height (n := 1) a) :=
  rfl

/-- The imaginary part of the coordinate is `2 π` times the horizontal coordinate. -/
theorem logCoord_im (a : Space 2) : (logCoord a).im = 2 * π * (a : HalfSpaceModel 1).1 0 :=
  rfl

/-- The covering `(x, y) ↦ y exp (2 π i x)` of the plane without the origin. -/
def proj (a : Space 2) : {z : ℂ // z ≠ 0} :=
  ⟨Complex.exp (logCoord a), Complex.exp_ne_zero _⟩

/-- The radius of the image of a point is its height. -/
theorem norm_proj (a : Space 2) :
    ‖(proj a : ℂ)‖ = HalfSpaceModel.height (n := 1) a := by
  change ‖Complex.exp (logCoord a)‖ = _
  rw [Complex.norm_exp]
  exact Real.exp_log (a : HalfSpaceModel 1).2

/-- Two points with one image differ by a horizontal translation by an integer. -/
theorem exists_translate_of_proj_eq {a b : Space 2} (h : proj a = proj b) :
    ∃ k : ℤ, (b : HalfSpaceModel 1).1 =
      (a : HalfSpaceModel 1).1 + EuclideanSpace.single 0 (k : ℝ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Subtype.val h).symm
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp [logCoord_re, logCoord_im] at hre him
  have hy : HalfSpaceModel.height (n := 1) b = HalfSpaceModel.height (n := 1) a :=
    Real.log_injOn_pos (b : HalfSpaceModel 1).2 (a : HalfSpaceModel 1).2 hre
  refine ⟨k, PiLp.ext fun i => ?_⟩
  fin_cases i
  · simp
    have hpi := Real.two_pi_pos
    refine mul_left_cancel₀ hpi.ne' ?_
    linarith
  · simp
    exact hy

/-- A horizontal translation by an integer does not change the image. -/
theorem proj_translate (a : Space 2) (k : ℤ) (b : Space 2)
    (hb : (b : HalfSpaceModel 1).1 =
      (a : HalfSpaceModel 1).1 + EuclideanSpace.single 0 (k : ℝ)) : proj b = proj a := by
  refine Subtype.ext (Complex.exp_eq_exp_iff_exists_int.2 ⟨k, Complex.ext ?_ ?_⟩)
  · simp [logCoord_re, HalfSpaceModel.height, hb]
  · simp [logCoord_im, hb]
    ring

/-- The covering is isometric: its deck transformations are the translations by integers. -/
theorem isIsometricCovering_proj : IsIsometricCovering proj where
  isCoveringMap := Complex.isCoveringMap_exp.comp_homeomorph logCoord
  surjective w := ⟨logCoord.symm (Complex.log w), Subtype.ext (by
    change Complex.exp (logCoord (logCoord.symm _)) = _
    rw [logCoord.apply_symm_apply, Complex.exp_log w.2])⟩
  exists_deck a b h := by
    obtain ⟨k, hk⟩ := exists_translate_of_proj_eq h
    exact ⟨HalfSpaceModel.translation (EuclideanSpace.single 0 (k : ℝ)) (by simp),
      Subtype.ext hk.symm, fun c => proj_translate c k _ rfl⟩

/-- A map of the cylinder that lifts to an isometry of the hyperbolic plane does not lower the
radius: the lift takes the horocycle segments that close up to segments that close up. -/
theorem norm_proj_le_norm_proj_lift {k : {z : ℂ // z ≠ 0} → {z : ℂ // z ≠ 0}} (g : Space 2 ≃ᵢ Space 2) (hg : ∀ a, k (proj a) = proj (g a))
    (a : Space 2) : ‖(proj a : ℂ)‖ ≤ ‖(proj (g a) : ℂ)‖ := by
  let τ : HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1 :=
    HalfSpaceModel.translation (EuclideanSpace.single 0 ((1 : ℤ) : ℝ)) (by simp)
  let b : Space 2 := τ a
  have hb : proj b = proj a := proj_translate a 1 b rfl
  obtain ⟨m, hm⟩ := exists_translate_of_proj_eq
    (a := g a) (b := g b) (by rw [← hg, ← hg, hb])
  have hm0 : m ≠ 0 := fun h0 => by
    have hgb : g b = g a := Subtype.ext (by rw [hm, h0]; simp)
    have h1 : ((a : HalfSpaceModel 1).1 +
        (EuclideanSpace.single 0 ((1 : ℤ) : ℝ) : EuclideanSpace ℝ (Fin 2))) 0 =
        (a : HalfSpaceModel 1).1 0 :=
      congrArg (fun c : Space 2 => (c : HalfSpaceModel 1).1 0) (g.injective hgb)
    simp at h1
  have key : ∀ (x y : HalfSpaceModel 1) (r : ℝ), y.1 = x.1 + EuclideanSpace.single 0 r →
      Real.cosh (dist x y) = 1 + r ^ 2 / (2 * x.height * x.height) := by
    intro x y r h
    have hy : y.height = x.height := by simp [HalfSpaceModel.height, h]
    rw [HalfSpaceModel.cosh_dist, hy, h, sub_add_cancel_left, norm_neg]
    simp
  have h1 := key a b ((1 : ℤ) : ℝ) rfl
  have h2 := key (g a) (g b) (m : ℝ) hm
  have h0 : dist (α := HalfSpaceModel 1) (g a) (g b) = dist (α := HalfSpaceModel 1) a b :=
    g.dist_eq a b
  replace h2 := h1.symm.trans ((congrArg Real.cosh h0.symm).trans h2)
  rw [norm_proj, norm_proj]
  set y := HalfSpaceModel.height (n := 1) a
  set y' := HalfSpaceModel.height (n := 1) (g a)
  have hy : 0 < y := (a : HalfSpaceModel 1).2
  have hy' : 0 < y' := (g a : HalfSpaceModel 1).2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ m ^ 2 := (sq_pos_of_ne_zero hm0)
    exact_mod_cast this
  have h3 : y' ^ 2 = (m : ℝ) ^ 2 * y ^ 2 := by
    push_cast at h2
    field_simp at h2
    linarith
  nlinarith [sq_nonneg y]

/-- The exchange `z ↦ 1 / conj z` of the two ends of the cylinder. -/
def invert : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} where
  toFun z := ⟨(conj z.1)⁻¹, by simpa using z.2⟩
  invFun z := ⟨(conj z.1)⁻¹, by simpa using z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := ((Complex.continuous_conj.comp continuous_subtype_val).inv₀
    fun z => by simpa using z.2).subtype_mk fun z => by simpa using z.2
  continuous_invFun := ((Complex.continuous_conj.comp continuous_subtype_val).inv₀
    fun z => by simpa using z.2).subtype_mk fun z => by simpa using z.2

/-- The scaling `z ↦ c z` by a positive number. -/
def scale (c : ℝ) (hc : 0 < c) : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} where
  toFun z := ⟨c * z.1, mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') z.2⟩
  invFun z := ⟨(c : ℂ)⁻¹ * z.1, mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')) z.2⟩
  left_inv z := Subtype.ext (by simp [hc.ne'])
  right_inv z := Subtype.ext (by simp [hc.ne'])
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The exchange of the ends fixes the unit circle, so it is homotopic to the identity. -/
theorem homotopic_invert_refl :
    (invert : C({z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0})).Homotopic
      (Homeomorph.refl {z : ℂ // z ≠ 0} : C({z : ℂ // z ≠ 0}, {z : ℂ // z ≠ 0})) := by
  have hne : ∀ q : I × {z : ℂ // z ≠ 0},
      ((q.1 : ℝ) + (1 - (q.1 : ℝ)) / Complex.normSq q.2.1 : ℝ) ≠ 0 := fun q => by
    have h1 : 0 < Complex.normSq q.2.1 := Complex.normSq_pos.2 q.2.2
    rcases (q.1.2.1).eq_or_lt with h | h
    · rw [← h]
      simp [h1.ne']
    · exact (add_pos_of_pos_of_nonneg h (div_nonneg (by linarith [q.1.2.2]) h1.le)).ne'
  refine ⟨⟨⟨fun q => ⟨(((q.1 : ℝ) + (1 - (q.1 : ℝ)) / Complex.normSq q.2.1 : ℝ) : ℂ) * q.2.1,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (hne q)) q.2.2⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp ?_).mul
      (continuous_subtype_val.comp continuous_snd)) _
    exact (continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (Complex.continuous_normSq.comp (continuous_subtype_val.comp continuous_snd))
        fun q => (Complex.normSq_pos.2 q.2.2).ne')
  · intro z
    refine Subtype.ext ?_
    change (((0 : ℝ) + (1 - (0 : ℝ)) / Complex.normSq z.1 : ℝ) : ℂ) * z.1 = (conj z.1)⁻¹
    rw [Complex.inv_def (conj z.1), Complex.conj_conj, Complex.normSq_conj, zero_add, sub_zero,
      one_div, mul_comm]
  · intro z
    exact Subtype.ext (by simp)

/-- Scaling is isotopic to the identity. -/
theorem isotopicB_scale_refl {c : ℝ} (hc : 0 < c) :
    (scale c hc).IsotopicB (Homeomorph.refl _) := by
  have hpos : ∀ t : I, 0 < (1 - (t : ℝ)) * c + t := fun t => by
    rcases (t.2.1).eq_or_lt with h | h
    · rw [← h]
      simpa using hc
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t.2.2]) hc.le) h
  refine ⟨⟨⟨⟨fun q => ⟨(((1 - (q.1 : ℝ)) * c + q.1 : ℝ) : ℂ) * q.2.1,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos q.1).ne') q.2.2⟩, ?_⟩, ?_, ?_⟩, fun t => ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · intro z
    exact Subtype.ext (by simp [scale])
  · intro z
    exact Subtype.ext (by simp)
  · exact (scale _ (hpos t)).isHomeomorph

/-- The scaled structure is another one: the identity is no isometry from the structure of the
cusp onto the structure of the covering followed by a scaling. -/
theorem not_isIsometry_refl_scale :
    ¬ (ManifoldStructure.ofCovering isIsometricCovering_proj).IsIsometry
      (ManifoldStructure.ofCovering (isIsometricCovering_proj.homeomorph_comp
        (scale 2 two_pos))) (Homeomorph.refl _) := by
  intro h
  obtain ⟨g, hg⟩ := ManifoldStructure.exists_lift_of_isIsometry_ofCovering
    isIsometricCovering_proj _ h
  have hg' : ∀ a, (proj a : ℂ) = (2 : ℝ) * (proj (g a) : ℂ) := fun a =>
    congrArg Subtype.val (hg a)
  have h1 := norm_proj_le_norm_proj_lift (k := (scale 2 two_pos).symm) g
    (fun a => by rw [show proj a = scale 2 two_pos (proj (g a)) from hg a,
      Homeomorph.symm_apply_apply]) (logCoord.symm 0)
  have h2 := congrArg norm (hg' (logCoord.symm 0))
  rw [norm_mul, Complex.norm_real, Real.norm_two] at h2
  linarith [norm_pos_iff.2 (proj (g (logCoord.symm 0))).2]

/-- The map `z ↦ R / z` of the circle has no continuous logarithm. -/
theorem not_exists_log_div (R : ℂ) :
    ¬ ∃ L : C(Circle, ℂ), ∀ z : Circle, Complex.exp (L z) = R / (z : ℂ) := by
  rintro ⟨L, hL⟩
  let φ : ℝ → ℂ := fun θ => L (Circle.exp θ) + θ * Complex.I
  have hφ : Continuous φ := by fun_prop
  have hexp : ∀ θ, Complex.exp (φ θ) = R := fun θ => by
    rw [Complex.exp_add, hL, Circle.coe_exp, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have hR : R ≠ 0 := hexp 0 ▸ Complex.exp_ne_zero _
  have hconst : ∀ θ, φ θ = φ 0 := by
    intro θ
    refine congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hφ continuous_const ?_ 0 rfl) θ
    funext s
    exact Subtype.ext ((hexp s).trans (hexp 0).symm)
  have h := hconst (2 * π)
  simp only [φ, Circle.exp_two_pi, Circle.exp_zero] at h
  have h' := congrArg Complex.im h
  simp at h'

/-- **No isometry onto the exchanged cusp is isotopic to the identity**, although the exchange
is one and is homotopic to the identity. -/
theorem not_isotopicB_of_isIsometry_invert {h : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0}}
    (hh : (ManifoldStructure.ofCovering isIsometricCovering_proj).IsIsometry
      (ManifoldStructure.ofCovering (isIsometricCovering_proj.homeomorph_comp invert)) h) :
    ¬ h.IsotopicB (Homeomorph.refl _) := by
  rintro ⟨F⟩
  obtain ⟨g, hg⟩ := ManifoldStructure.exists_lift_of_isIsometry_ofCovering
    isIsometricCovering_proj _ hh
  -- the isometry reverses the radii
  have hnorm : ∀ w, ‖(h w : ℂ)‖ ≤ ‖(w : ℂ)‖⁻¹ := by
    intro w
    obtain ⟨a, rfl⟩ := isIsometricCovering_proj.surjective w
    have hk := norm_proj_le_norm_proj_lift (k := invert ∘ h) g
      (fun b => by rw [Function.comp_apply, show h (proj b) = invert (proj (g b)) from hg b]
                   exact Subtype.ext (by simp [invert])) a
    rw [show h (proj a) = invert (proj (g a)) from hg a]
    simp only [invert, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, norm_inv, Complex.norm_conj]
    exact inv_anti₀ (norm_pos_iff.2 (proj a).2) hk
  -- the circle and a far point
  let K : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨z, (Circle.coe_ne_zero z)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun z : Circle => ‖(h (K z) : ℂ)‖)
    (continuous_subtype_val.comp (h.continuous.comp K.continuous)).norm.continuousOn
  set m := ‖(h (K z₀) : ℂ)‖
  have hm : 0 < m := norm_pos_iff.2 (h (K z₀)).2
  set R : ℝ := max 2 (2 / m)
  have hR : 0 < R := lt_of_lt_of_le two_pos (le_max_left _ _)
  let a : {z : ℂ // z ≠ 0} := ⟨R, Complex.ofReal_ne_zero.2 hR.ne'⟩
  have ha : ∀ z, ‖(h a : ℂ)‖ < ‖(h (K z) : ℂ)‖ := fun z => by
    refine lt_of_le_of_lt (hnorm a) (lt_of_lt_of_le ?_ (hz₀ (mem_univ z)))
    rw [show ‖(a : ℂ)‖ = R by simp [a, abs_of_pos hR]]
    calc R⁻¹ ≤ (2 / m)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
      _ = m / 2 := by rw [inv_div]
      _ < m := half_lt_self hm
  have hKa : ∀ z, K z ≠ a := fun z hza => by
    have h1 := congrArg (fun w : {z : ℂ // z ≠ 0} => ‖(w : ℂ)‖) hza
    simp [a, abs_of_pos hR] at h1
    have h2 : ‖(K z : ℂ)‖ = 1 := Circle.norm_coe z
    simp only [h2] at h1
    linarith [le_max_left (2 : ℝ) (2 / m)]
  -- three homotopies from the constant `1` to `z ↦ -R / z`
  let one : C(Circle, {z : ℂ // z ≠ 0}) := .const _ ⟨1, one_ne_zero⟩
  let c₁ : C(Circle, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨((h (K z) : ℂ) - h a) / h (K z),
    div_ne_zero (sub_ne_zero.2 fun e => hKa z (h.injective (Subtype.ext e))) (h (K z)).2⟩,
    ((((continuous_subtype_val.comp (h.continuous.comp K.continuous)).sub continuous_const).div
      (continuous_subtype_val.comp (h.continuous.comp K.continuous))
      fun z => (h (K z)).2)).subtype_mk _⟩
  let c₂ : C(Circle, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨((z : ℂ) - R) / z,
    div_ne_zero (sub_ne_zero.2 fun e => hKa z (Subtype.ext e)) (Circle.coe_ne_zero z)⟩,
    (((continuous_subtype_val.sub continuous_const).div continuous_subtype_val
      fun z => (Circle.coe_ne_zero z))).subtype_mk _⟩
  let c₃ : C(Circle, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨(-R : ℂ) / z,
    div_ne_zero (neg_ne_zero.2 a.2) (Circle.coe_ne_zero z)⟩,
    (continuous_const.div continuous_subtype_val fun z => (Circle.coe_ne_zero z)).subtype_mk _⟩
  have h01 : one.Homotopic c₁ := by
    have hne : ∀ q : I × Circle, (h (K q.2) : ℂ) - (q.1 : ℝ) * h a ≠ 0 := fun q e => by
      have := congrArg norm (sub_eq_zero.1 e)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q.1.2.1] at this
      nlinarith [ha q.2, q.1.2.2, norm_nonneg (h a : ℂ)]
    have hK : Continuous fun q : I × Circle => (h (K q.2) : ℂ) :=
      continuous_subtype_val.comp (h.continuous.comp (K.continuous.comp continuous_snd))
    refine ⟨⟨⟨fun q => ⟨((h (K q.2) : ℂ) - (q.1 : ℝ) * h a) / h (K q.2),
      div_ne_zero (hne q) (h (K q.2)).2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact ((hK.sub ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const)).div hK
        fun q => (h (K q.2)).2).subtype_mk _
    · intro z
      exact Subtype.ext (by simp [one, (h (K z)).2])
    · intro z
      exact Subtype.ext (by simp [c₁])
  have h12 : c₁.Homotopic c₂ := by
    have hK : Continuous fun q : I × Circle => (F (q.1, K q.2) : ℂ) :=
      continuous_subtype_val.comp
        (F.continuous.comp (continuous_fst.prodMk (K.continuous.comp continuous_snd)))
    have ha' : Continuous fun q : I × Circle => (F (q.1, a) : ℂ) :=
      continuous_subtype_val.comp
        (F.continuous.comp (continuous_fst.prodMk continuous_const))
    refine ⟨⟨⟨fun q => ⟨((F (q.1, K q.2) : ℂ) - F (q.1, a)) / F (q.1, K q.2),
      div_ne_zero (sub_ne_zero.2 fun e =>
        hKa q.2 ((F.prop' q.1).injective (Subtype.ext e))) (F (q.1, K q.2)).2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact ((hK.sub ha').div hK fun q => (F (q.1, K q.2)).2).subtype_mk _
    · intro z
      refine Subtype.ext ?_
      change ((F (0, K z) : ℂ) - F (0, a)) / F (0, K z) = _
      erw [F.apply_zero, F.apply_zero]
      rfl
    · intro z
      refine Subtype.ext ?_
      change ((F (1, K z) : ℂ) - F (1, a)) / F (1, K z) = _
      erw [F.apply_one, F.apply_one]
      rfl
  have h23 : c₂.Homotopic c₃ := by
    have hne : ∀ q : I × Circle, (1 - (q.1 : ℝ) : ℝ) * (q.2 : ℂ) - R ≠ 0 := fun q e => by
      have := congrArg norm (sub_eq_zero.1 e)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [q.1.2.2]), Real.norm_of_nonneg hR.le] at this
      linarith [le_max_left (2 : ℝ) (2 / m), q.1.2.1]
    refine ⟨⟨⟨fun q => ⟨((1 - (q.1 : ℝ) : ℝ) * (q.2 : ℂ) - R) / q.2,
      div_ne_zero (hne q) (Circle.coe_ne_zero q.2)⟩, ?_⟩, ?_, ?_⟩⟩
    · exact ((((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)).sub continuous_const).div
        (continuous_subtype_val.comp continuous_snd) fun q => Circle.coe_ne_zero q.2).subtype_mk _
    · intro z
      refine Subtype.ext ?_
      simp
      rfl
    · intro z
      refine Subtype.ext ?_
      simp
      rfl
  obtain ⟨H⟩ := (h01.trans h12).trans h23
  let L := Complex.isCoveringMap_exp.liftHomotopy H.toContinuousMap (.const _ 0)
    fun z => Subtype.ext (by simp [one])
  refine not_exists_log_div (-R) ⟨⟨fun z => L (1, z), by fun_prop⟩, fun z => ?_⟩
  have hl := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap (.const _ 0)
    fun z => Subtype.ext (by simp [one])) (1, z)
  exact (congrArg Subtype.val hl).trans (congrArg Subtype.val (H.apply_one z))

end Hyperbolic.CuspCylinder

end
