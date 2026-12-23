/-
The open book of the Hopf link in the three-sphere.
-/
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Manifold.SphereChart
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Knot.SeifertMatrixAnnulus

/-!
# The open book of the Hopf link

The two great circles `z₂ = 0` and `z₁ = 0` of the three-sphere form a Hopf link.  Off them the
direction of `z₁ z₂` is a map to the circle; the points where it is `θ`, together with the two
circles, form an annulus, the page at `θ`.

* `Knot.HopfBook.link e`: the Hopf link, the first circle counterclockwise, the second in the
  direction given by the sign `e`;
* `Knot.HopfBook.isOfType_page`, `Knot.HopfBook.isSurfaceAt_page`,
  `Knot.HopfBook.isSurfaceWithEdgeAt_page`: a page is an annulus, smooth, with edge the link;
* `Knot.HopfBook.exists_trivialization`, `Knot.HopfBook.closure_image_fibre`: the angle is a
  fibre bundle, and the closures of its fibres are the pages;
* `Knot.HopfBook.inner_normal_eq_zero`, `Knot.HopfBook.det_nonneg`: the unit normal field of a page
  and the sign rule at the two circles.
-/

open scoped Manifold ContDiff
open Metric Set Knot.OpenBook Manifold

noncomputable section

namespace Knot.HopfBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The two great circles `t ↦ (cos t, sin t, 0, 0)` and `t ↦ (0, 0, cos t, e sin t)`. -/
def curve (e : ℤˣ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then !₂[Real.cos t, Real.sin t, 0, 0]
  else !₂[0, 0, Real.cos t, ((e : ℤ) : ℝ) * Real.sin t]

/-- The square of the real number of a sign is one. -/
theorem coe_sign_sq (e : ℤˣ) : ((e : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- The velocity of the first circle. -/
theorem hasDerivAt_curve_zero (e : ℤˣ) (t : ℝ) :
    HasDerivAt (curve e 0) !₂[-Real.sin t, Real.cos t, 0, 0] t := by
  rw [← (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm_apply_apply
    (!₂[-Real.sin t, Real.cos t, 0, 0])]
  have h : HasDerivAt (fun u => (![Real.cos u, Real.sin u, 0, 0] : Fin 4 → ℝ))
      ![-Real.sin t, Real.cos t, 0, 0] t := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The velocity of the second circle. -/
theorem hasDerivAt_curve_one (e : ℤˣ) (t : ℝ) :
    HasDerivAt (curve e 1) !₂[0, 0, -Real.sin t, ((e : ℤ) : ℝ) * Real.cos t] t := by
  have h : HasDerivAt (fun u => (![0, 0, Real.cos u, ((e : ℤ) : ℝ) * Real.sin u] : Fin 4 → ℝ))
      ![0, 0, -Real.sin t, ((e : ℤ) : ℝ) * Real.cos t] t := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using Real.hasDerivAt_cos t
    · simpa using (Real.hasDerivAt_sin t).const_mul (((e : ℤ) : ℝ))
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The Hopf link of the two great circles, the second one directed by the sign `e`. -/
def link (e : ℤˣ) : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve (curve e)
    (fun i => by
      rw [contDiff_euclidean]
      intro j
      fin_cases i <;> fin_cases j <;> simp [curve] <;> fun_prop)
    (fun i t => by
      have he := coe_sign_sq e
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
      fin_cases i <;> simp [curve, mul_pow, he])
    (fun i t => by
      fin_cases i <;> simp [curve, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i t h => by
      have he := coe_sign_sq e
      have hs := Real.sin_sq_add_cos_sq t
      fin_cases i
      · simp only [Fin.zero_eta] at h
        rw [(hasDerivAt_curve_zero e t).deriv] at h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
        simp at h0 h1
        simp [h0, h1] at hs
      · simp only [Fin.mk_one] at h
        rw [(hasDerivAt_curve_one e t).deriv] at h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
        simp at h0 h1
        simp [h0, h1] at hs)
    (fun i j s t h => by
      have hs := Real.sin_sq_add_cos_sq s
      have ht := Real.sin_sq_add_cos_sq t
      have key : Real.cos s = Real.cos t → Real.sin s = Real.sin t →
          ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hc hn => by
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj hc hn)
        exact ⟨k, by rw [hk]; ring⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
      have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
      fin_cases i <;> fin_cases j
      · simp [curve] at h0 h1
        exact ⟨rfl, key h0 h1⟩
      · simp [curve] at h0 h1
        simp [h0, h1] at hs
      · simp [curve] at h0 h1
        simp [← h0, ← h1] at ht
      · simp [curve] at h2 h3
        exact ⟨rfl, key h2 h3⟩)

/-- The link in coordinates. -/
theorem link_apply (e : ℤˣ) (i : Fin 2) (t : ℝ) :
    (link e i t : EuclideanSpace ℝ (Fin 4)) = curve e i t := rfl

/-- The two circles together: the zero set of `z₁ z₂`. -/
def core : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0}

/-- A complex number of modulus one is `cos t + i sin t` for some `t`. -/
theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = a ∧ Real.sin t = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, h, Real.sqrt_one]
  have hne : (⟨a, b⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg hne, hz, div_one],
    by rw [Complex.sin_arg, hz, div_one]⟩

/-- The image of the link is the zero set of `z₁ z₂`. -/
theorem carrier_link (e : ℤˣ) : (link e).carrier = core := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range, core, mem_ofPred_eq, mul_eq_zero]
  constructor
  · rintro ⟨i, t, rfl⟩
    fin_cases i
    · right
      apply Complex.ext <;> simp [link_apply, curve]
    · left
      apply Complex.ext <;> simp [link_apply, curve]
  · have hn := sq_add_sq_of_mem_sphere x
    rintro (h | h)
    · have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp at h0 h1
      rw [h, norm_zero, Complex.sq_norm, Complex.normSq_apply] at hn
      simp at hn
      have he := coe_sign_sq e
      obtain ⟨t, hc, hs⟩ := exists_cos_sin
        (a := (x : EuclideanSpace ℝ (Fin 4)) 2)
        (b := ((e : ℤ) : ℝ) * (x : EuclideanSpace ℝ (Fin 4)) 3) (by rw [mul_pow, he]; linarith)
      refine ⟨1, t, Subtype.ext ?_⟩
      rw [link_apply]
      ext j
      fin_cases j <;> simp [curve, h0, h1, hc, hs]
      rw [← mul_assoc, ← pow_two, he, one_mul]
    · have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp at h0 h1
      rw [h, norm_zero, Complex.sq_norm, Complex.normSq_apply] at hn
      simp at hn
      obtain ⟨t, hc, hs⟩ := exists_cos_sin (a := (x : EuclideanSpace ℝ (Fin 4)) 0)
        (b := (x : EuclideanSpace ℝ (Fin 4)) 1) (by linarith)
      refine ⟨0, t, Subtype.ext ?_⟩
      rw [link_apply]
      ext j
      fin_cases j <;> simp [curve, h0, h1, hc, hs]

/-- The product `z₁ z₂`, turned back by `θ`. -/
def twist (θ : Circle) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  starRingEnd ℂ (θ : ℂ) * (z₁ x * z₂ x)

/-- The page at the angle `θ`: the points where `z₁ z₂` is a non-negative multiple of `θ`. -/
def page (θ : Circle) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (twist θ (x : EuclideanSpace ℝ (Fin 4))).im = 0 ∧
    0 ≤ (twist θ (x : EuclideanSpace ℝ (Fin 4))).re}

/-- On the page, `z₁ z₂` is `θ` times its turned-back real part. -/
theorem mul_eq_of_mem_page {θ : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hx : x ∈ page θ) :
    z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4)) =
      ((twist θ (x : EuclideanSpace ℝ (Fin 4))).re : ℂ) * (θ : ℂ) := by
  have h1 : (θ : ℂ) * starRingEnd ℂ (θ : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have h : twist θ (x : EuclideanSpace ℝ (Fin 4)) =
      ((twist θ (x : EuclideanSpace ℝ (Fin 4))).re : ℂ) :=
    Complex.ext (by simp) (by simp [hx.1])
  rw [← h, twist]
  linear_combination -(z₁ (x : EuclideanSpace ℝ (Fin 4)) *
    z₂ (x : EuclideanSpace ℝ (Fin 4))) * h1

/-- Pages are closed. -/
theorem isClosed_page (θ : Circle) : IsClosed (page θ) := by
  have h : Continuous fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      twist θ (x : EuclideanSpace ℝ (Fin 4)) :=
    continuous_const.mul ((continuous_z₁.comp continuous_subtype_val).mul
      (continuous_z₂.comp continuous_subtype_val))
  exact (isClosed_eq (Complex.continuous_im.comp h) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp h))

/-! ### The parametrization of the pages -/

/-- The point with `z₁ = r u` and `z₂ = √(1 - r²) θ / u`. -/
def param (θ : Circle) (q : Circle × unitInterval) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨pt ((q.2 : ℝ) • (q.1 : ℂ))
      (Real.sqrt (1 - (q.2 : ℝ) ^ 2) • ((θ * q.1⁻¹ : Circle) : ℂ)),
    pt_mem_sphere (by
      have h0 : 0 ≤ (q.2 : ℝ) := q.2.2.1
      have h1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
      rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by nlinarith)]
      ring)⟩

/-- The parametrization is continuous. -/
theorem continuous_param :
    Continuous fun p : Circle × (Circle × unitInterval) => param p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) _
  · fun_prop
  · fun_prop

/-- The first coordinate of the parametrization. -/
theorem z₁_param (θ : Circle) (q : Circle × unitInterval) :
    z₁ (param θ q : EuclideanSpace ℝ (Fin 4)) = (q.2 : ℝ) • (q.1 : ℂ) := z₁_pt _ _

/-- The second coordinate of the parametrization. -/
theorem z₂_param (θ : Circle) (q : Circle × unitInterval) :
    z₂ (param θ q : EuclideanSpace ℝ (Fin 4)) =
      Real.sqrt (1 - (q.2 : ℝ) ^ 2) • ((θ * q.1⁻¹ : Circle) : ℂ) := z₂_pt _ _

/-- The product of the coordinates of the parametrization. -/
theorem mul_param (θ : Circle) (q : Circle × unitInterval) :
    z₁ (param θ q : EuclideanSpace ℝ (Fin 4)) * z₂ (param θ q : EuclideanSpace ℝ (Fin 4)) =
      (((q.2 : ℝ) * Real.sqrt (1 - (q.2 : ℝ) ^ 2) : ℝ) : ℂ) * (θ : ℂ) := by
  rw [z₁_param, z₂_param, Complex.real_smul, Complex.real_smul, Circle.coe_mul, Circle.coe_inv,
    Complex.ofReal_mul]
  field_simp [Circle.coe_ne_zero]

/-- A point is on the page when `z₁ z₂` is a non-negative multiple of `θ`. -/
theorem mem_page_of_mul_eq {θ : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {c : ℝ} (hc : 0 ≤ c)
    (h : z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4)) = c * θ) :
    x ∈ page θ := by
  have h1 : (θ : ℂ) * starRingEnd ℂ (θ : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have : twist θ (x : EuclideanSpace ℝ (Fin 4)) = c := by
    rw [twist, h]
    linear_combination (c : ℂ) * h1
  simp [page, this, hc]

/-- The parametrization lands in the page. -/
theorem param_mem_page (θ : Circle) (q : Circle × unitInterval) : param θ q ∈ page θ :=
  mem_page_of_mul_eq (mul_nonneg q.2.2.1 (Real.sqrt_nonneg _)) (mul_param θ q)

/-- The parametrization is injective. -/
theorem param_injective (θ : Circle) : Function.Injective (param θ) := by
  rintro ⟨u, r⟩ ⟨u', r'⟩ h
  have h1 := congrArg (fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      z₁ (x : EuclideanSpace ℝ (Fin 4))) h
  have h2 := congrArg (fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      z₂ (x : EuclideanSpace ℝ (Fin 4))) h
  simp only [z₁_param, z₂_param] at h1 h2
  have hr : (r : ℝ) = r' := by
    have := congrArg norm h1
    rwa [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Real.norm_of_nonneg r.2.1, Real.norm_of_nonneg r'.2.1] at this
  have hu : u = u' := by
    by_cases h0 : (r : ℝ) = 0
    · rw [← hr, h0] at h2
      simp at h2
      exact Circle.ext h2
    · rw [← hr] at h1
      exact Circle.ext (smul_right_injective ℂ h0 h1)
  exact Prod.ext hu (Subtype.ext hr)

/-- Every point of the page is a value of the parametrization. -/
theorem exists_param_eq {θ : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hx : x ∈ page θ) :
    ∃ q, param θ q = x ∧ (q.2 : ℝ) = ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ := by
  have hn := sq_add_sq_of_mem_sphere x
  have hm := mul_eq_of_mem_page hx
  set a := z₁ (x : EuclideanSpace ℝ (Fin 4)) with ha
  set b := z₂ (x : EuclideanSpace ℝ (Fin 4)) with hb
  set c := (twist θ (x : EuclideanSpace ℝ (Fin 4))).re
  have hr : ‖a‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, norm_z₁_le x⟩
  have hs : Real.sqrt (1 - ‖a‖ ^ 2) = ‖b‖ := by
    rw [show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : a = 0
  · have hb1 : ‖b‖ = 1 := by
      rw [h0, norm_zero] at hn
      nlinarith [norm_nonneg b]
    obtain ⟨β, hβ⟩ : ∃ β : Circle, (β : ℂ) = b := ⟨⟨b, mem_sphere_zero_iff_norm.2 hb1⟩, rfl⟩
    refine ⟨⟨θ * β⁻¹, ⟨‖a‖, hr⟩⟩, ?_, rfl⟩
    apply Subtype.ext
    rw [← pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4)), ← ha, ← hb, param]
    change pt _ _ = pt a b
    simp only [hs, hb1, one_smul]
    rw [h0, norm_zero, zero_smul, mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one, hβ]
  · have hu : ‖a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    refine ⟨⟨⟨a / ‖a‖, mem_sphere_zero_iff_norm.2 hu⟩, ⟨‖a‖, hr⟩⟩, ?_, rfl⟩
    apply Subtype.ext
    rw [← pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4)), ← ha, ← hb, param]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    change pt _ _ = pt a b
    congr 1
    · simp only [Complex.real_smul]
      field_simp
    · rw [hs, Complex.real_smul, Circle.coe_mul, Circle.coe_inv]
      have hc : ‖a‖ * ‖b‖ = c := by
        have := congrArg norm hm
        rwa [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hx.2] at this
      have hc' : ((‖a‖ : ℂ) * (‖b‖ : ℂ)) = (c : ℂ) := by exact_mod_cast hc
      field_simp
      linear_combination (θ : ℂ) * hc' - hm

/-- A page is an annulus. -/
def pageHomeomorph (θ : Circle) : Circle × unitInterval ≃ₜ page θ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun q => (⟨param θ q, param_mem_page θ q⟩ : page θ))
      ⟨fun _ _ h => param_injective θ (congrArg Subtype.val h),
        fun x => (exists_param_eq x.2).elim fun q hq => ⟨q, Subtype.ext hq.1⟩⟩)
    (Continuous.subtype_mk
      (continuous_param.comp (Continuous.prodMk continuous_const continuous_id)) _)

/-- A page is a surface of genus zero with two boundary circles. -/
theorem isOfType_page (θ : Circle) : Surface.IsOfType (page θ) 0 2 0 :=
  Surface.isOfType_cylinder.of_homeomorph (pageHomeomorph θ)

/-- A value of the parametrization is on a circle exactly at the two ends. -/
theorem param_mem_core_iff (θ : Circle) (q : Circle × unitInterval) :
    param θ q ∈ core ↔ (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1 := by
  change z₁ _ * z₂ _ = 0 ↔ _
  rw [mul_param, mul_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero, Real.sqrt_eq_zero']
  simp only [Circle.coe_ne_zero, or_false]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by nlinarith [q.2.2.1, q.2.2.2])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [h]; norm_num)

/-! ### The fibre bundle -/

/-- The direction of `z₁ z₂` off the link. -/
def proj (e : ℤˣ) (x : ↥((link e).carrierᶜ)) : Circle where
  val := z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4)) /
    ‖z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4))‖
  property := mem_sphere_zero_iff_norm.2 <| by
    have h : z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
      intro h
      exact x.2 ((Set.ext_iff.1 (carrier_link e) _).2 h)
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

/-- Neither coordinate vanishes off the link. -/
theorem ne_zero_of_compl (e : ℤˣ) (x : ↥((link e).carrierᶜ)) :
    z₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧ z₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  mul_ne_zero_iff.1 fun h => x.2 ((Set.ext_iff.1 (carrier_link e) _).2 h)

/-- The direction of `z₁ z₂` is continuous. -/
theorem continuous_proj (e : ℤˣ) : Continuous (proj e) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : ↥((link e).carrierᶜ) =>
      z₁ (x : EuclideanSpace ℝ (Fin 4)) * z₂ (x : EuclideanSpace ℝ (Fin 4)) :=
    (continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)).mul
      (continuous_z₂.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact h1.div (Complex.continuous_ofReal.comp h1.norm) fun x =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
      (mul_ne_zero (ne_zero_of_compl e x).1 (ne_zero_of_compl e x).2))

/-- The angle is `θ` exactly on the page at `θ`. -/
theorem proj_eq_iff (e : ℤˣ) (x : ↥((link e).carrierᶜ)) (θ : Circle) :
    proj e x = θ ↔ (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ page θ := by
  have hne := mul_ne_zero (ne_zero_of_compl e x).1 (ne_zero_of_compl e x).2
  constructor
  · rintro rfl
    refine mem_page_of_mul_eq (norm_nonneg (z₁ (x : EuclideanSpace ℝ (Fin 4)) *
      z₂ (x : EuclideanSpace ℝ (Fin 4)))) ?_
    change _ = _ * (_ / _)
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))]
  · intro hx
    have hm := mul_eq_of_mem_page hx
    apply Circle.ext
    change _ / _ = (θ : ℂ)
    rw [hm, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.2,
      mul_div_cancel_left₀]
    intro h0
    rw [hm, h0, zero_mul] at hne
    exact hne rfl

/-- The complement of the link is the product of the circle of angles with an open annulus. -/
def complHomeomorph (e : ℤˣ) :
    ↥((link e).carrierᶜ) ≃ₜ Circle × (Circle × Ioo (0 : ℝ) 1) where
  toFun x := (proj e x,
    (⟨z₁ (x : EuclideanSpace ℝ (Fin 4)) / ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 (ne_zero_of_compl e x).1)])⟩,
    ⟨‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖, norm_pos_iff.2 (ne_zero_of_compl e x).1, by
      have h := sq_add_sq_of_mem_sphere (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      have h2 := norm_pos_iff.2 (ne_zero_of_compl e x).2
      nlinarith [norm_nonneg (z₁ (x : EuclideanSpace ℝ (Fin 4)))]⟩))
  invFun q := ⟨param q.1 (q.2.1, ⟨q.2.2, q.2.2.2.1.le, q.2.2.2.2.le⟩), by
    rw [mem_compl_iff, carrier_link, param_mem_core_iff]
    rintro (h | h)
    · exact q.2.2.2.1.ne' h
    · exact q.2.2.2.2.ne h⟩
  left_inv x := by
    obtain ⟨q, hq, hr⟩ := exists_param_eq ((proj_eq_iff e x _).1 rfl)
    apply Subtype.ext
    rw [← hq]
    have h1 := z₁_param (proj e x) q
    rw [hq] at h1
    have hpos : (0 : ℝ) < q.2 := hr ▸ norm_pos_iff.2 (ne_zero_of_compl e x).1
    change param (proj e x) (_, _) = param (proj e x) q
    refine congrArg (param (proj e x)) (Prod.ext (Circle.ext ?_) (Subtype.ext hr.symm))
    change z₁ (x : EuclideanSpace ℝ (Fin 4)) / _ = (q.1 : ℂ)
    rw [← hr, h1, Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
  right_inv q := by
    obtain ⟨θ, u, r⟩ := q
    have h0 : 0 ≤ (r : ℝ) := r.2.1.le
    have hn : ‖(r : ℝ) • (u : ℂ)‖ = r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0]
    refine Prod.ext ((proj_eq_iff e _ _).2 (param_mem_page _ _))
      (Prod.ext (Circle.ext ?_) (Subtype.ext ?_))
    · change z₁ (param θ _ : EuclideanSpace ℝ (Fin 4)) / _ = (u : ℂ)
      rw [z₁_param, hn, Complex.real_smul,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 r.2.1.ne')]
    · change ‖z₁ (param θ _ : EuclideanSpace ℝ (Fin 4))‖ = r
      rw [z₁_param, hn]
  continuous_toFun := by
    have h1 : Continuous fun x : ↥((link e).carrierᶜ) => z₁ (x : EuclideanSpace ℝ (Fin 4)) :=
      continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (continuous_proj e).prodMk ((Continuous.subtype_mk (h1.div
      (Complex.continuous_ofReal.comp h1.norm) fun x => Complex.ofReal_ne_zero.2
        (norm_ne_zero_iff.2 (ne_zero_of_compl e x).1)) _).prodMk (Continuous.subtype_mk h1.norm _))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_param.comp (continuous_fst.prodMk ?_)) _
    fun_prop

/-- The angle is locally trivial. -/
theorem exists_trivialization (e : ℤˣ) (z : Circle) :
    ∃ T : Bundle.Trivialization (proj e ⁻¹' {z}) (proj e), z ∈ T.baseSet :=
  OpenBook.exists_trivialization_preimage
    ({ toOpenPartialHomeomorph := (complHomeomorph e).toOpenPartialHomeomorph
       baseSet := univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ => by simp [complHomeomorph] } :
      Bundle.Trivialization (Circle × Ioo (0 : ℝ) 1) (proj e)) (mem_univ z)

/-- The closure of the fibre over `θ` is the page at `θ`. -/
theorem closure_image_fibre (e : ℤˣ) (θ : Circle) :
    closure (Subtype.val '' (proj e ⁻¹' {θ})) = page θ := by
  have himage : Subtype.val '' (proj e ⁻¹' {θ}) = page θ \ core := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(proj_eq_iff e y θ).1 hy, by rw [← carrier_link e]; exact y.2⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, by rwa [mem_compl_iff, carrier_link]⟩, (proj_eq_iff e _ θ).2 hx, rfl⟩
  rw [himage]
  refine Subset.antisymm ((isClosed_page θ).closure_subset_iff.2 sdiff_subset) fun x hx => ?_
  obtain ⟨q, rfl, -⟩ := exists_param_eq hx
  let S : Set (Circle × unitInterval) := univ ×ˢ {r : unitInterval | (r : ℝ) ∈ Ioo (0 : ℝ) 1}
  have hS : closure S = univ := by
    rw [closure_prod_eq, closure_univ]
    have : closure {r : unitInterval | (r : ℝ) ∈ Ioo (0 : ℝ) 1} = univ := by
      refine eq_univ_of_forall fun r => closure_subtype.2 ?_
      have himg : ((↑) : unitInterval → ℝ) '' {r | (r : ℝ) ∈ Ioo (0 : ℝ) 1} = Ioo 0 1 := by
        rw [show {r : unitInterval | (r : ℝ) ∈ Ioo (0 : ℝ) 1} = Subtype.val ⁻¹' Ioo 0 1 from rfl,
          Subtype.image_preimage_coe, inter_eq_right]
        exact Ioo_subset_Icc_self
      rw [himg, closure_Ioo zero_ne_one]
      exact r.2
    rw [this, univ_prod_univ]
  have hmem := image_closure_subset_closure_image
    (continuous_param.comp (continuous_const.prodMk continuous_id) : Continuous (param θ))
    ⟨q, by rw [hS]; exact mem_univ q, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨param_mem_page θ q, fun h => ?_⟩
  rcases (param_mem_core_iff θ q).1 h with h' | h'
  · exact hq.2.1.ne' h'
  · exact hq.2.2.ne h'

/-! ### Charts -/

/-- The change of coordinates after the central projection that straightens the page at `θ`: from
the coordinates `u, v, w` to `Im ζ, Re ζ, u`, where `θ ζ = (1 + i u) (v + i w)`. -/
def straighten (θ : Circle) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(θ : ℂ).re * (y 2 + y 0 * y 1) - (θ : ℂ).im * (y 1 - y 0 * y 2),
    (θ : ℂ).re * (y 1 - y 0 * y 2) + (θ : ℂ).im * (y 2 + y 0 * y 1),
    y 0]

/-- The inverse of `straighten`. -/
def unstraighten (θ : Circle) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 2,
    ((θ : ℂ).re * y 1 - (θ : ℂ).im * y 0 + y 2 * ((θ : ℂ).re * y 0 + (θ : ℂ).im * y 1)) /
      (1 + y 2 ^ 2),
    ((θ : ℂ).re * y 0 + (θ : ℂ).im * y 1 - y 2 * ((θ : ℂ).re * y 1 - (θ : ℂ).im * y 0)) /
      (1 + y 2 ^ 2)]

/-- The real and imaginary parts of a point of the circle have squares adding up to one. -/
theorem re_sq_add_im_sq (θ : Circle) : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
  have h : Complex.normSq (θ : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  rw [Complex.normSq_apply] at h
  linarith

/-- `straighten` as a homeomorphism of `ℝ³`. -/
def straightenHomeomorph (θ : Circle) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := straighten θ
  invFun := unstraighten θ
  left_inv y := by
    have h := re_sq_add_im_sq θ
    have hp : (1 : ℝ) + y 0 ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp [straighten, unstraighten] <;> field_simp
    · linear_combination (y 1 * (1 + y 0 ^ 2)) * h
    · linear_combination (y 2 * (1 + y 0 ^ 2)) * h
  right_inv y := by
    have h := re_sq_add_im_sq θ
    have hp : (1 : ℝ) + y 2 ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp [straighten, unstraighten] <;> field_simp
    · linear_combination (y 0 * (1 + y 2 ^ 2)) * h
    · linear_combination (y 1 * (1 + y 2 ^ 2)) * h
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop (disch := intros; positivity)

/-- The chart of the hemisphere `x₀ > 0` adapted to the page at `θ`. -/
def chart (θ : Circle) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) :=
  gnomonicChart.trans (straightenHomeomorph θ).toOpenPartialHomeomorph

/-- The adapted chart belongs to the maximal atlas. -/
theorem chart_mem_maximalAtlas (θ : Circle) :
    chart θ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hs : ContDiff ℝ ∞ (straighten θ) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [straighten] <;> fun_prop
  have hu : ContDiff ℝ ∞ (unstraighten θ) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [unstraighten] <;> fun_prop (disch := intros; positivity)
  refine (chart θ).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact hs.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (gnomonicChart_mem_maximalAtlas ∞)).mono
        fun x hx => hx.1)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas (gnomonicChart_mem_maximalAtlas ∞)).comp
      hu.contMDiff.contMDiffOn fun y _ => mem_univ _

/-- In the central projection, `z₁ z₂` is a positive multiple of `(1 + i u) (v + i w)`. -/
theorem twist_gnomonicInvFun (θ : Circle) (y : EuclideanSpace ℝ (Fin 3)) :
    twist θ (gnomonicInvFun y) = ((((Real.sqrt (1 + ‖y‖ ^ 2))⁻¹) ^ 2 : ℝ) : ℂ) *
      ((straighten θ y 1 : ℂ) + (straighten θ y 0 : ℂ) * Complex.I) := by
  have h : ((straighten θ y 1 : ℂ) + (straighten θ y 0 : ℂ) * Complex.I) =
      starRingEnd ℂ (θ : ℂ) * ((1 + (y 0 : ℂ) * Complex.I) *
        ((y 1 : ℂ) + (y 2 : ℂ) * Complex.I)) := by
    apply Complex.ext <;> simp [straighten]; ring
  rw [h, twist, z₁, z₂, gnomonicInvFun_apply_zero, gnomonicInvFun_apply_one,
    gnomonicInvFun_apply_two, gnomonicInvFun_apply_three]
  push_cast
  ring

/-- The adapted chart carries the page onto the half-plane and the link onto its edge. -/
theorem chart_image (θ : Circle) :
    chart θ '' ((chart θ).source ∩ page θ) =
        (chart θ).target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      chart θ '' ((chart θ).source ∩ core) =
        (chart θ).target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  have hpos : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < ((Real.sqrt (1 + ‖y‖ ^ 2))⁻¹) ^ 2 :=
    fun y => pow_pos (inv_pos.2 (sqrt_one_add_norm_sq_pos y)) 2
  have hst : ∀ y, straighten θ (unstraighten θ y) = y := (straightenHomeomorph θ).apply_symm_apply
  constructor <;> rw [(chart θ).image_source_inter_eq'] <;> congr 1 <;> ext y
  · change (twist θ (gnomonicInvFun (unstraighten θ y))).im = 0 ∧
      0 ≤ (twist θ (gnomonicInvFun (unstraighten θ y))).re ↔ _
    rw [twist_gnomonicInvFun, hst, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
      mul_eq_zero, or_iff_right (hpos _).ne', mul_nonneg_iff_of_pos_left (hpos _)]
    simp
  · change z₁ (gnomonicInvFun (unstraighten θ y)) * z₂ (gnomonicInvFun (unstraighten θ y)) = 0 ↔ _
    rw [← mul_right_inj' (show starRingEnd ℂ (θ : ℂ) ≠ 0 by
      simp [Circle.coe_ne_zero]), mul_zero]
    change twist θ _ = 0 ↔ _
    rw [twist_gnomonicInvFun, hst, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.2 (hpos _).ne')]
    simp [Complex.ext_iff, and_comm]

/-- The rotation `(z₁, z₂) ↦ (α z₁, z₂)`. -/
def rotFirstTwo (α : Circle) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  swapPairs.trans ((rotLastTwo α).trans swapPairs)

/-- The exchange of the pairs of coordinates exchanges `z₁` and `z₂`. -/
theorem z_swapPairs (x : EuclideanSpace ℝ (Fin 4)) :
    z₁ (swapPairs x) = z₂ x ∧ z₂ (swapPairs x) = z₁ x := by
  constructor <;> apply Complex.ext <;> simp [swapPairs_apply]

/-- The rotation of the first pair in complex coordinates. -/
theorem z_rotFirstTwo (α : Circle) (x : EuclideanSpace ℝ (Fin 4)) :
    z₁ (rotFirstTwo α x) = α * z₁ x ∧ z₂ (rotFirstTwo α x) = z₂ x := by
  have h : ∀ v, z₁ (rotLastTwo α v) = z₁ v := fun v => by apply Complex.ext <;> simp
  simp [rotFirstTwo, z_swapPairs, z₂_rotLastTwo, h]

/-- Near a point of a page with `x₀ > 0` the adapted chart straightens it. -/
theorem exists_chart_of_pos (θ : Circle) {p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : 0 < (p : EuclideanSpace ℝ (Fin 4)) 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p ∈ φ.source ∧
      φ '' (φ.source ∩ page θ) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ core) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
  ⟨chart θ, chart_mem_maximalAtlas θ, ⟨hp, mem_univ _⟩, chart_image θ⟩

/-- Near a point with `z₁ ≠ 0` some chart straightens the page. -/
theorem exists_chart_of_ne_zero (θ : Circle) {p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : z₁ (p : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p ∈ φ.source ∧
      φ '' (φ.source ∩ page θ) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ core) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  obtain ⟨α, hα⟩ : ∃ α : Circle, (α : ℂ) * ‖z₁ (p : EuclideanSpace ℝ (Fin 4))‖ =
      z₁ (p : EuclideanSpace ℝ (Fin 4)) := by
    refine ⟨⟨z₁ (p : EuclideanSpace ℝ (Fin 4)) / ‖z₁ (p : EuclideanSpace ℝ (Fin 4))‖,
      mem_sphere_zero_iff_norm.2 ?_⟩, div_mul_cancel₀ _ ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp)]
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  have hsymm : ∀ v, z₁ ((rotFirstTwo α).symm v) = starRingEnd ℂ (α : ℂ) * z₁ v ∧
      z₂ ((rotFirstTwo α).symm v) = z₂ v := fun v => by
    obtain ⟨h1, h2⟩ := z_rotFirstTwo α ((rotFirstTwo α).symm v)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1 h2
    refine ⟨?_, h2.symm⟩
    rw [h1, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Circle.norm_coe]
    simp
  refine exists_chart_image_eq_and_of_diffeomorph (sphereDiffeomorph (n := 3) (rotFirstTwo α))
    le_top (Diffeomorph.apply_symm_apply _ p) (F := page (θ * α⁻¹)) (C := core) ?_ ?_
    (exists_chart_of_pos _ ?_)
  · rw [sphereDiffeomorph_image]
    ext x
    change (twist (θ * α⁻¹) ((rotFirstTwo α).symm (x : EuclideanSpace ℝ (Fin 4)))).im = 0 ∧
      0 ≤ (twist (θ * α⁻¹) ((rotFirstTwo α).symm (x : EuclideanSpace ℝ (Fin 4)))).re ↔
        (twist θ (x : EuclideanSpace ℝ (Fin 4))).im = 0 ∧
          0 ≤ (twist θ (x : EuclideanSpace ℝ (Fin 4))).re
    have : twist (θ * α⁻¹) ((rotFirstTwo α).symm (x : EuclideanSpace ℝ (Fin 4))) =
        twist θ (x : EuclideanSpace ℝ (Fin 4)) := by
      have h1 : (α : ℂ) * starRingEnd ℂ (α : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        simp
      rw [twist, twist, (hsymm _).1, (hsymm _).2, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul,
        Complex.conj_conj]
      linear_combination (starRingEnd ℂ (θ : ℂ) * (z₁ (x : EuclideanSpace ℝ (Fin 4)) *
        z₂ (x : EuclideanSpace ℝ (Fin 4)))) * h1
    rw [this]
  · rw [sphereDiffeomorph_image]
    ext x
    change z₁ ((rotFirstTwo α).symm (x : EuclideanSpace ℝ (Fin 4))) * z₂ ((rotFirstTwo α).symm
      (x : EuclideanSpace ℝ (Fin 4))) = 0 ↔ _ = 0
    rw [(hsymm _).1, (hsymm _).2, mul_assoc, mul_eq_zero]
    simp [Circle.coe_ne_zero]
  · rw [coe_sphereDiffeomorph_symm, ← z₁_re, (hsymm _).1, ← hα, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simpa using hp

/-- Near every point some chart straightens the page. -/
theorem exists_chart_page (θ : Circle) (p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p ∈ φ.source ∧
      φ '' (φ.source ∩ page θ) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ core) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  by_cases hp : z₁ (p : EuclideanSpace ℝ (Fin 4)) = 0
  · refine exists_chart_image_eq_and_of_diffeomorph (sphereDiffeomorph (n := 3) swapPairs) le_top
      (Diffeomorph.apply_symm_apply _ p) (F := page θ) (C := core) ?_ ?_
      (exists_chart_of_ne_zero θ ?_)
    · rw [sphereDiffeomorph_image, swapPairs_symm]
      ext x
      change (twist θ (swapPairs (x : EuclideanSpace ℝ (Fin 4)))).im = 0 ∧
        0 ≤ (twist θ (swapPairs (x : EuclideanSpace ℝ (Fin 4)))).re ↔ _
      rw [twist, (z_swapPairs _).1, (z_swapPairs _).2, mul_comm (z₂ _)]
      rfl
    · rw [sphereDiffeomorph_image, swapPairs_symm]
      ext x
      change z₁ (swapPairs (x : EuclideanSpace ℝ (Fin 4))) *
        z₂ (swapPairs (x : EuclideanSpace ℝ (Fin 4))) = 0 ↔ _ = 0
      rw [(z_swapPairs _).1, (z_swapPairs _).2, mul_comm]
    · rw [coe_sphereDiffeomorph_symm, swapPairs_symm, (z_swapPairs _).1]
      intro h
      have := sq_add_sq_of_mem_sphere p
      rw [hp, h] at this
      norm_num at this
  · exact exists_chart_of_ne_zero θ hp

/-- A page is a smooth surface with edge the link at the points of the link. -/
theorem isSurfaceWithEdgeAt_page (e : ℤˣ) (θ : Circle)
    {p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (_hp : p ∈ (link e).carrier) :
    IsSurfaceWithEdgeAt (page θ) (link e).carrier p := by
  rw [carrier_link]
  exact exists_chart_page θ p

/-- A page is a smooth surface off the link. -/
theorem isSurfaceAt_page (e : ℤˣ) (θ : Circle) {p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : p ∈ page θ \ (link e).carrier) :
    IsSurfaceAt (page θ) p := by
  rw [carrier_link] at hp
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := exists_chart_page θ p
  have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hp1 : 0 < φ p 1 := by
    obtain ⟨h0, h1⟩ := (hF.subset (mem_image_of_mem φ ⟨hpφ, hp.1⟩)).2
    refine lt_of_le_of_ne h1 fun h => hp.2 ?_
    obtain ⟨q, ⟨hq, hqC⟩, hqp⟩ :=
      hC.superset (⟨φ.map_source hpφ, h0, h.symm⟩ : φ p ∈ φ.target ∩
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0})
    rwa [← φ.injOn hq hpφ hqp]
  refine ⟨φ.restr (φ.source ∩ φ ⁻¹' {y | 0 < y 1}), restr_mem_maximalAtlas _ hφ
    (φ.isOpen_inter_preimage hU), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, (φ.isOpen_inter_preimage hU).interior_eq]
    exact ⟨hpφ, hpφ, hp1⟩
  · rw [φ.restr_source' _ (φ.isOpen_inter_preimage hU)]
    ext y
    simp only [mem_image, mem_inter_iff, OpenPartialHomeomorph.restr_apply, mem_ofPred_eq,
      OpenPartialHomeomorph.restr_target, (φ.isOpen_inter_preimage hU).interior_eq, mem_preimage]
    constructor
    · rintro ⟨x, ⟨⟨hx, -, hx1⟩, hxF⟩, rfl⟩
      have h := hF.subset (mem_image_of_mem φ ⟨hx, hxF⟩)
      exact ⟨⟨φ.map_source hx, by rw [φ.left_inv hx]; exact hx, by
        rw [φ.left_inv hx]; exact hx1⟩, h.2.1⟩
    · rintro ⟨⟨hy, hys, hy1⟩, h0⟩
      rw [φ.right_inv hy] at hy1
      obtain ⟨x, ⟨hx, hxF⟩, rfl⟩ := hF.superset (⟨hy, h0, hy1.le⟩ : y ∈ φ.target ∩
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
      exact ⟨x, ⟨⟨hx, hx, hy1⟩, hxF⟩, rfl⟩

/-! ### Velocities -/

/-- The unit normal field of the page at `θ`: `(z₁, z₂) ↦ i θ (conj z₂, conj z₁)`. -/
def normal (θ : Circle) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(θ : ℂ).re * y 3 - (θ : ℂ).im * y 2, (θ : ℂ).re * y 2 + (θ : ℂ).im * y 3,
    (θ : ℂ).re * y 1 - (θ : ℂ).im * y 0, (θ : ℂ).re * y 0 + (θ : ℂ).im * y 1]

/-- The derivative of `Re (conj θ z₁ z₂)` at `y` along `w`. -/
def dRe (θ : Circle) (y w : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  w 0 * ((θ : ℂ).re * y 2 + (θ : ℂ).im * y 3) + w 1 * (-(θ : ℂ).re * y 3 + (θ : ℂ).im * y 2) +
    w 2 * ((θ : ℂ).re * y 0 + (θ : ℂ).im * y 1) + w 3 * (-(θ : ℂ).re * y 1 + (θ : ℂ).im * y 0)

/-- The normal field is smooth. -/
theorem contDiff_normal (θ : Circle) : ContDiff ℝ ∞ (normal θ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [normal] <;> fun_prop

/-- The normal field has length one on the page and is tangent to the sphere. -/
theorem norm_normal {θ : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hx : x ∈ page θ) :
    ‖normal θ x‖ = 1 ∧ inner ℝ (normal θ x) (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  have hn : ∑ i, (x : EuclideanSpace ℝ (Fin 4)) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [Fin.sum_univ_four] at hn
  have hc := re_sq_add_im_sq θ
  have h0 := hx.1
  simp [twist] at h0
  constructor
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp [normal]
    linear_combination hn * ((θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2) + hc
  · simp [normal, PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination 2 * h0

/-- A velocity of a curve in the page is orthogonal to the normal field and to the position, and
at a point of the link it does not decrease `Re (conj θ z₁ z₂)`. -/
theorem inner_normal_eq_zero {θ : Circle} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {w : EuclideanSpace ℝ (Fin 4)} (hγ : ∀ s, 0 ≤ s → γ s ∈ Subtype.val '' page θ)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (normal θ (γ 0)) w = 0 ∧ inner ℝ (γ 0) w = 0 ∧
      ((twist θ (γ 0)).re = 0 → 0 ≤ dRe θ (γ 0) w) := by
  have hc : ∀ i, HasDerivWithinAt (fun s => γ s i) (w i) (Ici 0) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw
  have hmem : ∀ s, 0 ≤ s → (twist θ (γ s)).im = 0 ∧ 0 ≤ (twist θ (γ s)).re ∧ ‖γ s‖ = 1 :=
    fun s hs => by
      obtain ⟨x, hx, h⟩ := hγ s hs
      rw [← h]
      exact ⟨hx.1, hx.2, mem_sphere_zero_iff_norm.1 x.2⟩
  have hF : ∀ y : EuclideanSpace ℝ (Fin 4), (twist θ y).im =
      (θ : ℂ).re * (y 0 * y 3 + y 1 * y 2) - (θ : ℂ).im * (y 0 * y 2 - y 1 * y 3) := fun y => by
    simp [twist]
    ring
  have hG : ∀ y : EuclideanSpace ℝ (Fin 4), (twist θ y).re =
      (θ : ℂ).re * (y 0 * y 2 - y 1 * y 3) + (θ : ℂ).im * (y 0 * y 3 + y 1 * y 2) := fun y => by
    simp [twist]
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · have h1 := ((((hc 0).mul (hc 3)).add ((hc 1).mul (hc 2))).const_mul (θ : ℂ).re).sub
      ((((hc 0).mul (hc 2)).sub ((hc 1).mul (hc 3))).const_mul (θ : ℂ).im)
    have h2 := (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr
      (f₁ := fun s => (twist θ (γ s)).im) (fun s hs => (hmem s hs).1) (hmem 0 le_rfl).1
    simp only [hF] at h2
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
    simp [normal, PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination h3
  · have h1 := (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add
      (((hc 2).mul (hc 2)).add ((hc 3).mul (hc 3)))
    have hn : ∀ s, 0 ≤ s →
        γ s 0 * γ s 0 + γ s 1 * γ s 1 + (γ s 2 * γ s 2 + γ s 3 * γ s 3) = 1 := fun s hs => by
      have h := EuclideanSpace.real_norm_sq_eq (γ s)
      rw [(hmem s hs).2.2, Fin.sum_univ_four] at h
      linarith
    have h2 := (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)).congr
      (f₁ := fun s => γ s 0 * γ s 0 + γ s 1 * γ s 1 + (γ s 2 * γ s 2 + γ s 3 * γ s 3))
      (fun s hs => hn s hs) (hn 0 le_rfl)
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    linear_combination h3 / 2
  · have h1 := (((((hc 0).mul (hc 2)).sub ((hc 1).mul (hc 3))).const_mul (θ : ℂ).re).add
      ((((hc 0).mul (hc 3)).add ((hc 1).mul (hc 2))).const_mul (θ : ℂ).im)).neg
    rw [hG] at h0
    have h2 := nonpos_of_hasDerivWithinAt_Ici h1 fun s hs => by
      have h := (hmem s hs).2.1
      rw [hG] at h
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      linarith
    simp only [dRe]
    linarith

/-- At the link the frame `(x, w, normal, L')` of a velocity `w` of the page is positive when both
circles run counterclockwise, and the sign at the second circle is that of its direction. -/
theorem det_nonneg {θ : Circle} (e : ℤˣ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {w : EuclideanSpace ℝ (Fin 4)} (hγ : ∀ s, 0 ≤ s → γ s ∈ Subtype.val '' page θ)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) (i : Fin 2) (t : ℝ) (h : γ 0 = curve e i t) :
    0 ≤ (if i = 0 then 1 else ((e : ℤ) : ℝ)) *
      (Matrix.of ![(γ 0).ofLp, w.ofLp, (normal θ (γ 0)).ofLp,
        (deriv (curve e i) t).ofLp]).det := by
  have hd := (inner_normal_eq_zero hγ hw).2.2
  rw [h] at hd ⊢
  have he := coe_sign_sq e
  have ht := Real.sin_sq_add_cos_sq t
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [(hasDerivAt_curve_zero e t).deriv]
    have hd' := hd (by simp [twist, curve])
    simp [dRe, curve] at hd'
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, curve, normal, Fin.succAbove]
    nlinarith
  · rw [(hasDerivAt_curve_one e t).deriv]
    have hd' := hd (by simp [twist, curve])
    simp [dRe, curve] at hd'
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, curve, normal, Fin.succAbove] at hd' ⊢ <;>
      nlinarith

end Knot.HopfBook
