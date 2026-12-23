/-
Caps of planes at infinity and their feet.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Sphere

/-!
# Caps of planes

The cap of an oriented plane is the open set of the sphere at infinity on which its ideal value is
negative. It is connected, moves with the isometries, and its points correspond to the points of
the plane by the orthogonal projection: a point of the cap and its foot have proportional values
for all planes orthogonal to the given one.

## Main results

* `Hyperbolic.Wall.exists_foot`: the foot of a point of the cap.
* `Hyperbolic.Wall.exists_idealValue_of_value_eq_zero`: the point of the cap over a point of the
  plane.
* `Hyperbolic.Wall.exists_idealValue_neg_neg`: caps of orthogonal planes meet.
* `Hyperbolic.Wall.isPreconnected_cap`: caps are connected.
-/

open Filter Topology Set Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic

namespace Wall

variable (u v : Wall)

/-- The points at infinity on the negative side of a plane. -/
def cap : Set (OnePoint ℂ) := {w | u.idealValue w < 0}

/-- A cap is open. -/
theorem isOpen_cap : IsOpen u.cap := by
  rw [cap, ← innerShadow_value_neg]
  exact isOpen_innerShadow _

/-- An isometry carrying one plane to another carries the cap to the cap. -/
theorem sphereMap_mem_cap_iff {u v : Wall} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, v.value (g p) = u.value p) (w : OnePoint ℂ) :
    sphereMap g w ∈ v.cap ↔ w ∈ u.cap := by
  rw [cap, cap, ← innerShadow_value_neg, ← innerShadow_value_neg, sphereMap_mem_innerShadow_iff]
  simp only [preimage_ofPred_eq, h]

/-- An isometry carrying one plane to another preserves the sign of the ideal value. -/
theorem idealValue_sphereMap_nonneg_iff {u v : Wall} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, v.value (g p) = u.value p) (w : OnePoint ℂ) :
    0 ≤ v.idealValue (sphereMap g w) ↔ 0 ≤ u.idealValue w := by
  simpa [cap] using (sphereMap_mem_cap_iff h w).not

/-- The cap of a plane is preserved by the reflection in an orthogonal one. -/
theorem sphereMap_refl_mem_cap_iff {u v : Wall} (h : v.inner u = 0) (w : OnePoint ℂ) :
    sphereMap v.refl w ∈ u.cap ↔ w ∈ u.cap :=
  sphereMap_mem_cap_iff (fun p => by simp [value_refl, h]) w

/-- The product with a reflected plane. -/
theorem inner_reflect (k : Wall) :
    u.inner (k.reflect v) = u.inner v - 2 * k.inner v * u.inner k := by
  simp only [inner, reflect, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re,
    conj_im]
  ring

/-- The ideal value of a reflected plane. -/
theorem idealValue_reflect (k : Wall) (w : OnePoint ℂ) :
    (k.reflect v).idealValue w = v.idealValue w - 2 * k.inner v * k.idealValue w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [idealValue_coe, boundaryValue, reflect, map_sub, map_mul, conj_ofReal, sub_mul,
      sub_re, mul_re, mul_im, ofReal_re, ofReal_im]
    ring

/-- **The foot of a point of the cap**: a point of hyperbolic space whose values on the planes
orthogonal to the given one are proportional to those of the point at infinity. -/
theorem exists_foot {w : OnePoint ℂ} (hw : w ∈ u.cap) :
    ∃ q, ∃ k > 0, ∀ v : Wall, u.inner v = 0 → v.value q = k * v.idealValue w := by
  have hn := u.normal
  induction w using OnePoint.rec with
  | infty =>
    have ha : u.a < 0 := hw
    refine ⟨UpperHalfSpace.mk (-u.b / u.a) (-1 / u.a) (div_pos_of_neg_of_neg (by norm_num) ha),
      -2 / u.a, div_pos_of_neg_of_neg (by norm_num) ha, fun v hv => ?_⟩
    have hp := (UpperHalfSpace.mk (-u.b / u.a) (-1 / u.a)
      (div_pos_of_neg_of_neg (by norm_num) ha)).t_pos
    refine mul_left_cancel₀ hp.ne' ?_
    rw [mul_value, idealValue_infty]
    have ha' : u.a ≠ 0 := ha.ne
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, boundaryValue, inner, normSq_apply,
      neg_re, neg_im, mul_re, conj_re, conj_im, div_ofReal_re, div_ofReal_im] at hv hn ⊢
    field_simp
    linear_combination v.a * hn - 2 * u.a * hv
  | coe y =>
    have hf : u.boundaryValue y < 0 := hw
    have hD : 0 < 1 + u.a * (u.boundaryValue y / 2) := by
      have h := normSq_nonneg (u.b + u.a * y)
      have e : normSq (u.b + u.a * y) = 1 + u.a * u.boundaryValue y := by
        simp only [boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
          ofReal_re, ofReal_im] at hn ⊢
        linear_combination hn
      linarith
    set s := u.boundaryValue y / 2 with hs
    set D := 1 + u.a * s with hDdef
    refine ⟨UpperHalfSpace.mk ((y - s * u.b) / D) (-s / D) (div_pos (by linarith) hD),
      -1 / s, div_pos_of_neg_of_neg (by norm_num) (by linarith), fun v hv => ?_⟩
    refine mul_left_cancel₀ (UpperHalfSpace.mk ((y - s * u.b) / D) (-s / D)
      (div_pos (by linarith) hD)).t_pos.ne' ?_
    rw [mul_value, idealValue_coe]
    have hs' : s ≠ 0 := by linarith
    have e : u.boundaryValue y = 2 * s := by linarith
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, boundaryValue, inner, normSq_apply,
      sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im,
      ofReal_re, ofReal_im] at hv hn e ⊢
    field_simp
    linear_combination v.a * s ^ 2 * hn - v.a * s * e - 2 * s * D * hv

/-- The point of the cap over a point of the plane. -/
theorem exists_idealValue_of_value_eq_zero {q : UpperHalfSpace} (hq : u.value q = 0) :
    ∃ w, ∃ k > 0, ∀ v : Wall, v.idealValue w = k * (v.value q - 2 * u.inner v) := by
  have hn := u.normal
  have hq' : u.boundaryValue q.z + u.a * q.t ^ 2 = 0 := by rw [← mul_value, hq, mul_zero]
  have e : normSq (u.b + u.a * q.z) = (1 - u.a * q.t) * (1 + u.a * q.t) := by
    simp only [boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im] at hn hq' ⊢
    linear_combination hn + u.a * hq'
  have ht := q.t_pos
  rcases lt_trichotomy (1 + u.a * q.t) 0 with hD | hD | hD
  · nlinarith [normSq_nonneg (u.b + u.a * q.z)]
  · have ha : u.a ≠ 0 := fun ha => by simp [ha] at hD
    have hz : q.z = q.t * u.b := by
      have h0 : u.b + u.a * q.z = 0 := normSq_eq_zero.1 (by rw [e, hD, mul_zero])
      have h1 : (q.t : ℂ) * u.a = -1 := by
        rw [← ofReal_mul]; exact_mod_cast (by linarith : q.t * u.a = -1)
      linear_combination (-(q.t : ℂ)) * h0 + q.z * h1
    refine ⟨∞, 1 / (2 * q.t), by positivity, fun v => ?_⟩
    have h := v.mul_value q
    rw [idealValue_infty, one_div_mul_eq_div, eq_div_iff (by positivity)]
    simp only [hz, boundaryValue, inner, normSq_apply, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im] at h hn ⊢
    refine mul_left_cancel₀ ht.ne' ?_
    linear_combination -h - v.a * q.t ^ 2 * hn - (v.d + v.a * q.t * u.d) * hD
  · set D := 1 + u.a * q.t with hDdef
    have hD0 : D ≠ 0 := hD.ne'
    refine ⟨(((q.z - q.t * u.b) / (D : ℝ) : ℂ) : OnePoint ℂ),
      q.t / D, div_pos ht hD, fun v => ?_⟩
    have h := v.mul_value q
    rw [idealValue_coe]
    simp only [boundaryValue, inner, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
      conj_im, div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im] at h hn hq' ⊢
    field_simp
    linear_combination v.a * q.t ^ 2 * hn - v.a * q.t * hq' - D * h

/-- The orthogonal projection of a point to the plane. -/
theorem exists_value_eq_zero (p : UpperHalfSpace) :
    ∃ q, u.value q = 0 ∧ ∃ k > 0,
      ∀ v : Wall, v.value q = k * (v.value p - u.inner v * u.value p) := by
  set p' := u.refl p
  set D := (coordD p + coordD p') / 2 with hD
  have hD0 : 0 < D := by
    have h1 := one_div_pos.2 p.t_pos
    have h2 := one_div_pos.2 p'.t_pos
    rw [hD, coordD, coordD]
    linarith
  set V := u.value p
  set m := √(1 + V ^ 2 / 4)
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  set W := coordW p - u.b * (V / 2 : ℝ)
  set q := UpperHalfSpace.mk (W / D) (m / D) (div_pos hm hD0)
  have hDeq : D = coordD p + u.a * (V / 2) := by
    rw [hD, coordD_refl]; ring
  have hval : ∀ v : Wall, v.value q = m⁻¹ * (v.value p - u.inner v * V) := fun v => by
    have hm2 : m ^ 2 = 1 + V ^ 2 / 4 := Real.sq_sqrt (by positivity)
    have hp := p.t_pos.ne'
    have hn := u.normal
    have hN : normSq W + m ^ 2 = (coordN p + u.d * (V / 2)) * D := by
      have hV : V = u.a * coordN p + 2 * (conj u.b * coordW p).re + u.d * coordD p := rfl
      have h1 : coordN p * coordD p - normSq (coordW p) = 1 := by
        simp only [coordN, coordD, coordW, normSq_apply, div_ofReal_re, div_ofReal_im]
        field_simp
        ring
      simp only [W, hDeq, hm2, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
        ofReal_re, ofReal_im] at hn h1 hV ⊢
      linear_combination (V / 2) ^ 2 * hn - h1 + V / 2 * hV
    have hcN : coordN q = (coordN p + u.d * (V / 2)) / m := by
      rw [show coordN q = (normSq (W / D) + (m / D) ^ 2) / (m / D) from rfl, normSq_div,
        normSq_ofReal]
      field_simp
      linear_combination 2 * hN
    have hcD : coordD q = D / m := by simp [q, coordD]
    have hcW : coordW q = W / (m : ℂ) := by
      simp only [q, coordW, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, ofReal_div]
      rw [div_div_div_cancel_right₀ (ofReal_ne_zero.2 hD0.ne')]
    simp only [value, inner, hcN, hcD, hcW, hDeq, W, sub_re, sub_im, mul_re, mul_im, conj_re,
      conj_im, div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im]
    field_simp
    ring
  refine ⟨q, ?_, m⁻¹, inv_pos.2 hm, hval⟩
  rw [hval, inner_self, one_mul, sub_self, mul_zero]

/-- The caps of two orthogonal planes meet, if one of them has a point on its positive side. -/
theorem exists_idealValue_neg_neg {u v : Wall} (h : u.inner v = 0) {o : UpperHalfSpace}
    (ho : 0 < v.value o) : (u.cap ∩ v.cap).Nonempty := by
  obtain ⟨q, hq, k, hk, hval⟩ := u.exists_value_eq_zero (v.refl o)
  obtain ⟨w, l, hl, hw⟩ := u.exists_idealValue_of_value_eq_zero hq
  have hvq : v.value q < 0 := by
    rw [hval, h, value_refl_self]
    exact mul_neg_of_pos_of_neg hk (by linarith)
  refine ⟨w, ?_, ?_⟩
  · show u.idealValue w < 0
    rw [hw, hq, inner_self]
    exact mul_neg_of_pos_of_neg hl (by norm_num)
  · show v.idealValue w < 0
    rw [hw, h]
    exact mul_neg_of_pos_of_neg hl (by linarith)

/-- A cap is not empty. -/
theorem nonempty_cap (o : UpperHalfSpace) : u.cap.Nonempty := by
  obtain ⟨q, hq, -⟩ := u.exists_value_eq_zero o
  obtain ⟨w, l, hl, hw⟩ := u.exists_idealValue_of_value_eq_zero hq
  exact ⟨w, by
    show u.idealValue w < 0
    rw [hw, hq, inner_self]
    exact mul_neg_of_pos_of_neg hl (by norm_num)⟩

/-- A cap is connected. -/
theorem isPreconnected_cap : IsPreconnected u.cap := by
  have hexp : ∀ x y : ℂ, ∀ r : ℝ, u.boundaryValue ((1 - r : ℝ) * x + r * y) =
      (1 - r) * u.boundaryValue x + r * u.boundaryValue y - r * (1 - r) * u.a * normSq (x - y) :=
    fun x y r => by
      simp only [boundaryValue, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
        conj_re, conj_im, ofReal_re, ofReal_im]
      ring
  rcases le_or_gt 0 u.a with ha | ha
  · have hcvx : Convex ℝ {z : ℂ | u.boundaryValue z < 0} := by
      intro x hx y hy s r hs hr hsr
      obtain rfl : s = 1 - r := by linarith
      simp only [mem_ofPred_eq, real_smul] at hx hy ⊢
      rw [hexp]
      have := mul_nonneg (mul_nonneg (mul_nonneg hr hs) ha) (normSq_nonneg (x - y))
      rcases hr.eq_or_lt with rfl | hr'
      · simpa using hx
      · nlinarith
    convert hcvx.isPreconnected.image _ OnePoint.continuous_coe.continuousOn using 1
    ext w
    induction w using OnePoint.rec with
    | infty => simp [cap, ha.not_gt]
    | coe z => simp [cap]
  · refine isPreconnected_of_forall ∞ fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact ⟨{∞}, singleton_subset_iff.2 hw, rfl, rfl, isPreconnected_singleton⟩
    | coe y =>
      set c : ℂ := -u.b / u.a
      have hc : 0 < u.boundaryValue c := by
        have e : u.a * u.boundaryValue c = -1 := by
          have hn := u.normal
          have ha' : u.a ≠ 0 := ha.ne
          simp only [c, boundaryValue, normSq_apply, neg_re, neg_im, mul_re, conj_re, conj_im,
            div_ofReal_re, div_ofReal_im] at hn ⊢
          field_simp
          linear_combination -hn
        nlinarith
      have hy : u.boundaryValue y < 0 := hw
      set f : ℝ → OnePoint ℂ := fun r => (((1 - r : ℝ) * c + r * y : ℂ) : OnePoint ℂ)
      set S := f '' Ici 1
      have hS : S ⊆ u.cap := by
        rintro _ ⟨r, hr : 1 ≤ r, rfl⟩
        show u.boundaryValue _ < 0
        rw [hexp]
        have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r)
          (by linarith : (0 : ℝ) ≤ r - 1)) (neg_nonneg.2 ha.le)) (normSq_nonneg (c - y))
        nlinarith
      have hcont : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
      have hlim : Tendsto f atTop (𝓝 ∞) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        have hne : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by
          rw [e] at hy
          linarith)
        refine tendsto_atTop_mono' atTop ?_
          ((tendsto_id.atTop_mul_const hne).atTop_add (tendsto_const_nhds (x := -‖c‖)))
        filter_upwards [eventually_ge_atTop 0] with r hr
        have e : ((1 - r : ℝ) * c + r * y : ℂ) = c + (r : ℂ) * (y - c) := by push_cast; ring
        have h := norm_sub_norm_le ((r : ℂ) * (y - c)) (-c)
        rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hr, sub_neg_eq_add, add_comm] at h
        rw [e]
        simpa [sub_eq_add_neg] using h
      refine ⟨insert ∞ S, insert_subset_iff.2 ⟨ha, hS⟩, mem_insert _ _,
        mem_insert_of_mem _ ⟨1, mem_Ici.2 le_rfl, by simp [f]⟩, ?_⟩
      refine IsPreconnected.subset_closure (isPreconnected_Ici.image f hcont.continuousOn)
        (subset_insert _ _) (insert_subset_iff.2 ⟨?_, subset_closure⟩)
      exact mem_closure_of_tendsto hlim
        ((eventually_ge_atTop 1).mono fun r hr => mem_image_of_mem f hr)

end Wall

end Hyperbolic
