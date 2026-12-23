/-
Planes and reflections at the sphere at infinity.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Hyperbolic.Reflection.Volume

/-!
# Planes and their reflections at infinity

The linear function of a plane extends to the sphere at infinity up to a positive factor: at
`z ∈ ℂ` it is the boundary function and at `∞` the leading coefficient. The extension of the
reflection transforms these values, up to a positive factor, by the same reflection formula as in
hyperbolic space. So the chamber lemma applies on the sphere as well.

## Main results

* `Hyperbolic.Wall.idealValue`: the value at infinity.
* `Hyperbolic.Wall.exists_idealValue_sphereMap_refl`: the reflection formula at infinity.
* `Hyperbolic.Wall.innerShadow_value_neg`: the shadow of the negative side is the open negative
  set at infinity.
* `Hyperbolic.Wall.sphereMap_refl_eq_self`: the boundary circle is fixed pointwise.
* `Hyperbolic.RightAngledWalls.isFamily_sphereMap`: the chamber lemma on the sphere.
* `Hyperbolic.RightAngledWalls.sphereMap_eq_and_mem_closure`: orbits meet the closed ideal
  chamber once.
-/

open Matrix Complex ComplexConjugate
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

namespace Wall

variable (u v : Wall)

/-- The value of the function of a plane at a point at infinity, defined up to a positive
factor. -/
def idealValue : OnePoint ℂ → ℝ := fun w => w.elim u.a u.boundaryValue

/-- The value at a point of `ℂ` is the boundary function. -/
@[simp]
theorem idealValue_coe (z : ℂ) : u.idealValue (z : OnePoint ℂ) = u.boundaryValue z := rfl

/-- The value at `∞` is the leading coefficient. -/
@[simp]
theorem idealValue_infty : u.idealValue ∞ = u.a := rfl

/-- The extension of the reflection in a plane. -/
theorem sphereMap_refl (w : OnePoint ℂ) :
    sphereMap u.refl w =
      SpecialLinearGroup.toGL u.reflMatrix • w.map (starRingEnd ℂ) := by
  rw [refl, sphereMap_mul, sphereMap_moebius,
    sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds w)]
  rfl

/-- The extension at a point of `ℂ` that is not the pole. -/
theorem sphereMap_refl_coe {z : ℂ} (h : u.a * z + u.b ≠ 0) :
    sphereMap u.refl (z : OnePoint ℂ) =
      ((-(u.b * conj z + u.d) / (u.a * conj z + conj u.b) : ℂ) : OnePoint ℂ) := by
  have h' : (u.a : ℂ) * conj z + conj u.b ≠ 0 := fun e => h (by
    have := congrArg (starRingEnd ℂ) e
    simpa using this)
  rw [sphereMap_refl, OnePoint.map_some, OnePoint.gl_smul_coe_eq_ite]
  have e10 : (SpecialLinearGroup.toGL u.reflMatrix : GL (Fin 2) ℂ) 1 0 = I * u.a := rfl
  have e11 : (SpecialLinearGroup.toGL u.reflMatrix : GL (Fin 2) ℂ) 1 1 = I * conj u.b := rfl
  have e00 : (SpecialLinearGroup.toGL u.reflMatrix : GL (Fin 2) ℂ) 0 0 = -I * u.b := rfl
  have e01 : (SpecialLinearGroup.toGL u.reflMatrix : GL (Fin 2) ℂ) 0 1 = -I * u.d := rfl
  rw [e10, e11, e00, e01, mul_assoc, ← mul_add, if_neg (mul_ne_zero I_ne_zero h'),
    show -I * u.b * conj z + -I * u.d = I * -(u.b * conj z + u.d) by ring,
    mul_div_mul_left _ _ I_ne_zero]

/-- The extension at the pole. -/
theorem sphereMap_refl_pole {z : ℂ} (h : u.a * z + u.b = 0) :
    sphereMap u.refl (z : OnePoint ℂ) = ∞ := by
  have h' : (u.a : ℂ) * conj z + conj u.b = 0 := by simpa using congrArg (starRingEnd ℂ) h
  rw [sphereMap_refl, OnePoint.map_some, OnePoint.gl_smul_coe_eq_ite, if_pos]
  show I * u.a * conj z + I * conj u.b = 0
  rw [mul_assoc, ← mul_add, h', mul_zero]

/-- The extension at `∞`. -/
theorem sphereMap_refl_infty :
    sphereMap u.refl ∞ = if u.a = 0 then ∞ else ((-u.b / u.a : ℂ) : OnePoint ℂ) := by
  rw [sphereMap_refl, OnePoint.map_infty, OnePoint.smul_infty_eq_ite]
  have e10 : (SpecialLinearGroup.toGL u.reflMatrix : GL (Fin 2) ℂ) 1 0 = I * u.a := rfl
  have e00 : (SpecialLinearGroup.toGL u.reflMatrix : GL (Fin 2) ℂ) 0 0 = -I * u.b := rfl
  rw [e10, e00]
  rcases eq_or_ne u.a 0 with ha | ha
  · rw [if_pos (by simp [ha]), if_pos ha]
  · rw [if_neg (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 ha)), if_neg ha,
      show -I * u.b = I * -u.b by ring, mul_div_mul_left _ _ I_ne_zero]

/-- **The reflection formula at infinity.** -/
theorem exists_idealValue_sphereMap_refl (w : OnePoint ℂ) :
    ∃ k > 0, ∀ v : Wall, v.idealValue (sphereMap u.refl w) =
      k * (v.idealValue w - 2 * u.inner v * u.idealValue w) := by
  have hn := u.normal
  induction w using OnePoint.rec with
  | infty =>
    rcases eq_or_ne u.a 0 with ha | ha
    · exact ⟨1, one_pos, fun v => by simp [sphereMap_refl_infty, ha]⟩
    refine ⟨(u.a ^ 2)⁻¹, by positivity, fun v => ?_⟩
    rw [sphereMap_refl_infty, if_neg ha, idealValue_coe, idealValue_infty, idealValue_infty]
    simp only [boundaryValue, inner, normSq_apply, mul_re, neg_re, neg_im, conj_re, conj_im,
      div_ofReal_re, div_ofReal_im] at hn ⊢
    field_simp
    linear_combination v.a * hn
  | coe z =>
    by_cases h : u.a * z + u.b = 0
    · have ha : u.a ≠ 0 := fun ha => by
        rw [ha, ofReal_zero, zero_mul, zero_add] at h
        simp [ha, h] at hn
      refine ⟨u.a ^ 2, by positivity, fun v => ?_⟩
      have hz : z = -u.b / u.a :=
        eq_div_of_mul_eq (ofReal_ne_zero.2 ha) (by linear_combination h)
      rw [sphereMap_refl_pole u h, idealValue_infty, idealValue_coe, idealValue_coe, hz]
      simp only [boundaryValue, inner, normSq_apply, mul_re, neg_re, neg_im, conj_re, conj_im,
        div_ofReal_re, div_ofReal_im] at hn ⊢
      field_simp
      linear_combination (-v.a + v.a * u.a * u.d -
        2 * u.a * (u.b.re * v.b.re + u.b.im * v.b.im) + u.a ^ 2 * v.d) * hn
    · have hD : 0 < normSq ((u.a : ℂ) * conj z + conj u.b) := normSq_pos.2 fun e => h (by
        simpa using congrArg (starRingEnd ℂ) e)
      refine ⟨(normSq ((u.a : ℂ) * conj z + conj u.b))⁻¹, inv_pos.2 hD, fun v => ?_⟩
      rw [sphereMap_refl_coe u h, idealValue_coe, idealValue_coe, idealValue_coe]
      set N := -(u.b * conj z + u.d)
      set D := (u.a : ℂ) * conj z + conj u.b
      have e1 : (conj v.b * (N / D)).re = (conj v.b * N * conj D).re / normSq D := by
        rw [div_eq_mul_inv, inv_def, ← mul_assoc, ← mul_assoc, mul_comm, re_ofReal_mul,
          div_eq_inv_mul]
      simp only [boundaryValue, normSq_div, e1]
      rw [eq_inv_mul_iff_mul_eq₀ hD.ne', mul_add, mul_add, ← mul_assoc (normSq D) v.a,
        mul_comm (normSq D) v.a, mul_assoc v.a, mul_div_cancel₀ _ hD.ne', mul_left_comm,
        mul_div_cancel₀ _ hD.ne']
      simp only [N, D, inner, normSq_apply, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
        conj_re, conj_im, ofReal_re, ofReal_im] at hn ⊢
      linear_combination (v.a * (z.re * z.re + z.im * z.im) +
        2 * (v.b.re * z.re + v.b.im * z.im) + v.d) * hn

/-- A point of the boundary circle is fixed by the reflection. -/
theorem sphereMap_refl_eq_self {u : Wall} {w : OnePoint ℂ} (h : u.idealValue w = 0) :
    sphereMap u.refl w = w := by
  induction w using OnePoint.rec with
  | infty => rw [sphereMap_refl_infty, if_pos (by simpa using h)]
  | coe z =>
    rw [idealValue_coe] at h
    have hn := u.normal
    have hD : u.a * z + u.b ≠ 0 := fun e => by
      have ha : u.a ≠ 0 := fun ha => by
        rw [ha, ofReal_zero, zero_mul, zero_add] at e
        simp [ha, e] at hn
      have hz : z = -u.b / u.a :=
        eq_div_of_mul_eq (ofReal_ne_zero.2 ha) (by linear_combination e)
      subst hz
      simp only [boundaryValue, normSq_apply, mul_re, neg_re, neg_im, conj_re, conj_im,
        div_ofReal_re, div_ofReal_im] at h hn
      field_simp at h
      nlinarith
    have hD' : (u.a : ℂ) * conj z + conj u.b ≠ 0 := fun e => hD (by
      simpa using congrArg (starRingEnd ℂ) e)
    rw [sphereMap_refl_coe u hD]
    congr 1
    rw [div_eq_iff hD']
    simp only [boundaryValue, normSq_apply, mul_re, conj_re, conj_im] at h
    apply Complex.ext <;>
      simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, conj_re, conj_im, ofReal_re,
        ofReal_im]
    · linear_combination -h
    · ring

/-- Reflecting twice does nothing at infinity. -/
theorem sphereMap_refl_refl (w : OnePoint ℂ) : sphereMap u.refl (sphereMap u.refl w) = w := by
  rw [← sphereMap_mul, refl_mul_refl, sphereMap_one]

/-- For planes of product at most `-1`, positively placed, the sum of the ideal values is
nonnegative. -/
theorem idealValue_add_nonneg {u v : Wall} (h : u.inner v ≤ -1) {o : UpperHalfSpace}
    (ho : 0 < u.value o + v.value o) (w : OnePoint ℂ) : 0 ≤ u.idealValue w + v.idealValue w := by
  induction w using OnePoint.rec with
  | infty =>
    rw [idealValue_infty, idealValue_infty]
    refine not_lt.1 fun hneg => ?_
    have hN : normSq (u.b + v.b) ≤ (u.a + v.a) * (u.d + v.d) := by
      have hu := u.normal
      have hv := v.normal
      simp only [inner, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im] at h hu hv ⊢
      nlinarith
    have hpos := mul_pos o.t_pos ho
    rw [mul_add, mul_value, mul_value] at hpos
    simp only [boundaryValue, normSq_apply, mul_re, add_re, add_im, conj_re, conj_im] at hN hpos
    nlinarith [sq_nonneg ((u.a + v.a) * o.z.re + (u.b.re + v.b.re)),
      sq_nonneg ((u.a + v.a) * o.z.im + (u.b.im + v.b.im)), mul_pos_of_neg_of_neg hneg hneg,
      mul_pos o.t_pos o.t_pos]
  | coe z =>
    rw [idealValue_coe, idealValue_coe]
    refine le_of_tendsto_of_tendsto' (b := Filter.atTop) (f := fun _ : ℕ => (0 : ℝ))
      (g := fun n : ℕ => u.boundaryValue z + v.boundaryValue z +
        (u.a + v.a) * (1 / (n + 1 : ℝ)) ^ 2) tendsto_const_nhds ?_ fun n => ?_
    · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul
        (u.a + v.a)).const_add (u.boundaryValue z + v.boundaryValue z)
    · set p := UpperHalfSpace.mk z (1 / (n + 1 : ℝ)) (by positivity)
      have h1 := mul_pos p.t_pos (value_add_pos p h ho)
      rw [mul_add, mul_value, mul_value] at h1
      have e : u.boundaryValue z + v.boundaryValue z + (u.a + v.a) * (1 / (n + 1 : ℝ)) ^ 2 =
          (u.boundaryValue p.z + u.a * p.t ^ 2) + (v.boundaryValue p.z + v.a * p.t ^ 2) := by
        show _ = (u.boundaryValue z + u.a * (1 / (n + 1 : ℝ)) ^ 2) + _
        change _ = _ + (v.boundaryValue z + v.a * (1 / (n + 1 : ℝ)) ^ 2)
        ring
      rw [e]
      exact h1.le

/-- **The shadow of the negative side.** Near a point at infinity all points are on the negative
side exactly when the ideal value there is negative. -/
theorem innerShadow_value_neg :
    innerShadow {p | u.value p < 0} = {w | u.idealValue w < 0} := by
  have hn := u.normal
  ext w
  induction w using OnePoint.rec with
  | coe z =>
    have hid := tendsto_idealNhds_coe_iff.1
      (Filter.tendsto_id (x := idealNhds (z : OnePoint ℂ)))
    have hF : Continuous fun q : ℂ × ℝ => u.boundaryValue q.1 + u.a * q.2 ^ 2 := by
      unfold boundaryValue
      fun_prop
    have hlim : Filter.Tendsto (fun p => p.t * u.value p) (idealNhds (z : OnePoint ℂ))
        (nhds (u.boundaryValue z)) := by
      have h := (hF.tendsto (z, 0)).comp hid
      simpa [Function.comp_def, mul_value] using h
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show u.boundaryValue z < 0
      replace h : ∀ᶠ p in idealNhds (z : OnePoint ℂ), u.value p < 0 := h
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hpos | hzero
      · obtain ⟨p, h1, h2⟩ := (Filter.Eventually.and h
          (hlim.eventually_const_lt hpos)).exists
        exact absurd (mul_neg_of_pos_of_neg p.t_pos h1) (not_lt.2 h2.le)
      · set g := (u.a : ℂ) * z + u.b with hg
        set f : ℕ → UpperHalfSpace := fun n => UpperHalfSpace.mk (z + ((1 / (n + 1) : ℝ) : ℂ) * g)
          (1 / (n + 1)) Nat.one_div_pos_of_nat
        have hf : Filter.Tendsto f Filter.atTop (idealNhds (z : OnePoint ℂ)) := by
          refine tendsto_idealNhds_coe_iff.2 (Filter.Tendsto.prodMk_nhds ?_
            tendsto_one_div_add_atTop_nhds_zero_nat)
          change Filter.Tendsto (fun n : ℕ => z + ((1 / (n + 1) : ℝ) : ℂ) * g) Filter.atTop (nhds z)
          simpa [Function.comp_def] using ((continuous_ofReal.tendsto 0).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const g |>.const_add z
        have hsmall : ∀ᶠ n : ℕ in Filter.atTop, 0 < 1 + u.a * (1 / (n + 1 : ℝ)) := by
          refine Filter.Tendsto.eventually_const_lt zero_lt_one ?_
          simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u.a).const_add 1
        obtain ⟨n, h1, h2⟩ := (Filter.Eventually.and (hf.eventually h) hsmall).exists
        have hneg := mul_neg_of_pos_of_neg (f n).t_pos h1
        rw [mul_value] at hneg
        set ε := 1 / ((n : ℝ) + 1) with hε
        have hε0 : 0 < ε := Nat.one_div_pos_of_nat
        have e : u.boundaryValue (f n).z + u.a * (f n).t ^ 2 = 2 * ε * (1 + u.a * ε) := by
          change u.boundaryValue (z + (ε : ℂ) * g) + u.a * ε ^ 2 = _
          simp only [boundaryValue, hg, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re,
            conj_im, ofReal_re, ofReal_im] at hn hzero ⊢
          linear_combination (2 * ε + u.a * ε ^ 2) * hn -
            (1 + u.a * (2 * ε + u.a * ε ^ 2)) * hzero
        rw [e] at hneg
        exact absurd hneg (not_lt.2 (mul_nonneg (mul_nonneg zero_le_two hε0.le) h2.le))
    · filter_upwards [hlim.eventually_lt_const h] with p hp
      exact neg_of_mul_neg_right hp p.t_pos.le
  | infty =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show u.a < 0
      replace h : ∀ᶠ p in idealNhds ∞, u.value p < 0 := h
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hpos | hzero
      · set f : ℕ → UpperHalfSpace := fun n => UpperHalfSpace.mk 0 (n + 1) n.cast_add_one_pos
        have hf : Filter.Tendsto f Filter.atTop (idealNhds ∞) :=
          tendsto_idealNhds_infty_of_t (Filter.tendsto_atTop_add_const_right _ 1
            tendsto_natCast_atTop_atTop)
        obtain ⟨n, h1, h2⟩ := (Filter.Eventually.and (hf.eventually h)
          ((Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
            tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 + |u.d| / u.a))).exists
        have hneg := mul_neg_of_pos_of_neg (f n).t_pos h1
        rw [mul_value] at hneg
        change u.boundaryValue 0 + u.a * ((n : ℝ) + 1) ^ 2 < 0 at hneg
        simp only [boundaryValue, map_zero, mul_zero, zero_re, zero_add] at hneg
        have h3 : u.a + |u.d| ≤ u.a * ((n : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left h2 hpos.le
          rwa [mul_add, mul_one, mul_div_cancel₀ _ hpos.ne'] at this
        nlinarith [neg_abs_le u.d, abs_nonneg u.d]
      · rw [← hzero, zero_mul, sub_zero] at hn
        set f : ℕ → UpperHalfSpace := fun n => UpperHalfSpace.mk ((n : ℂ) * u.b) 1 one_pos
        have hf : Filter.Tendsto f Filter.atTop (idealNhds ∞) := by
          rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
            ← tendsto_norm_atTop_iff_cobounded]
          refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
          refine le_trans ?_ (norm_fst_le ((f n).z, (f n).t))
          show (n : ℝ) ≤ ‖(n : ℂ) * u.b‖
          rw [norm_mul, Complex.norm_natCast, Complex.norm_def, hn, Real.sqrt_one, mul_one]
        obtain ⟨n, h1, h2⟩ := (Filter.Eventually.and (hf.eventually h)
          (tendsto_natCast_atTop_atTop.eventually_ge_atTop |u.d|)).exists
        have hneg := mul_neg_of_pos_of_neg (f n).t_pos h1
        rw [mul_value, ← hzero, zero_mul, add_zero] at hneg
        simp only [boundaryValue, ← hzero, zero_mul, zero_add] at hneg
        have e : (conj u.b * (f n).z).re = n * normSq u.b := by
          change (conj u.b * ((n : ℂ) * u.b)).re = _
          simp only [normSq_apply, mul_re, mul_im, conj_re, conj_im, natCast_re, natCast_im]
          ring
        rw [e, hn] at hneg
        nlinarith [neg_abs_le u.d]
    · have h' : u.a < 0 := h
      have hid := tendsto_idealNhds_infty_iff.1 (Filter.tendsto_id (x := idealNhds ∞))
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at hid
      filter_upwards [hid.eventually_gt_atTop
        (max 1 ((2 * ‖u.b‖ + |u.d|) / -u.a))] with p hp
      refine neg_of_mul_neg_right ?_ p.t_pos.le
      rw [mul_value]
      set s := √(normSq p.z + p.t ^ 2)
      have hs : s ^ 2 = normSq p.z + p.t ^ 2 :=
        Real.sq_sqrt (add_nonneg (normSq_nonneg _) (sq_nonneg _))
      have hz : ‖p.z‖ ≤ s := by
        rw [Complex.norm_def]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have ht : ‖p.t‖ ≤ s := by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (normSq_nonneg _))
      have hm : max 1 ((2 * ‖u.b‖ + |u.d|) / -u.a) < s :=
        hp.trans_le (by simpa [Prod.norm_def] using And.intro hz ht)
      obtain ⟨hs1, hs2⟩ := max_lt_iff.1 hm
      rw [div_lt_iff₀ (neg_pos.2 h')] at hs2
      have hre : (conj u.b * p.z).re ≤ ‖u.b‖ * s := by
        refine (re_le_norm _).trans ?_
        rw [norm_mul, norm_conj]
        exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      have h2 : |u.d| ≤ |u.d| * s := le_mul_of_one_le_right (abs_nonneg _) hs1.le
      have h3 := mul_lt_mul_of_pos_right hs2 (lt_trans one_pos hs1)
      simp only [boundaryValue]
      nlinarith [le_abs_self u.d]

end Wall

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

attribute [local instance] sphereAction

/-- The reflections form a family in the sense of the chamber lemma also on the sphere at
infinity, with open or with closed positive sides. -/
theorem isFamily_sphereMap {R : ℝ → Prop} (hR : ∀ x, R x → 0 ≤ x)
    (hsum : ∀ x y, 0 ≤ x → R y → R (x + y)) (hmul : ∀ k x, 0 < k → R x → R (k * x)) :
    RightAngledChamber.IsFamily (G := UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (fun i => (P.wall i).refl) (fun i => {w : OnePoint ℂ | R ((P.wall i).idealValue w)}) where
  mul_self i := (P.wall i).refl_mul_refl
  pair i j hij := by
    have hmove : ∀ a b : ι, ∀ w, ∃ k > 0,
        (P.wall a).idealValue (sphereMap (P.wall b).refl w) = k * ((P.wall a).idealValue w -
          2 * (P.wall b).inner (P.wall a) * (P.wall b).idealValue w) := fun a b w => by
      obtain ⟨k, hk, h⟩ := (P.wall b).exists_idealValue_sphereMap_refl w
      exact ⟨k, hk, h _⟩
    have push : ∀ a b : ι, (P.wall a).inner (P.wall b) ≤ -1 → ∀ w,
        R ((P.wall b).idealValue w) → R ((P.wall a).idealValue (sphereMap (P.wall b).refl w)) := by
      intro a b h w hw
      obtain ⟨k, hk, e⟩ := hmove a b w
      rw [e, Wall.inner_comm]
      refine hmul _ _ hk ?_
      have h1 := Wall.idealValue_add_nonneg h
        (add_pos (P.value_base_pos a) (P.value_base_pos b)) w
      have h2 := hR _ hw
      set c := (P.wall a).inner (P.wall b)
      have h3 : (P.wall a).idealValue w - 2 * c * (P.wall b).idealValue w =
          ((P.wall a).idealValue w + (P.wall b).idealValue w +
            (-2 * c - 2) * (P.wall b).idealValue w) + (P.wall b).idealValue w := by ring
      rw [h3]
      exact hsum _ _ (add_nonneg h1 (mul_nonneg (by linarith) h2)) hw
    rcases P.inner_eq_zero_or_le i j hij with h | h
    · refine Or.inl ⟨Wall.refl_comm h, fun w (hw : R _) => ?_⟩
      obtain ⟨k, hk, e⟩ := hmove i j w
      show R ((P.wall i).idealValue (sphereMap (P.wall j).refl w))
      rw [e, Wall.inner_comm, h, mul_zero, zero_mul, sub_zero]
      exact hmul _ _ hk hw
    · exact Or.inr ⟨fun w hw => push i j h w hw,
        fun w hw => push j i (by rwa [Wall.inner_comm]) w hw⟩

/-- Two points of the closed ideal chamber in one orbit are equal, and the element between them
is a product of reflections in planes through the point. -/
theorem sphereMap_eq_and_mem_closure {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ P.group)
    {w : OnePoint ℂ} (hw : ∀ i, 0 ≤ (P.wall i).idealValue w)
    (hgw : ∀ i, 0 ≤ (P.wall i).idealValue (sphereMap g w)) :
    sphereMap g w = w ∧ g ∈ Subgroup.closure
      ((fun i => (P.wall i).refl) '' {i | (P.wall i).idealValue w = 0}) := by
  have hF := P.isFamily_sphereMap (R := fun x => 0 ≤ x) (fun _ => id) (fun _ _ => add_nonneg)
    fun k x hk hx => mul_nonneg hk.le hx
  have hzero : ∀ i y, 0 ≤ (P.wall i).idealValue y →
      0 ≤ (P.wall i).idealValue (sphereMap (P.wall i).refl y) →
      (P.wall i).idealValue y = 0 := fun i y hy hsy => by
    obtain ⟨k, hk, e⟩ := (P.wall i).exists_idealValue_sphereMap_refl y
    rw [e, Wall.inner_self] at hsy
    have := (mul_nonneg_iff_of_pos_left hk).1 hsy
    linarith
  obtain ⟨h1, h2⟩ := hF.mem_closure_of_smul_mem hg hgw
    (fun i y hy hsy => Wall.sphereMap_refl_eq_self (hzero i y hy hsy)) hw
  refine ⟨h1, Subgroup.closure_mono ?_ h2⟩
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, hzero i w (hw i) ?_, rfl⟩
  have e : sphereMap (P.wall i).refl w = w := hi
  rw [e]
  exact hw i

end RightAngledWalls

end Hyperbolic
