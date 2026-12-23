/-
Caps of planes are simply connected and meet in connected sets.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Hyperbolic.Reflection.Volume
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The topology of caps

The caps of planes are the open round discs of the sphere at infinity. A disc in the plane is
convex, and the exterior of a circle is carried to a disc by the inversion in a circle about its
centre, so caps are simply connected. Two caps meet in a connected set: two discs in a convex
one; from a point of a disc outside another one can turn about the centre of the other towards
the centre of the first and reach the line of centres; two exteriors contain with each point a
ray to infinity.

## Main results

* `Hyperbolic.Wall.isSimplyConnected_cap`: caps are simply connected.
* `Hyperbolic.Wall.isPreconnected_inter_cap`: two caps meet in a connected set.
-/

open Set Filter Topology Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic

namespace Wall

variable (u v : Wall)

/-- The function of a plane on the sphere about a point. -/
theorem boundaryValue_add (c w : ℂ) :
    u.boundaryValue (c + w) =
      u.boundaryValue c + 2 * (conj (u.b + u.a * c) * w).re + u.a * normSq w := by
  simp only [boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
    ofReal_re, ofReal_im]
  ring

/-- In the plane, a cap that does not contain `∞` is convex. -/
theorem convex_setOf_boundaryValue_neg (ha : 0 ≤ u.a) :
    Convex ℝ {z : ℂ | u.boundaryValue z < 0} := by
  intro x hx y hy s r hs hr hsr
  obtain rfl : s = 1 - r := by linarith
  simp only [mem_ofPred_eq, real_smul] at hx hy ⊢
  have e : u.boundaryValue ((1 - r : ℝ) * x + r * y) =
      (1 - r) * u.boundaryValue x + r * u.boundaryValue y - r * (1 - r) * u.a * normSq (x - y) := by
    simp only [boundaryValue, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [e]
  have := mul_nonneg (mul_nonneg (mul_nonneg hr hs) ha) (normSq_nonneg (x - y))
  rcases hr.eq_or_lt with rfl | hr'
  · simpa using hx
  · nlinarith

/-- A cap that does not contain `∞` is a part of the plane. -/
theorem cap_eq_coe_image (ha : 0 ≤ u.a) :
    u.cap = ((↑) : ℂ → OnePoint ℂ) '' {z | u.boundaryValue z < 0} := by
  ext w
  induction w using OnePoint.rec with
  | infty => simp [cap, ha.not_gt]
  | coe z => simp [cap]

/-- The function of a plane with a negative leading coefficient is positive at the centre. -/
theorem boundaryValue_centre_pos (ha : u.a < 0) : 0 < u.boundaryValue (-u.b / u.a) := by
  have e : u.a * u.boundaryValue (-u.b / u.a) = -1 := by
    have hn := u.normal
    have ha' : u.a ≠ 0 := ha.ne
    simp only [boundaryValue, normSq_apply, neg_re, neg_im, mul_re, conj_re, conj_im,
      div_ofReal_re, div_ofReal_im] at hn ⊢
    field_simp
    linear_combination -hn
  nlinarith

/-- **A cap is simply connected.** -/
theorem isSimplyConnected_cap (o : UpperHalfSpace) : IsSimplyConnected u.cap := by
  have key : ∀ v : Wall, 0 ≤ v.a → IsSimplyConnected v.cap := fun v ha => by
    have hne := v.nonempty_cap o
    rw [cap_eq_coe_image v ha] at hne ⊢
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image]
    have := (v.convex_setOf_boundaryValue_neg ha).contractibleSpace hne.of_image
    exact SimplyConnectedSpace.ofContractible _
  rcases le_or_gt 0 u.a with ha | ha
  · exact key u ha
  set k := circle (-u.b / (u.a : ℂ))
  have hk : 0 ≤ (k.reflect u).a := by
    rw [(reflect_circle (v := u) (x := -u.b / (u.a : ℂ))).1]
    exact (u.boundaryValue_centre_pos ha).le
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toFun := sphereMap k.refl, invFun := sphereMap k.refl
      left_inv := k.sphereMap_refl_refl
      right_inv := k.sphereMap_refl_refl
      continuous_toFun := continuous_sphereMap _
      continuous_invFun := continuous_sphereMap _ }
  have he : e ⁻¹' u.cap = (k.reflect u).cap := ext fun w =>
    sphereMap_mem_cap_iff (u := k.reflect u) (v := u) (fun p => (value_reflect _ _ p).symm) w
  rw [← e.isSimplyConnected_preimage, he]
  exact key _ hk

/-- A disc meets the exterior of a circle in a connected set. -/
private theorem isPreconnected_inter_cap_of_nonneg_of_neg (hu : 0 ≤ u.a) (hv : v.a < 0) :
    IsPreconnected ({z : ℂ | u.boundaryValue z < 0} ∩ {z | v.boundaryValue z < 0}) := by
  set c := -v.b / (v.a : ℂ) with hc
  have hK := v.boundaryValue_centre_pos hv
  have hvβ : v.b + v.a * c = 0 := by
    rw [hc, mul_div_cancel₀ _ (ofReal_ne_zero.2 hv.ne), add_neg_cancel]
  set β := u.b + u.a * c
  obtain ⟨m, hm, hmβ⟩ : ∃ m : ℂ, normSq m = 1 ∧ β = -((‖β‖ : ℂ) * m) := by
    rcases eq_or_ne β 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨-β / ‖β‖, ?_, ?_⟩
      · rw [normSq_div, normSq_neg, normSq_ofReal, normSq_eq_norm_sq, sq,
          div_self (mul_ne_zero (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 h))]
      · rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)), neg_neg]
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  set g : ℝ → ℝ → ℂ := fun t θ => c + t * m * Complex.exp (θ * I) with hg
  have hug : ∀ t θ, u.boundaryValue (g t θ) =
      u.boundaryValue c - 2 * t * ‖β‖ * Real.cos θ + u.a * t ^ 2 := fun t θ => by
    have e1 : (conj β * (t * m * Complex.exp (θ * I))).re = -(t * ‖β‖ * Real.cos θ) := by
      rw [hmβ, map_neg, map_mul, conj_ofReal, norm_neg, norm_mul, Complex.norm_real,
        norm_norm]
      have e2 : conj m * m = 1 := by rw [mul_comm, mul_conj, hm, ofReal_one]
      have hm1 : ‖m‖ = 1 := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq,
        hm, one_pow]
      rw [hm1, mul_one, show -((‖β‖ : ℂ) * conj m) * (t * m * Complex.exp (θ * I)) =
        -((‖β‖ * t : ℝ) : ℂ) * Complex.exp (θ * I) * (conj m * m) by push_cast; ring, e2, mul_one,
        neg_mul, neg_re, re_ofReal_mul, exp_ofReal_mul_I_re]
      ring
    rw [hg, boundaryValue_add, e1, normSq_mul, normSq_mul, normSq_ofReal, hm,
      normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    ring
  have hvg : ∀ t θ, v.boundaryValue (g t θ) = v.boundaryValue c + v.a * t ^ 2 := fun t θ => by
    rw [hg, boundaryValue_add, hvβ, map_zero, zero_mul, zero_re, normSq_mul, normSq_mul,
      normSq_ofReal, hm, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    ring
  set S := {z : ℂ | u.boundaryValue z < 0} ∩ {z | v.boundaryValue z < 0}
  set T := {t : ℝ | 0 < t ∧ g t 0 ∈ S}
  have hT : IsPreconnected T := by
    refine isPreconnected_iff_ordConnected.2 ⟨fun t₁ ⟨h1, hu1, hv1⟩ t₂ ⟨_, hu2, _⟩ t ⟨ht1, ht2⟩ =>
      ⟨h1.trans_le ht1, ?_, ?_⟩⟩
    · simp only [mem_ofPred_eq, hug, Real.cos_zero] at hu1 hu2 ⊢
      rcases ht1.eq_or_lt with rfl | hlt
      · exact hu1
      · nlinarith [mul_nonneg (mul_nonneg hu (sub_nonneg.2 ht1)) (sub_nonneg.2 ht2)]
    · simp only [mem_ofPred_eq, hvg] at hv1 ⊢
      nlinarith [mul_le_mul_of_nonpos_left (pow_le_pow_left₀ h1.le ht1 2) hv.le]
  -- each point is joined to the line by an arc about the centre
  have harc : ∀ z ∈ S, ∃ C ⊆ S, IsPreconnected C ∧ z ∈ C ∧
      (C ∩ (g · 0) '' T).Nonempty := by
    rintro z ⟨hzu, hzv⟩
    set w := (z - c) / m
    set t := ‖w‖
    have hw : g t (arg w) = z := by
      rw [hg]
      simp only
      rw [mul_right_comm, norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hm0, add_sub_cancel]
    have ht : 0 < t := norm_pos_iff.2 fun h => by
      rw [div_eq_zero_iff, sub_eq_zero, or_iff_left hm0] at h
      rw [h] at hzv
      exact (show v.boundaryValue c < 0 from hzv).not_gt hK
    have hS : ∀ s ∈ Icc (0 : ℝ) 1, g t (s * arg w) ∈ S := by
      intro s hs
      refine ⟨?_, ?_⟩
      · have h1 : u.boundaryValue z < 0 := hzu
        rw [← hw, hug] at h1
        simp only [mem_ofPred_eq, hug]
        have hcos : Real.cos (arg w) ≤ Real.cos (s * arg w) := by
          rw [← Real.cos_abs, ← Real.cos_abs (s * _)]
          refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_arg_le_pi w) ?_
          rw [abs_mul, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hs.2
        nlinarith [mul_nonneg (mul_nonneg ht.le (norm_nonneg β)) (sub_nonneg.2 hcos)]
      · have h1 : v.boundaryValue z < 0 := hzv
        rw [← hw, hvg] at h1
        simpa only [mem_ofPred_eq, hvg] using h1
    refine ⟨(fun s : ℝ => g t (s * arg w)) '' Icc 0 1, image_subset_iff.2 hS,
      isPreconnected_Icc.image _ (Continuous.continuousOn (by rw [hg]; fun_prop)),
      ⟨1, right_mem_Icc.2 zero_le_one, by simpa using hw⟩,
      g t 0, ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩, t,
      ⟨ht, by simpa using hS 0 (left_mem_Icc.2 zero_le_one)⟩, rfl⟩
  rcases S.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
  · exact h ▸ isPreconnected_empty
  obtain ⟨-, -, -, -, x₀, -, hx₀⟩ := harc z₀ hz₀
  refine isPreconnected_of_forall x₀ fun z hz => ?_
  obtain ⟨C, hC, hCp, hzC, hmeet⟩ := harc z hz
  exact ⟨C ∪ (g · 0) '' T, union_subset hC (image_subset_iff.2 fun t ht => ht.2), Or.inr hx₀,
    Or.inl hzC, hCp.union' hmeet
      (hT.image _ (Continuous.continuousOn (by rw [hg]; fun_prop)))⟩

/-- **Two caps meet in a connected set.** -/
theorem isPreconnected_inter_cap : IsPreconnected (u.cap ∩ v.cap) := by
  have image_inter : ∀ u v : Wall, 0 ≤ u.a → u.cap ∩ v.cap =
      ((↑) : ℂ → OnePoint ℂ) '' ({z | u.boundaryValue z < 0} ∩ {z | v.boundaryValue z < 0}) :=
    fun u v ha => by
      rw [cap_eq_coe_image u ha]
      ext w
      induction w using OnePoint.rec with
      | infty => simp
      | coe z => simp [cap]
  rcases le_or_gt 0 u.a with ha | ha
  · rw [image_inter u v ha]
    refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    rcases le_or_gt 0 v.a with hb | hb
    · exact ((u.convex_setOf_boundaryValue_neg ha).inter
        (v.convex_setOf_boundaryValue_neg hb)).isPreconnected
    · exact isPreconnected_inter_cap_of_nonneg_of_neg u v ha hb
  rcases le_or_gt 0 v.a with hb | hb
  · rw [inter_comm, image_inter v u hb]
    exact (isPreconnected_inter_cap_of_nonneg_of_neg v u hb ha).image _
      OnePoint.continuous_coe.continuousOn
  refine isPreconnected_of_forall ∞ fun x hx => ?_
  induction x using OnePoint.rec with
  | infty => exact ⟨{∞}, singleton_subset_iff.2 hx, rfl, rfl, isPreconnected_singleton⟩
  | coe y =>
    set α := u.b + u.a * y
    set β := v.b + v.a * y
    obtain ⟨e, he, heα, heβ⟩ : ∃ e : ℂ, e ≠ 0 ∧ (conj α * e).re ≤ 0 ∧ (conj β * e).re ≤ 0 := by
      rcases eq_or_ne α 0 with h | h
      · rcases eq_or_ne β 0 with h' | h'
        · exact ⟨1, one_ne_zero, by simp [h], by simp [h']⟩
        · refine ⟨-β, neg_ne_zero.2 h', by simp [h], ?_⟩
          rw [mul_neg, neg_re, mul_comm, mul_conj, ofReal_re, neg_nonpos]
          exact normSq_nonneg β
      · have h0 : (conj α * (I * α)).re = 0 := by
          simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im]; ring
        rcases le_total (conj β * (I * α)).re 0 with h' | h'
        · exact ⟨I * α, mul_ne_zero I_ne_zero h, h0.le, h'⟩
        · refine ⟨-(I * α), neg_ne_zero.2 (mul_ne_zero I_ne_zero h), ?_, ?_⟩ <;>
            rw [mul_neg, neg_re, neg_nonpos]
          exacts [h0.ge, h']
    set f : ℝ → OnePoint ℂ := fun r => ((y + r * e : ℂ) : OnePoint ℂ)
    have hneg : ∀ (w : Wall) (r : ℝ), w.a < 0 → w.boundaryValue y < 0 → 0 ≤ r →
        (conj (w.b + w.a * y) * e).re ≤ 0 → w.boundaryValue (y + r * e) < 0 := by
      intro w r hw hy hr h
      rw [boundaryValue_add, normSq_mul, normSq_ofReal, mul_left_comm, re_ofReal_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr h,
        mul_nonpos_of_nonpos_of_nonneg hw.le (mul_nonneg (mul_self_nonneg r) (normSq_nonneg e))]
    have hS : f '' Ici 0 ⊆ u.cap ∩ v.cap := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨hneg u r ha hx.1 hr heα, hneg v r hb hx.2 hr heβ⟩
    have hlim : Tendsto f atTop (𝓝 ∞) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_id.atTop_mul_const (norm_pos_iff.2 he)).atTop_add
          (tendsto_const_nhds (x := -‖y‖)))
      filter_upwards [eventually_ge_atTop 0] with r hr
      have h := norm_sub_norm_le ((r : ℂ) * e) (-y)
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hr, sub_neg_eq_add, add_comm] at h
      simpa [sub_eq_add_neg] using h
    refine ⟨insert ∞ (f '' Ici 0), insert_subset_iff.2 ⟨⟨ha, hb⟩, hS⟩, mem_insert _ _,
      mem_insert_of_mem _ ⟨0, self_mem_Ici, by simp [f]⟩, ?_⟩
    refine IsPreconnected.subset_closure
      (isPreconnected_Ici.image f (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn)
      (subset_insert _ _) (insert_subset_iff.2 ⟨?_, subset_closure⟩)
    exact mem_closure_of_tendsto hlim
      ((eventually_ge_atTop 0).mono fun r hr => mem_image_of_mem f hr)

end Wall

end Hyperbolic
