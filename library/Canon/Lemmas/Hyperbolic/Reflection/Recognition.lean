/-
Reflections recognised by their behaviour at infinity.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite

/-!
# Recognising reflections

An orientation-reversing involution of hyperbolic 3-space with a fixed point at infinity is the
reflection in a plane, and the plane can be oriented so that a given side of its fixed points is
its cap. Reflections in different planes commute only when the planes are orthogonal, and planes
with disjoint caps have product at most `-1`.

## Main results

* `Hyperbolic.Wall.exists_refl_eq`, `Hyperbolic.Wall.exists_refl_eq_of_cap`: recognition.
* `Hyperbolic.Wall.inner_eq_zero_of_commute`: commuting reflections.
* `Hyperbolic.Wall.inner_le_of_disjoint_cap`: disjoint caps.
-/

open Filter Topology Set Matrix Complex ComplexConjugate
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable (u v : Wall)

/-- The plane with the opposite orientation. -/
def neg : Wall where
  a := -u.a
  b := -u.b
  d := -u.d
  normal := by rw [normSq_neg, neg_mul_neg]; exact u.normal

/-- The function of the opposite plane. -/
theorem value_neg (p : UpperHalfSpace) : u.neg.value p = -u.value p := by
  simp only [value, neg, map_neg, neg_mul, neg_re]
  ring

/-- The ideal value of the opposite plane. -/
theorem idealValue_neg (w : OnePoint ℂ) : u.neg.idealValue w = -u.idealValue w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [idealValue_coe, boundaryValue, neg, map_neg, neg_mul, neg_re]
    ring

/-- The opposite plane has the same reflection. -/
theorem refl_neg : u.neg.refl = u.refl :=
  IsometryEquiv.ext fun p => ext_coord
    (by rw [coordW_refl, coordW_refl, value_neg]; simp [neg])
    (by rw [coordD_refl, coordD_refl, value_neg]; simp [neg])

/-- **Recognition.** An orientation-reversing involution with a fixed point at infinity is a
reflection. -/
theorem exists_refl_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h2 : g * g = 1)
    (hg : g ∉ orientationPreserving) {w : OnePoint ℂ} (hw : sphereMap g w = w) :
    ∃ u : Wall, u.refl = g := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
  · exact absurd ⟨A, rfl⟩ hg
  set B := SpecialLinearGroup.map (starRingEnd ℂ) A with hB
  have hAB : moebius (A * B) = 1 := by
    rw [map_mul, hB, ← reflection_mul_moebius_mul_reflection, ← h2]
    simp only [mul_assoc]
  have hBe : ∀ i j, B i j = conj (A i j) := fun _ _ => rfl
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  rcases (moebius_eq_one_iff _).1 hAB with h | h
  · have hBi : B = A⁻¹ := eq_inv_of_mul_eq_one_right h
    have e : ∀ i j, conj (A i j) = A.1.adjugate i j := fun i j => by
      rw [← hBe, hBi]
      exact congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv A) i) j
    have e00 : conj (A 0 0) = A 1 1 := by simpa [adjugate_fin_two] using e 0 0
    have e01 : conj (A 0 1) = -A 0 1 := by simpa [adjugate_fin_two] using e 0 1
    have e10 : conj (A 1 0) = -A 1 0 := by simpa [adjugate_fin_two] using e 1 0
    have r01 : (A 0 1).re = 0 := by
      have := congrArg Complex.re e01
      rw [conj_re, neg_re] at this
      linarith
    have r10 : (A 1 0).re = 0 := by
      have := congrArg Complex.re e10
      rw [conj_re, neg_re] at this
      linarith
    have hn : normSq (I * A 0 0) - (A 1 0).im * -(A 0 1).im = 1 := by
      rw [← e00] at hdet
      have := congrArg Complex.re hdet
      simp only [sub_re, mul_re, conj_re, conj_im, one_re, r01, r10] at this
      simp only [normSq_apply, mul_re, mul_im, I_re, I_im]
      linear_combination this
    refine ⟨⟨(A 1 0).im, I * A 0 0, -(A 0 1).im, hn⟩, ?_⟩
    rw [refl]
    congr 2
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j
    · show -I * (I * A 0 0) = A 0 0
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    · show -I * ((-(A 0 1).im : ℝ) : ℂ) = A 0 1
      apply Complex.ext <;> simp [r01]
    · show I * ((A 1 0).im : ℂ) = A 1 0
      apply Complex.ext <;> simp [r10]
    · show I * conj (I * A 0 0) = A 1 1
      rw [map_mul, conj_I, e00, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  · exfalso
    have hBi : B = -A⁻¹ := by
      rw [← inv_mul_cancel_left A B, h, mul_neg, mul_one]
    have e : ∀ i j, conj (A i j) = -A.1.adjugate i j := fun i j => by
      rw [← hBe, hBi]
      exact congrArg Neg.neg (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_inv A) i) j)
    have e00 : conj (A 0 0) = -A 1 1 := by simpa [adjugate_fin_two] using e 0 0
    have e01 : conj (A 0 1) = A 0 1 := by simpa [adjugate_fin_two] using e 0 1
    have e10 : conj (A 1 0) = A 1 0 := by simpa [adjugate_fin_two] using e 1 0
    rw [show A 1 1 = -conj (A 0 0) by rw [e00, neg_neg]] at hdet
    have i01 : (A 0 1).im = 0 := Complex.conj_eq_iff_im.1 e01
    have i10 : (A 1 0).im = 0 := Complex.conj_eq_iff_im.1 e10
    have hd := congrArg Complex.re hdet
    simp only [sub_re, mul_re, neg_re, neg_im, conj_re, conj_im, one_re, i01, i10] at hd
    have hA10 : A 1 0 ≠ 0 := fun h0 => by
      rw [h0, zero_re] at hd
      nlinarith [sq_nonneg (A 0 0).re, sq_nonneg (A 0 0).im]
    rw [sphereMap_mul, sphereMap_moebius,
      sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds w)] at hw
    induction w using OnePoint.rec with
    | infty =>
      rw [moebiusAtInfinity, OnePoint.map_infty, OnePoint.smul_infty_eq_ite,
        if_neg (show (SpecialLinearGroup.toGL A : GL (Fin 2) ℂ) 1 0 ≠ 0 from hA10)] at hw
      exact OnePoint.coe_ne_infty _ hw
    | coe z =>
      rw [moebiusAtInfinity, OnePoint.map_some, OnePoint.gl_smul_coe_eq_ite] at hw
      by_cases hden : (SpecialLinearGroup.toGL A : GL (Fin 2) ℂ) 1 0 * conj z +
          (SpecialLinearGroup.toGL A : GL (Fin 2) ℂ) 1 1 = 0
      · rw [if_pos hden] at hw
        exact OnePoint.infty_ne_coe _ hw
      · rw [if_neg hden, OnePoint.coe_eq_coe] at hw
        change (A 0 0 * conj z + A 0 1) / (A 1 0 * conj z + A 1 1) = z at hw
        change ¬(A 1 0 * conj z + A 1 1 = 0) at hden
        rw [div_eq_iff hden, show A 1 1 = -conj (A 0 0) by rw [e00, neg_neg]] at hw
        have h' := congrArg Complex.re hw
        simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, conj_re, conj_im,
          i10] at h'
        nlinarith [sq_nonneg ((A 1 0).re * z.re - (A 0 0).re),
          sq_nonneg ((A 1 0).re * z.im - (A 0 0).im), congrArg (fun x => (A 1 0).re * x) h']

/-- The fixed points of a reflection at infinity are the zeros of the ideal value. -/
theorem sphereMap_refl_eq_self_iff {w : OnePoint ℂ} :
    sphereMap u.refl w = w ↔ u.idealValue w = 0 := by
  refine ⟨fun h => ?_, sphereMap_refl_eq_self⟩
  obtain ⟨k, hk, e⟩ := u.exists_idealValue_sphereMap_refl w
  have := e u
  rw [h, inner_self] at this
  nlinarith

/-- The boundary circle lies in the closure of the cap. -/
theorem mem_closure_cap {w : OnePoint ℂ} (h : u.idealValue w = 0) : w ∈ closure u.cap := by
  have hn := u.normal
  induction w using OnePoint.rec with
  | infty =>
    have ha : u.a = 0 := h
    rw [ha, zero_mul, sub_zero] at hn
    refine mem_closure_of_tendsto (b := atTop)
      (f := fun r : ℝ => ((-(r : ℂ) * u.b : ℂ) : OnePoint ℂ)) ?_ ?_
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards with r
      rw [norm_mul, norm_neg, norm_real, Complex.norm_def u.b, hn, Real.sqrt_one, mul_one]
      exact le_abs_self r
    · filter_upwards [eventually_gt_atTop u.d, eventually_gt_atTop 0] with r hr h0
      show u.boundaryValue _ < 0
      have e : u.boundaryValue (-(r : ℂ) * u.b) = -2 * r + u.d := by
        simp only [boundaryValue, ha, normSq_apply, neg_re, neg_im, mul_re, mul_im, conj_re,
          conj_im, ofReal_re, ofReal_im] at hn ⊢
        linear_combination (-2 * r) * hn
      linarith
  | coe z =>
    have hz : u.boundaryValue z = 0 := h
    set g := u.b + u.a * z
    refine mem_closure_of_tendsto (b := atTop)
      (f := fun r : ℝ => ((z - (r⁻¹ : ℝ) * g : ℂ) : OnePoint ℂ)) ?_ ?_
    · refine (OnePoint.continuous_coe.tendsto z).comp ?_
      have hlim := ((continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul_const g
      simpa using hlim.const_sub z
    · filter_upwards [eventually_gt_atTop |u.a|, eventually_gt_atTop 0] with r hr hr0
      show u.boundaryValue _ < 0
      have e : u.boundaryValue (z - (r⁻¹ : ℝ) * g) = r⁻¹ * (u.a * r⁻¹ - 2) := by
        simp only [boundaryValue, g, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
          conj_re, conj_im, ofReal_re, ofReal_im] at hn hz ⊢
        linear_combination (u.a * r⁻¹ ^ 2 - 2 * r⁻¹) * hn +
          (1 + u.a * (u.a * r⁻¹ ^ 2 - 2 * r⁻¹)) * hz
      rw [e]
      refine mul_neg_of_pos_of_neg (inv_pos.2 hr0) ?_
      have : u.a * r⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hr0, one_mul]
        exact ((le_abs_self _).trans hr.le)
      linarith

/-- **Recognition of a cap.** An orientation-reversing involution that moves an open connected
set off itself and fixes all points outside the set and its image is the reflection in a plane
whose cap is the set. -/
theorem exists_refl_eq_of_cap {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h2 : g * g = 1)
    (hg : g ∉ orientationPreserving) {U : Set (OnePoint ℂ)} (hU : IsPreconnected U)
    (hdisj : ∀ x ∈ U, sphereMap g x ∉ U)
    (hfix : ∀ x, x ∉ U → sphereMap g x ∉ U → sphereMap g x = x)
    {w : OnePoint ℂ} (hw : sphereMap g w = w) :
    ∃ u : Wall, u.refl = g ∧ u.cap = U := by
  obtain ⟨u₀, hu₀⟩ := exists_refl_eq h2 hg hw
  have hnz : U ⊆ u₀.cap ∪ u₀.neg.cap := fun x hx => by
    rcases lt_trichotomy (u₀.idealValue x) 0 with h | h | h
    · exact Or.inl h
    · refine absurd ?_ (hdisj x hx)
      rw [← hu₀, sphereMap_refl_eq_self h]
      exact hx
    · exact Or.inr (by simp [cap, idealValue_neg, h])
  have hcapdisj : Disjoint u₀.cap u₀.neg.cap := Set.disjoint_left.2 fun x h1 h2 => by
    simp only [cap, mem_ofPred_eq, idealValue_neg] at h1 h2
    linarith
  obtain ⟨u, hu, hsub⟩ : ∃ u : Wall, u.refl = g ∧ U ⊆ u.cap := by
    rcases hU.subset_or_subset u₀.isOpen_cap u₀.neg.isOpen_cap hcapdisj hnz with h | h
    · exact ⟨u₀, hu₀, h⟩
    · exact ⟨u₀.neg, by rw [refl_neg, hu₀], h⟩
  refine ⟨u, hu, (Subset.antisymm hsub fun x hx => ?_).symm⟩
  have hx' : u.idealValue x < 0 := hx
  by_contra hxU
  by_cases hgx : sphereMap g x ∈ U
  · have h : u.idealValue (sphereMap u.refl x) < 0 := hu ▸ hsub hgx
    obtain ⟨k, hk, e⟩ := u.exists_idealValue_sphereMap_refl x
    rw [e, inner_self] at h
    nlinarith
  · have := hfix x hxU hgx
    rw [← hu, sphereMap_refl_eq_self_iff] at this
    linarith

/-- Planes with the same products of values have the same reflection. -/
theorem refl_eq_of_value_mul {u v : Wall}
    (h : ∀ p q, u.value p * u.value q = v.value p * v.value q) : u.refl = v.refl :=
  IsometryEquiv.ext fun p => by_contra fun hne => by
    have e := cosh_dist_refl u p (v.refl p)
    rw [h, ← cosh_dist_refl v, dist_self, Real.cosh_zero] at e
    exact (Real.one_lt_cosh.2 (dist_ne_zero.2 hne)).ne' e

/-- **Commuting reflections** in different planes are reflections in orthogonal planes. -/
theorem inner_eq_zero_of_commute {u v : Wall} (h : Commute u.refl v.refl)
    (hne : u.refl ≠ v.refl) : u.inner v = 0 := by
  by_contra hc
  set c := u.inner v with hc'
  have e : (v.reflect u).refl = u.refl := by
    rw [← conj_refl (g := v.refl) (u := u) (v := v.reflect u)
      fun p => by rw [value_reflect, refl_refl], ← h.eq, mul_inv_cancel_right]
  have hprod : u.inner (v.reflect u) = 1 - 2 * c ^ 2 := by
    rw [inner_reflect, inner_self, inner_comm v u, ← hc']
    ring
  have hv : ∀ p, v.value p = c * u.value p := fun p => by
    have h1 := value_refl u (v.reflect u) p
    have h3 := value_refl_self (v.reflect u) p
    rw [e, h1, hprod, value_reflect, value_refl, inner_comm v u, ← hc'] at h3
    exact mul_left_cancel₀ hc (by linarith)
  refine hne (refl_eq_of_value_mul fun p q => ?_)
  rw [hv, hv]
  rcases eq_or_ne (u.value p) 0 with hp | hp
  · simp [hp]
  have h1 := value_refl_self v p
  rw [hv, hv, value_refl, inner_comm v u, ← hc', hv] at h1
  have hc2 : c * c = 1 :=
    mul_left_cancel₀ (mul_ne_zero hc hp) (by linear_combination (-1 / 2 : ℝ) * h1)
  linear_combination (-(u.value p * u.value q)) * hc2

/-- A normalised combination of two planes is a plane. -/
theorem exists_comb (u v : Wall) {α β : ℝ}
    (h : α ^ 2 + 2 * α * β * u.inner v + β ^ 2 = 1) :
    ∃ s : Wall, (∀ x : Wall, x.inner s = α * x.inner u + β * x.inner v) ∧
      ∀ w, s.idealValue w = α * u.idealValue w + β * v.idealValue w := by
  refine ⟨⟨α * u.a + β * v.a, (α : ℂ) * u.b + (β : ℂ) * v.b, α * u.d + β * v.d, ?_⟩,
    fun x => ?_, fun w => ?_⟩
  · have hu := u.normal
    have hv := v.normal
    simp only [inner, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re,
      ofReal_im] at h hu hv ⊢
    linear_combination h + α ^ 2 * hu + β ^ 2 * hv
  · simp only [inner, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  · induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      simp only [idealValue_coe, boundaryValue, map_add, map_mul, conj_ofReal, mul_re, mul_im,
        add_re, add_im, ofReal_re, ofReal_im, conj_re, conj_im]
      ring

/-- **Planes with disjoint caps** have product at most `-1`. -/
theorem inner_le_of_disjoint_cap {u v : Wall} (h : Disjoint u.cap v.cap) : u.inner v ≤ -1 := by
  by_contra hc
  rw [not_le] at hc
  rcases lt_or_ge (u.inner v) 1 with h1 | h1
  · set c := u.inner v with hc'
    set α := (√(2 + 2 * c))⁻¹
    set β := (√(2 - 2 * c))⁻¹
    have hα : α ^ 2 * (2 + 2 * c) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
    have hβ : β ^ 2 * (2 - 2 * c) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
    obtain ⟨s, hs, hs'⟩ := exists_comb u v (α := α) (β := α) (by linear_combination hα)
    obtain ⟨t, ht, ht'⟩ := exists_comb u v (α := β) (β := -β) (by linear_combination hβ)
    have hst : s.inner t = 0 := by
      rw [ht, inner_comm s u, inner_comm s v, hs, hs, inner_self, inner_self, inner_comm v u,
        ← hc']
      ring
    obtain ⟨q₁, hq₁, -⟩ := t.exists_value_eq_zero (UpperHalfSpace.mk 0 1 one_pos)
    obtain ⟨q, hq, k, -, hqv⟩ := s.exists_value_eq_zero q₁
    obtain ⟨w, l, hl, hw⟩ := s.exists_idealValue_of_value_eq_zero hq
    have hwt : t.idealValue w = 0 := by rw [hw, hst, hqv, hst, hq₁]; ring
    have hws : s.idealValue w < 0 := by
      rw [hw, hq, inner_self]
      exact mul_neg_of_pos_of_neg hl (by norm_num)
    rw [hs'] at hws
    rw [ht'] at hwt
    have hβ0 : β ≠ 0 := fun h0 => by rw [h0] at hβ; norm_num at hβ
    have huv : u.idealValue w = v.idealValue w :=
      mul_left_cancel₀ hβ0 (by linarith)
    have hα0 : 0 < α := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
    have hneg : v.idealValue w < 0 := by rw [huv] at hws; nlinarith
    exact Set.disjoint_left.1 h (show u.idealValue w < 0 by rw [huv]; exact hneg) hneg
  · obtain ⟨y, hy⟩ := v.nonempty_cap (UpperHalfSpace.mk 0 1 one_pos)
    have hyv : v.idealValue y < 0 := hy
    have hyu : 0 ≤ u.idealValue y := not_lt.1 fun h' => Set.disjoint_left.1 h h' hy
    obtain ⟨k, hk, e⟩ := u.exists_idealValue_sphereMap_refl y
    set x := sphereMap u.refl y
    have hxv : x ∈ v.cap := by
      show v.idealValue x < 0
      rw [e]
      exact mul_neg_of_pos_of_neg hk (by nlinarith)
    have hxu : u.idealValue x ≤ 0 := by
      rw [e, inner_self]
      nlinarith
    rcases hxu.lt_or_eq with hlt | heq
    · exact Set.disjoint_left.1 h hlt hxv
    · obtain ⟨z, hzv, hzu⟩ :=
        mem_closure_iff.1 (u.mem_closure_cap heq) _ v.isOpen_cap hxv
      exact Set.disjoint_left.1 h hzu hzv

end Wall

end Hyperbolic
