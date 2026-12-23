/-
Injective maps of the hyperbolic plane do not link the ends of rays.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsPlaneLine

/-!
# The ends of rays under an injective map

Four rays of the hyperbolic plane run to points at infinity, and so do their images under an
injective continuous map.  If the first and the third ray are separated from the other two by a
chord of the disc, each pair is joined by a line on its side of the chord.  The images of the two
lines are disjoint, so their ends are not linked.

## Main statement

* `GarsideBaxter.HigherTeichmuller.mul_vecDet_nonneg_of_injective`
-/

open Metric Set Filter Topology Teichmuller
open scoped UpperHalfPlane

namespace GarsideBaxter.HigherTeichmuller

/-- Two rays that end up in a convex part of the disc are joined by a line in it. -/
theorem exists_line_of_rays {K : Set ℂ} (hK : Convex ℝ K) (hKb : K ⊆ ball 0 1)
    {r r' : ℝ → ball (0 : ℂ) 1} (hr : Continuous r) (hr' : Continuous r')
    (h : ∀ᶠ t in atTop, (r t : ℂ) ∈ K) (h' : ∀ᶠ t in atTop, (r' t : ℂ) ∈ K) :
    ∃ u : Ioo (0 : ℝ) 1 → ball (0 : ℂ) 1, Continuous u ∧ (∀ s, (u s : ℂ) ∈ K) ∧
      Tendsto u (comap Subtype.val (𝓝 0)) (map r atTop) ∧
      Tendsto u (comap Subtype.val (𝓝 1)) (map r' atTop) := by
  obtain ⟨T, hT⟩ := (h.and h').exists_forall_of_atTop
  let a : ℝ → ℝ := fun s => max 0 (min 1 (3 * s - 1))
  have ha : ∀ s, 0 ≤ a s ∧ a s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmem : ∀ s : Ioo (0 : ℝ) 1, (1 - a s) • (r (T + (s : ℝ)⁻¹) : ℂ) +
      a s • (r' (T + (1 - (s : ℝ))⁻¹) : ℂ) ∈ K := fun s =>
    hK (hT _ (by linarith [inv_pos.2 s.2.1])).1
      (hT _ (by linarith [inv_pos.2 (sub_pos.2 s.2.2)])).2 (by linarith [ha s]) (ha s).1 (by ring)
  have hc0 : Continuous fun s : Ioo (0 : ℝ) 1 => T + (s : ℝ)⁻¹ :=
    continuous_const.add (continuous_subtype_val.inv₀ fun s => s.2.1.ne')
  have hc1 : Continuous fun s : Ioo (0 : ℝ) 1 => T + (1 - (s : ℝ))⁻¹ :=
    continuous_const.add ((continuous_const.sub continuous_subtype_val).inv₀
      fun s => (sub_pos.2 s.2.2).ne')
  have hinv : Tendsto (fun s : ℝ => T + s⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_inv_nhdsGT_zero
  refine ⟨fun s => ⟨_, hKb (hmem s)⟩, ?_, hmem, ?_, ?_⟩
  · have := continuous_subtype_val.comp (hr.comp hc0)
    have := continuous_subtype_val.comp (hr'.comp hc1)
    exact Continuous.subtype_mk (by fun_prop) _
  · refine Tendsto.congr' ?_ (tendsto_map.comp (hinv.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_comap, .of_forall fun s : Ioo (0 : ℝ) 1 => s.2.1⟩)))
    filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).comap _] with s hs
    have : a s = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    exact Subtype.ext (by simp [this])
  · have h1 : Tendsto (fun s : Ioo (0 : ℝ) 1 => 1 - (s : ℝ)) (comap Subtype.val (𝓝 1)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous fun x : ℝ => 1 - x).tendsto' 1 0 (by simp)
        |>.comp tendsto_comap, .of_forall fun s => sub_pos.2 s.2.2⟩
    refine Tendsto.congr' ?_ (tendsto_map.comp (hinv.comp h1))
    filter_upwards [(eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).comap _] with s hs
    have : a s = 1 := by
      simp only [a]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    exact Subtype.ext (by simp [this])

/-- A quadratic form of a vector, against its square length, is an affine function of the point of
the circle. -/
theorem affine_horoCentre (P Q R : ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    (P + R) / 2 + (P - R) / 2 * (horoCentre v).re - Q / 2 * (horoCentre v).im =
      (P * v.1 ^ 2 + Q * (v.1 * v.2) + R * v.2 ^ 2) / (v.1 ^ 2 + v.2 ^ 2) := by
  have h := (sq_add_sq_pos hv).ne'
  have h' : v.1 * v.1 + v.2 * v.2 ≠ 0 := by simpa [sq] using h
  simp only [horoCentre, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  simp
  field_simp
  ring

/-- **Rays on two sides of a chord have unlinked images.**  The chord is where a quadratic form of
the ends vanishes. -/
theorem not_linked_of_injective {f : ℍ → ℍ} (hf : Continuous f) (hfi : Function.Injective f)
    {u : Fin 4 → ℝ → ℍ} (hu : ∀ i, Continuous (u i)) {a b : Fin 4 → ℝ × ℝ} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, b i ≠ 0) (hua : ∀ i, Tendsto (fun t => horoCayley (u i t)) atTop (𝓝 (horoCentre (a i))))
    (hub : ∀ i, Tendsto (fun t => horoCayley (f (u i t))) atTop (𝓝 (horoCentre (b i))))
    {P Q R : ℝ} {q : ℝ × ℝ → ℝ} (hq : ∀ v, q v = P * v.1 ^ 2 + Q * (v.1 * v.2) + R * v.2 ^ 2)
    (h0 : 0 < q (a 0)) (h2 : 0 < q (a 2)) (h1 : q (a 1) < 0) (h3 : q (a 3) < 0) :
    ¬ (vecDet3 (b 0) (b 2) (b 1) < 0 ∧ 0 < vecDet3 (b 0) (b 2) (b 3)) := by
  let L : ℂ → ℝ := fun c => (P + R) / 2 + (P - R) / 2 * c.re - Q / 2 * c.im
  have hL : Continuous L := by fun_prop
  have hconv : ∀ σ : ℝ, Convex ℝ (ball (0 : ℂ) 1 ∩ {c | 0 < σ * L c}) := fun σ =>
    (convex_ball 0 1).inter fun x hx y hy s t hs ht hst => by
      have e : σ * L (s • x + t • y) = s * (σ * L x) + t * (σ * L y) := by
        simp [L]
        linear_combination -σ * (P + R) / 2 * hst
      rw [mem_ofPred_eq, e]
      rcases hs.eq_or_lt with rfl | hs
      · rw [zero_mul, zero_add, (zero_add t).symm.trans hst, one_mul]
        exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hs hx) (mul_nonneg ht (le_of_lt hy))
  let r : Fin 4 → ℝ → ball (0 : ℂ) 1 := fun i t => cayleyHomeomorph (u i t)
  have hr : ∀ i, Continuous (r i) := fun i => cayleyHomeomorph.continuous.comp (hu i)
  have hside : ∀ (σ : ℝ) i, 0 < σ * q (a i) →
      ∀ᶠ t in atTop, (r i t : ℂ) ∈ ball (0 : ℂ) 1 ∩ {c | 0 < σ * L c} := fun σ i hi => by
    have h : Tendsto (fun t => σ * L (horoCayley (u i t))) atTop
        (𝓝 (σ * q (a i) / ((a i).1 ^ 2 + (a i).2 ^ 2))) := by
      rw [mul_div_assoc, hq, ← affine_horoCentre P Q R (ha i)]
      exact ((hL.tendsto _).comp (hua i)).const_mul σ
    exact (h.eventually_const_lt (div_pos hi (sq_add_sq_pos (ha i)))).mono fun t ht =>
      ⟨(r i t).2, ht⟩
  obtain ⟨l, hl, hlK, hl0, hl1⟩ := exists_line_of_rays (hconv 1)
    inter_subset_left (hr 0) (hr 2) (hside 1 0 (by linarith)) (hside 1 2 (by linarith))
  obtain ⟨l', hl', hlK', hl0', hl1'⟩ := exists_line_of_rays (hconv (-1))
    inter_subset_left (hr 1) (hr 3) (hside (-1) 1 (by linarith)) (hside (-1) 3 (by linarith))
  have hF : Continuous fun x => f (cayleyHomeomorph.symm x) :=
    hf.comp cayleyHomeomorph.symm.continuous
  have hmap : ∀ i {v : Ioo (0 : ℝ) 1 → ball (0 : ℂ) 1} {k}, Tendsto v k (map (r i) atTop) →
      Tendsto (fun s => f (cayleyHomeomorph.symm (v s))) k (map (fun t => f (u i t)) atTop) :=
    fun i v k hv => ((tendsto_map (f := fun x => f (cayleyHomeomorph.symm x))).comp hv).mono_right
      (by simp [map_map, Function.comp_def, r])
  refine vecDet3_mul_nonneg_of_disjoint (Ψ := Homeomorph.refl ℍ)
    (cusp := fun i => map (fun t => f (u i t)) atTop) hb (fun i => tendsto_map'_iff.2 (hub i))
    (hF.comp hl) (hF.comp hl') (hmap 0 hl0) (hmap 2 hl1) (hmap 1 hl0') (hmap 3 hl1') fun s t e => ?_
  have h : 0 < 1 * L (l s) := (hlK s).2
  have h' : 0 < -1 * L (l' t) := (hlK' t).2
  rw [← cayleyHomeomorph.symm.injective (hfi e)] at h'
  linarith

/-- **An injective map does not link the ends of rays.**  If the ends `a 0`, `a 2` of two rays do
not separate the ends `a 1`, `a 3` of two others, neither do the ends of the images. -/
theorem mul_vecDet_nonneg_of_injective {f : ℍ → ℍ} (hf : Continuous f)
    (hfi : Function.Injective f) {u : Fin 4 → ℝ → ℍ} (hu : ∀ i, Continuous (u i))
    {a b : Fin 4 → ℝ × ℝ} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hua : ∀ i, Tendsto (fun t => horoCayley (u i t)) atTop (𝓝 (horoCentre (a i))))
    (hub : ∀ i, Tendsto (fun t => horoCayley (f (u i t))) atTop (𝓝 (horoCentre (b i))))
    (h : 0 < vecDet (a 1) (a 0) * vecDet (a 3) (a 0) * (vecDet (a 1) (a 2) * vecDet (a 3) (a 2))) :
    0 ≤ vecDet (b 1) (b 0) * vecDet (b 3) (b 0) * (vecDet (b 1) (b 2) * vecDet (b 3) (b 2)) := by
  set K := vecDet (a 1) (a 0) * vecDet (a 3) (a 0) with hK
  have hK0 : 0 < K ^ 2 := by
    have : K ≠ 0 := fun h0 => by simp [h0] at h
    positivity
  obtain ⟨ε, hε, hε0, hε2⟩ : ∃ ε > 0, ε * ((a 0).1 ^ 2 + (a 0).2 ^ 2) < K ^ 2 ∧
      ε * ((a 2).1 ^ 2 + (a 2).2 ^ 2) < K * (vecDet (a 1) (a 2) * vecDet (a 3) (a 2)) := by
    have h1 := lt_min (div_pos hK0 (sq_add_sq_pos (ha 0))) (div_pos h (sq_add_sq_pos (ha 2)))
    obtain ⟨ε, hε, hε'⟩ := exists_between h1
    exact ⟨ε, hε, (lt_div_iff₀ (sq_add_sq_pos (ha 0))).1 (hε'.trans_le (min_le_left _ _)),
      (lt_div_iff₀ (sq_add_sq_pos (ha 2))).1 (hε'.trans_le (min_le_right _ _))⟩
  let q : ℝ × ℝ → ℝ := fun v => K * (vecDet (a 1) v * vecDet (a 3) v) - ε * (v.1 ^ 2 + v.2 ^ 2)
  have hq : ∀ v, q v = (K * ((a 1).2 * (a 3).2) - ε) * v.1 ^ 2 +
      -(K * ((a 1).1 * (a 3).2 + (a 1).2 * (a 3).1)) * (v.1 * v.2) +
      (K * ((a 1).1 * (a 3).1) - ε) * v.2 ^ 2 := fun v => by simp only [q, vecDet]; ring
  have h0 : 0 < q (a 0) := by simp only [q]; rw [← hK]; linarith
  have h2 : 0 < q (a 2) := by simp only [q]; linarith
  have hneg : ∀ i, i = 1 ∨ i = 3 → q (a i) < 0 := fun i hi => by
    have h1 : vecDet (a 1) (a i) * vecDet (a 3) (a i) = 0 := by
      rcases hi with rfl | rfl <;> simp only [vecDet] <;> ring
    simp only [q, h1, mul_zero, zero_sub]
    exact neg_neg_of_pos (mul_pos hε (sq_add_sq_pos (ha i)))
  have k1 := not_linked_of_injective hf hfi hu ha hb hua hub hq h0 h2 (hneg 1 (.inl rfl))
    (hneg 3 (.inr rfl))
  have k3 := not_linked_of_injective hf hfi (fun i => hu (Equiv.swap 1 3 i))
    (fun i => ha (Equiv.swap 1 3 i)) (fun i => hb (Equiv.swap 1 3 i))
    (fun i => hua (Equiv.swap 1 3 i)) (fun i => hub (Equiv.swap 1 3 i)) hq h0 h2
    (hneg 3 (.inr rfl)) (hneg 1 (.inl rfl))
  by_cases h02 : vecDet (b 0) (b 2) = 0
  · refine (sq_nonneg (vecDet (b 1) (b 0) * vecDet (b 3) (b 2))).trans_eq ?_
    simp only [vecDet] at h02 ⊢
    linear_combination ((b 1).1 * (b 0).2 - (b 1).2 * (b 0).1) *
      ((b 3).1 * (b 2).2 - (b 3).2 * (b 2).1) * ((b 1).1 * (b 3).2 - (b 1).2 * (b 3).1) * h02
  · by_contra hlt
    have hx : vecDet3 (b 0) (b 2) (b 1) * vecDet3 (b 0) (b 2) (b 3) < 0 := by
      have := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h02) (not_le.1 hlt)
      simp only [vecDet3, vecDet] at this ⊢
      linarith
    rcases mul_neg_iff.1 hx with ⟨hp, hn⟩ | hnp
    · exact k3 ⟨hn, hp⟩
    · exact k1 hnp

end GarsideBaxter.HigherTeichmuller
