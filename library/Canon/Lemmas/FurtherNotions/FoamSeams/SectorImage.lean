/-
Homogeneous maps that carry sectors onto sectors.
-/
import Canon.Lemmas.FurtherNotions.FoamSeams.Arcs

/-!
# Images of flat sectors

An injective homogeneous map that carries a flat sector into the plane of another one, and the ends
and the middle of the one arc to those of the other, carries the sector onto the sector.

## Main result

* `FurtherNotions.FoamSeams.image_arcSector`
-/

open Set Filter Topology InstantonWeb
open scoped RealInnerProductSpace

namespace FurtherNotions.FoamSeams

variable {a b m a' b' m' : Space} {c c' : ℝ}

/-- The sector over an arc in coordinates symmetric to the middle. -/
theorem IsArc.mem_arcSector_iff_abs (h : IsArc a b m c) {x : Space} : x ∈ arcSector a b m ↔
    ∃ p q : ℝ, c * |q| ≤ p ∧ x = p • m + q • (a - c • m) := by
  have hc := h.nonneg
  rw [h.mem_arcSector_iff]
  constructor
  · rintro ⟨s, t, rfl, ht, hst⟩
    refine ⟨t + c * s, s, ?_, by module⟩
    rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rintro ⟨p, q, hpq, rfl⟩
    refine ⟨q, p - c * q, by module, ?_, ?_⟩
    · nlinarith [le_abs_self q]
    · nlinarith [neg_abs_le q]

/-- Sectors are cones. -/
theorem smul_mem_arcSector {r : ℝ} (hr : 0 ≤ r) {x : Space} (hx : x ∈ arcSector a b m) :
    r • x ∈ arcSector a b m := by
  obtain ⟨s, t, u, hs, ht, hu, rfl⟩ := hx
  exact ⟨r * s, r * t, r * u, by positivity, by positivity, by positivity, by module⟩

/-- The inner products with the middle and with the first end give the coordinates. -/
theorem IsArc.inner_eq_and (h : IsArc a b m c) (p q : ℝ) :
    ⟪m, p • m + q • (a - c • m)⟫ = p ∧
      ⟪a, p • m + q • (a - c • m)⟫ = c * p + (1 - c ^ 2) * q := by
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h.norm_left, h.norm_middle, real_inner_comm a m, h.inner_eq]
  constructor <;> ring

/-- **Sectors are carried onto sectors.** -/
theorem image_arcSector (h : IsArc a b m c) (h' : IsArc a' b' m' c') {g : Space → Space}
    (hc : ContinuousOn g (arcSector a b m)) (hi : InjOn g (arcSector a b m))
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ arcSector a b m, g (r • x) = r • g x)
    (hp : ∀ x ∈ arcSector a b m, ∃ s t : ℝ, g x = s • a' + t • m') (ha : g a = a') (hb : g b = b')
    (hm : g m = m') : g '' arcSector a b m = arcSector a' b' m' := by
  have h0 := h.nonneg
  have h1 := h.lt_one
  have h0' := h'.nonneg
  have hc1 : 0 < 1 - c ^ 2 := by nlinarith
  have hc1' : 0 < 1 - c' ^ 2 := by nlinarith [h'.lt_one]
  -- the coordinates in the plane of the second arc
  let P (x : Space) : ℝ := ⟪m', x⟫
  let Q (x : Space) : ℝ := (⟪a', x⟫ - c' * ⟪m', x⟫) / (1 - c' ^ 2)
  have hP : Continuous P := by fun_prop
  have hQ : Continuous Q := by fun_prop
  have hPQ (p q : ℝ) : P (p • m' + q • (a' - c' • m')) = p ∧
      Q (p • m' + q • (a' - c' • m')) = q := by
    obtain ⟨h2, h3⟩ := h'.inner_eq_and p q
    refine ⟨h2, ?_⟩
    simp only [Q, h2, h3]
    field_simp
    ring
  have hg {x} (hx : x ∈ arcSector a b m) : g x = P (g x) • m' + Q (g x) • (a' - c' • m') := by
    obtain ⟨s, t, hst⟩ := hp x hx
    have h2 : g x = (t + c' * s) • m' + s • (a' - c' • m') := by
      rw [hst]
      module
    rw [h2, (hPQ _ _).1, (hPQ _ _).2]
  -- the rays of the ends
  have hmem {p q : ℝ} (hpq : c * |q| ≤ p) : p • m + q • (a - c • m) ∈ arcSector a b m :=
    h.mem_arcSector_iff_abs.2 ⟨p, q, hpq, rfl⟩
  have hend {p q : ℝ} (hpq : c' * |q| = p) : p • m' + q • (a' - c' • m') =
      g ((c * |q|) • m + q • (a - c • m)) := by
    have ha1 : a ∈ arcSector a b m := ⟨1, 0, 0, by simp⟩
    have hb1 : b ∈ arcSector a b m := ⟨0, 1, 0, by simp⟩
    rcases le_total 0 q with hq | hq
    · rw [← hpq, abs_of_nonneg hq, show (c * q) • m + q • (a - c • m) = q • a by module,
        hs q hq a ha1, ha]
      module
    · rw [← hpq, abs_of_nonpos hq, show (c * -q) • m + q • (a - c • m) = (-q) • b by
        rw [h.eq_sub]; module, hs _ (neg_nonneg.2 hq) b hb1, hb, h'.eq_sub]
      module
  -- the path from one end to the other
  let γ (t : ℝ) : Space := (1 - (1 - c) * |t|) • m + t • (a - c • m)
  have hγ : Continuous γ := by fun_prop
  have hγm {t} (ht : t ∈ Icc (-1 : ℝ) 1) : γ t ∈ arcSector a b m :=
    hmem (by nlinarith [abs_le.2 ht])
  have hgγ : ContinuousOn (g ∘ γ) (Icc (-1) 1) := hc.comp hγ.continuousOn fun t ht => hγm ht
  have huniq {p q p' q' : ℝ} (e : p • m + q • (a - c • m) = p' • m + q' • (a - c • m)) :
      p = p' ∧ q = q' := by
    obtain ⟨h2, h3⟩ := h.inner_eq_and p q
    obtain ⟨h4, h5⟩ := h.inner_eq_and p' q'
    rw [e, h4] at h2
    rw [e, h5, h2] at h3
    exact ⟨h2.symm, mul_left_cancel₀ hc1.ne' (add_left_cancel h3).symm⟩
  have hne {t} (ht : t ∈ Ioo (-1 : ℝ) 1) : c' * |Q (g (γ t))| ≠ P (g (γ t)) := fun e => by
    obtain ⟨h2, h3⟩ := huniq (hi (hγm (Ioo_subset_Icc_self ht)) (hmem le_rfl)
      ((hg (hγm (Ioo_subset_Icc_self ht))).trans (hend e)))
    rw [← h3] at h2
    exact (abs_lt.2 ht).ne (by linarith)
  have hm0 : P m' = 1 ∧ Q m' = 0 := by simpa using hPQ 1 0
  have hγ1 : g (γ 1) = c' • m' + (1 : ℝ) • (a' - c' • m') := by
    rw [show γ 1 = a by simp [γ], ha]
    module
  have hγ2 : g (γ (-1)) = c' • m' + (-1 : ℝ) • (a' - c' • m') := by
    rw [show γ (-1) = b by simp only [γ, h.eq_sub, abs_neg, abs_one]; module, hb, h'.eq_sub]
    module
  have hle {t} (ht : t ∈ Icc (-1 : ℝ) 1) : c' * |Q (g (γ t))| ≤ P (g (γ t)) := by
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [hγ1, (hPQ _ _).1, (hPQ _ _).2, abs_one, mul_one]
    rcases eq_or_ne t (-1) with rfl | ht2
    · rw [hγ2, (hPQ _ _).1, (hPQ _ _).2, abs_neg, abs_one, mul_one]
    by_contra! hlt
    obtain ⟨u, hu, hu0⟩ := isPreconnected_Ioo.intermediate_value
      (f := fun t => P (g (γ t)) - c' * |Q (g (γ t))|) (a := t) (b := 0)
      ⟨ht.1.lt_of_ne' ht2, ht.2.lt_of_ne ht1⟩ (by norm_num)
      (((hP.comp_continuousOn hgγ).sub (continuousOn_const.mul
        (hQ.comp_continuousOn hgγ).abs)).mono Ioo_subset_Icc_self)
      (show (0 : ℝ) ∈ _ from ⟨by linarith, by simp [γ, hm, hm0]⟩)
    exact hne hu (by linarith)
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, q, hpq, rfl⟩ := h.mem_arcSector_iff_abs.1 hx
    have hr : |q| ≤ p + (1 - c) * |q| := by linarith
    have hr0 : 0 ≤ p + (1 - c) * |q| := (abs_nonneg q).trans hr
    obtain ⟨t, ht, htx⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, p • m + q • (a - c • m) =
        (p + (1 - c) * |q|) • γ t := by
      rcases hr0.eq_or_lt with e | hlt
      · obtain rfl : q = 0 := abs_nonpos_iff.1 (hr.trans_eq e.symm)
        refine ⟨0, by norm_num, ?_⟩
        rw [← e, show p = 0 by simpa using e.symm]
        simp
      · refine ⟨q / (p + (1 - c) * |q|), abs_le.1 ?_, ?_⟩
        · rwa [abs_div, abs_of_pos hlt, div_le_one hlt]
        · simp only [γ, abs_div, abs_of_pos hlt, smul_add, smul_smul, mul_div_cancel₀ _ hlt.ne']
          congr 2
          field_simp
          ring
    rw [htx, hs _ hr0 _ (hγm ht)]
    exact smul_mem_arcSector hr0 (h'.mem_arcSector_iff_abs.2 ⟨_, _, hle ht, hg (hγm ht)⟩)
  · obtain ⟨p, q, hpq, rfl⟩ := h'.mem_arcSector_iff_abs.1 hy
    rcases hpq.eq_or_lt with e | hlt
    · exact ⟨_, hmem le_rfl, (hend e).symm⟩
    have hp0 : 0 < p := (mul_nonneg h0' (abs_nonneg q)).trans_lt hlt
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (f := fun t => p * Q (g (γ t)) - q * P (g (γ t)))
      ((continuousOn_const.mul (hQ.comp_continuousOn hgγ)).sub
        (continuousOn_const.mul (hP.comp_continuousOn hgγ))) (show (0 : ℝ) ∈ _ from by
      simp only [hγ1, hγ2, (hPQ _ _).1, (hPQ _ _).2]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left (le_abs_self q) h0',
        mul_le_mul_of_nonneg_left (neg_abs_le q) h0'])
    have ht0 : p * Q (g (γ t)) = q * P (g (γ t)) := sub_eq_zero.1 ht0
    have hP0 : 0 < P (g (γ t)) := by
      refine ((mul_nonneg h0' (abs_nonneg _)).trans (hle ht)).lt_of_ne' fun e => ?_
      have e' : Q (g (γ t)) = 0 := by simpa [e, hp0.ne'] using ht0
      obtain ⟨h2, h3⟩ := huniq (hi (hγm ht) (hmem le_rfl) ((hg (hγm ht)).trans
        (hend (by rw [e, e', abs_zero, mul_zero]))))
      rw [e', h3.trans e', abs_zero] at h2
      linarith
    refine ⟨(p / P (g (γ t))) • γ t, smul_mem_arcSector (by positivity) (hγm ht), ?_⟩
    rw [hs _ (by positivity) _ (hγm ht)]
    have h2 := hg (hγm ht)
    generalize P (g (γ t)) = r, Q (g (γ t)) = s at *
    rw [h2, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hP0.ne', div_mul_eq_mul_div, ht0,
      mul_div_cancel_right₀ _ hP0.ne']

end FurtherNotions.FoamSeams
