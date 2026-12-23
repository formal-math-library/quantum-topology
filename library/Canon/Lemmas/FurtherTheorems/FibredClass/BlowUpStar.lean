/-
Polar coordinates of flat models near the circles of directions.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.BlowUp
import Canon.Lemmas.Surface.FlatCover.ModelExists
import Canon.Lemmas.Surface.FlatCover.ModelStar

/-!
# The stars of a flat model at the circles of directions

The rays of a flat model at a puncture do not spiral: in the completion of the surface by circles of
directions each of them converges to a point of the circle, which depends continuously on the angle.

## Main result

* `FurtherTheorems.FibredClass.IsBlowUp.exists_continuousOn_star`: the polar coordinates of a star
  extend to its circle.
-/

open Complex Filter Jordan Metric Set Surface Topology
open scoped NNReal Real

namespace FurtherTheorems.FibredClass

variable {S Sbar X : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace X]
  {ι : S → Sbar} {F : TransverseMeasuredFoliations ι} {M : FlatStars F} {N : FlatModel S}
  {q : N.Special} {y : ↥(range ι)ᶜ}

/-- In the coordinate of a puncture the polar coordinates of a flat model are those of the plane, up
to the exponent. -/
theorem star_pow_eq (hN : N.charts = F.charts) {s₀ : ℝ} (hs₀ : s₀ ≤ N.radius)
    (hq : Tendsto (fun z : ℝ × ℝ => ι (N.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y))
    (hs : ∀ s ∈ Ioo 0 s₀, ∀ θ, ι (N.star q s θ) ∈ (M.star (cusp y)).source) {s : ℝ}
    (h : s ∈ Ioo 0 s₀) (θ : ℝ) :
    M.star (cusp y) (ι (N.star q s θ)) ^ M.prong (cusp y) = polarPoint (s, θ) ^ 2 := by
  set H := M.star (cusp y)
  set p := M.prong (cusp y)
  set w : ℂ := exp (θ * I) with hw
  have hpoly : ∀ d : ℂ, ∀ x : ℝ, (x * w + d) ^ 2 =
      ((Polynomial.X * Polynomial.C w + Polynomial.C d) ^ 2).eval (x : ℂ) := fun d x => by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
  have key : ∀ x ∈ Ioo 0 s₀, ∃ d : ℂ, ∀ᶠ t : ℝ in 𝓝 x,
      H (ι (N.star q t θ)) ^ p = (t * w + d) ^ 2 := by
    intro x hx
    have hxr : x ∈ Ioo 0 N.radius := ⟨hx.1, hx.2.trans_le hs₀⟩
    obtain ⟨e, he, hxe⟩ := FlatModel.exists_chart_star (q := q) hxr θ
    obtain ⟨σ, b, hb⟩ := FlatModel.exists_reading_star hxr θ he hxe
    obtain ⟨a, ha⟩ := M.sq_eq (cusp y) e (hN ▸ he) _ hxe (hs x hx θ)
    have hσ : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have h1 : Tendsto (fun t : ℝ => (t, θ)) (𝓝 x) (𝓝 (x, θ)) := by
      exact (Continuous.prodMk_left θ).tendsto x
    have h2 : Tendsto (fun t : ℝ => N.star q t θ) (𝓝 x) (𝓝 (N.star q x θ)) :=
      ((N.continuousOn_star q).continuousAt (prod_mem_nhds (Ioo_mem_nhds hxr.1 hxr.2)
        univ_mem)).tendsto.comp h1
    refine ⟨(σ : ℤ) * (b - a), ?_⟩
    filter_upwards [h1.eventually hb, h2.eventually ha] with t h3 h4
    rw [← h4, h3.2, polarPoint]
    linear_combination ((t * w) ^ 2 - (b - a) ^ 2) * hσ
  have hm : s₀ / 2 ∈ Ioo 0 s₀ := ⟨half_pos (h.1.trans h.2), half_lt_self (h.1.trans h.2)⟩
  obtain ⟨d, hd⟩ := key _ hm
  have hall : ∀ x ∈ Ioo 0 s₀, H (ι (N.star q x θ)) ^ p = (x * w + d) ^ 2 := fun x hx => by
    rw [hpoly]
    refine eq_eval_of_locally (Y := fun x => H (ι (N.star q x θ)) ^ p) (fun x hx => ?_) hm ?_ hx
    · obtain ⟨d, h⟩ := key x hx
      exact ⟨_, h.mono fun t ht => ht.trans (hpoly d t)⟩
    · exact hd.mono fun t ht => ht.trans (hpoly d t)
  have hd0 : d = 0 := by
    have h1 : Tendsto (fun x : ℝ => ι (N.star q x θ)) (𝓝[>] 0) (𝓝 y) :=
      hq.comp (tendsto_id.prodMk tendsto_top)
    have h2 := ((H.continuousAt (M.mem_source (cusp y))).tendsto.comp h1).pow p
    rw [M.apply_self, zero_pow (M.prong_ne_zero _)] at h2
    have h3 : Tendsto (fun x : ℝ => ((x : ℂ) * w + d) ^ 2) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
      have : Continuous fun x : ℝ => ((x : ℂ) * w + d) ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (h3.congr' ?_) h2)
    filter_upwards [Ioo_mem_nhdsGT (h.1.trans h.2)] with x hx using (hall x hx).symm
  rw [hall s h, hd0, add_zero, polarPoint]

/-- The polar coordinates of a flat model go to rays in the coordinate of a puncture. -/
theorem exists_star_eq (hN : N.charts = F.charts) {s₀ : ℝ} (h₀ : 0 < s₀) (hs₀ : s₀ ≤ N.radius)
    (hq : Tendsto (fun z : ℝ × ℝ => ι (N.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y))
    (hs : ∀ s ∈ Ioo 0 s₀, ∀ θ, ι (N.star q s θ) ∈ (M.star (cusp y)).source) :
    ∃ v : ℝ → Circle, Continuous v ∧ Function.Surjective v ∧ ∀ s ∈ Ioo 0 s₀, ∀ θ,
      M.star (cusp y) (ι (N.star q s θ)) =
        ((s ^ (2 / M.prong (cusp y) : ℝ) : ℝ) : ℂ) * v θ := by
  set H := M.star (cusp y)
  set p := M.prong (cusp y)
  have hp : p ≠ 0 := M.prong_ne_zero _
  set E : ℝ × ℝ → ℂ := fun z => ((z.1 ^ (2 / p : ℝ) : ℝ) : ℂ) * exp ((2 * z.2 / p : ℝ) * I) with hE
  have hE0 : ∀ z : ℝ × ℝ, 0 < z.1 → E z ≠ 0 := fun z hz =>
    mul_ne_zero (ofReal_ne_zero.2 (Real.rpow_pos_of_pos hz _).ne') (exp_ne_zero _)
  have hEp : ∀ z : ℝ × ℝ, 0 < z.1 → E z ^ p = polarPoint z ^ 2 := fun z hz => by
    rw [hE]
    dsimp only
    rw [← starMap_ofReal p z.2 hz, starMap_pow hp, polarPoint, mul_comm]
  have hEc : ContinuousOn E (Ioo 0 s₀ ×ˢ univ) :=
    (continuous_ofReal.comp_continuousOn (continuousOn_fst.rpow_const fun z hz =>
      Or.inl hz.1.1.ne')).mul (Continuous.continuousOn (by fun_prop))
  have hwc : ContinuousOn (fun z : ℝ × ℝ => H (ι (N.star q z.1 z.2))) (Ioo 0 s₀ ×ˢ univ) := by
    refine H.continuousOn.comp (F.isOpenEmbedding.continuous.comp_continuousOn
      ((N.continuousOn_star q).mono (prod_mono (Ioo_subset_Ioo le_rfl hs₀) subset_rfl))) ?_
    exact fun z hz => hs z.1 hz.1 z.2
  have hV : ∀ z ∈ Ioo 0 s₀ ×ˢ (univ : Set ℝ), (H (ι (N.star q z.1 z.2)) / E z) ^ p = 1 := by
    intro z hz
    rw [div_pow, star_pow_eq hN hs₀ hq hs hz.1, hEp z hz.1.1, div_self]
    rw [← hEp z hz.1.1]
    exact pow_ne_zero p (hE0 z hz.1.1)
  have hm : (s₀ / 2, (0 : ℝ)) ∈ Ioo 0 s₀ ×ˢ (univ : Set ℝ) :=
    ⟨⟨half_pos h₀, half_lt_self h₀⟩, mem_univ _⟩
  set ω : ℂ := H (ι (N.star q (s₀ / 2) 0)) / E (s₀ / 2, 0) with hω
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = ω :=
    ⟨⟨ω, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_pow_eq_one (hV _ hm) hp)⟩, rfl⟩
  refine ⟨fun θ => Circle.exp (2 * θ / p) * ζ, by fun_prop,
    fun u => ⟨p * arg (u * ζ⁻¹ : Circle) / 2, ?_⟩, fun s h θ => ?_⟩
  · have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
    dsimp only
    rw [show 2 * (p * arg (u * ζ⁻¹ : Circle) / 2) / (p : ℝ) = arg (u * ζ⁻¹ : Circle) by field_simp,
      Circle.exp_arg, inv_mul_cancel_right]
  have h1 := eqOn_of_pow_eq (f := fun z : ℝ × ℝ => H (ι (N.star q z.1 z.2)) / E z)
    (isPreconnected_Ioo.prod isPreconnected_univ) (hwc.div hEc fun z hz => hE0 z hz.1.1) hp hV
    (x := (s, θ)) ⟨h, mem_univ _⟩ hm
  dsimp only at h1
  rw [div_eq_iff (hE0 _ h.1)] at h1
  rw [h1, ← hω, Circle.coe_mul, Circle.coe_exp, hζ]
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

/-- The stars of a flat model shrink to a puncture through the source of its coordinate. -/
theorem exists_forall_mem_source
    (hq : Tendsto (fun z : ℝ × ℝ => ι (N.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y)) :
    ∃ s₀ > 0, s₀ ≤ N.radius ∧
      ∀ s ∈ Ioo 0 s₀, ∀ θ, ι (N.star q s θ) ∈ (M.star (cusp y)).source := by
  have h1 := mem_prod_top.1
    (hq.eventually ((M.star (cusp y)).open_source.mem_nhds (M.mem_source _)))
  obtain ⟨s, hs, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  exact ⟨min s N.radius, lt_min hs N.radius_pos, min_le_right _ _, fun t ht θ =>
    h2 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ θ⟩

variable {j : S → X} {c : ↥(range ι)ᶜ × Circle × ℝ≥0 → X}

/-- **The polar coordinates of a flat model extend to the circles of directions.** -/
theorem IsBlowUp.exists_continuousOn_star (h : IsBlowUp M j c) (hN : N.charts = F.charts)
    (hq : Tendsto (fun z : ℝ × ℝ => ι (N.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y)) :
    ∃ f : ℝ × ℝ → X, ContinuousOn f (Ico 0 N.radius ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 N.radius, ∀ θ, f (s, θ) = j (N.star q s θ)) ∧ ∀ θ, f (0, θ) ∉ range j := by
  obtain ⟨s₀, h₀, hs₀, hs⟩ := exists_forall_mem_source (M := M) hq
  obtain ⟨v, hv, -, hvs⟩ := exists_star_eq (M := M) hN h₀ hs₀ hq hs
  refine ⟨fun z => if 0 < z.1 then j (N.star q z.1 z.2) else c (y, v z.2, 0), fun z hz => ?_,
    fun s hs θ => if_pos hs.1, fun θ => ?_⟩
  · rcases hz.1.1.eq_or_lt with h0 | h0
    · have h1 : ContinuousWithinAt (fun z : ℝ × ℝ => if 0 < z.1 then j (N.star q z.1 z.2) else
          c (y, v z.2, 0)) {z | z.1 = 0} z := by
        have h2 : Continuous fun z : ℝ × ℝ => c (y, v z.2, 0) :=
          h.collar.continuous.comp (by fun_prop)
        exact h2.continuousWithinAt.congr (fun z hz => if_neg (by simp [show z.1 = 0 from hz]))
          (if_neg h0.not_lt)
      have h2 : ContinuousWithinAt (fun z : ℝ × ℝ => if 0 < z.1 then j (N.star q z.1 z.2) else
          c (y, v z.2, 0)) {z | 0 < z.1} z := by
        have hp : (0 : ℝ) < 2 / M.prong (cusp y) :=
          div_pos two_pos (Nat.cast_pos.2 (M.one_le_prong _))
        have h3 : Tendsto (fun z : ℝ × ℝ => z.1 ^ (2 / M.prong (cusp y) : ℝ))
            (𝓝[{z | 0 < z.1}] z) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h4 := (continuousAt_fst (p := z)).rpow_const (p := 2 / M.prong (cusp y))
              (Or.inr hp.le)
            have h5 := h4.tendsto
            rw [← h0, Real.zero_rpow hp.ne'] at h5
            exact h5.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w hw using Real.rpow_pos_of_pos hw _
        rw [ContinuousWithinAt, if_neg h0.not_lt]
        refine (h.tendsto h3 ((hv.comp continuous_snd).continuousAt.mono_left nhdsWithin_le_nhds)
          (g := fun z => N.star q z.1 z.2) ?_).congr' ?_
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_fst.eventually
            (Iio_mem_nhds (h0.symm.trans_lt h₀)))] with w hw hw'
          exact ⟨hs _ ⟨hw, hw'⟩ _, hvs _ ⟨hw, hw'⟩ _⟩
        · filter_upwards [self_mem_nhdsWithin] with w hw using (if_pos hw).symm
      refine (h1.union h2).mono fun w hw => ?_
      exact hw.1.1.eq_or_lt.imp Eq.symm id
    · have h1 := (N.continuousOn_star q).continuousAt
        (prod_mem_nhds (Ioo_mem_nhds h0 hz.1.2) (univ_mem (f := 𝓝 z.2)))
      refine (ContinuousAt.congr (h.interior.continuous.continuousAt.comp h1)
        ?_).continuousWithinAt
      filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds h0)] with w hw
      exact (if_pos hw).symm
  · dsimp only
    rw [if_neg (lt_irrefl 0), h.apply_mem_range_iff]
    exact fun h => h rfl

end FurtherTheorems.FibredClass
