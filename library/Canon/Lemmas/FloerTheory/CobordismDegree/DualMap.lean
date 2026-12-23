/-
Maps to the circle dual to a circle on a Riemann surface, concentrated near the circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualClass

/-!
# Concentrated dual maps

The map of a Riemann surface to the circle which is dual to an embedded circle may be chosen to be
one on a given closed set that misses the circle.

## Main results

* `FloerTheory.CobordismDegree.exists_squeeze`: a map of the circle to itself of degree one which is
  one off a neighbourhood of `-1`.
* `FloerTheory.CobordismDegree.exists_dualMap`: the dual map.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerTheory.AbsoluteGrading Bruschlinsky HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.CobordismDegree

/-- **Squeezing the circle.**  For every neighbourhood of `-1` there is a map of the circle to
itself of degree one which is one off the neighbourhood, takes the value `-1` at `-1` only, and
keeps near `-1` the sign of the imaginary part. -/
theorem exists_squeeze {O : Set Circle} (hO : O ∈ 𝓝 (-1 : Circle)) :
    ∃ r : C(Circle, Circle), Circle.degree r = 1 ∧ (∀ u, r u = -1 ↔ u = -1) ∧ (∀ u ∉ O, r u = 1) ∧
      ∀ᶠ u : Circle in 𝓝 (-1), ∀ s : ℝ, s * (u : ℂ).im < 0 → s * (r u : ℂ).im < 0 := by
  have hexp : ∀ u : Circle, Circle.exp (Complex.arg ((-u : Circle) : ℂ)) = -u := fun u =>
    Circle.exp_arg _
  have hπ : Circle.exp π = -1 := Circle.exp_eq_neg_one_iff.2 ⟨0, by simp⟩
  have hI : ∀ s : ℝ, ((-Circle.exp s : Circle) : ℂ).im = -Real.sin s := fun s => by
    simp [Complex.exp_ofReal_mul_I_im]
  obtain ⟨ε, hε, hε1, hεO⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ u : Circle, |Complex.arg ((-u : Circle) : ℂ)| < ε → u ∈ O := by
    have h : ∀ᶠ s : ℝ in 𝓝 0, -Circle.exp s ∈ O :=
      (Circle.exp.continuous.neg.tendsto 0).eventually (by simpa using hO)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun u hu => ?_⟩
    have := h (y := Complex.arg ((-u : Circle) : ℂ)) (by simpa using hu.trans_le (min_le_left _ _))
    rwa [hexp, neg_neg] at this
  let c : ℝ → ℝ := fun s => max (-1) (min 1 (s / ε))
  have hc : Continuous c := by fun_prop
  have hc1 : ∀ s, ε ≤ |s| → -Circle.exp (π * c s) = 1 := fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [show c s = 1 from ?_, mul_one, hπ, neg_neg]
      rw [show c s = max (-1) (min 1 (s / ε)) from rfl, min_eq_left ((one_le_div hε).2 h)]
      norm_num
    · rw [show c s = -1 from ?_, mul_neg_one, Circle.exp_neg, hπ, inv_neg, inv_one,
        neg_neg]
      refine max_eq_left ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ hε]
      linarith
  have hcs : ∀ s, |s| < ε → c s = s / ε := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    rw [show c s = max (-1) (min 1 (s / ε)) from rfl, min_eq_right ((div_le_one hε).2 h2.le),
      max_eq_right]
    rw [le_div_iff₀ hε]
    linarith
  let a : Circle → ℝ := fun u => Complex.arg ((-u : Circle) : ℂ)
  have ha : ∀ u : Circle, u ≠ 1 → ContinuousAt a u := fun u hu => by
    have h : ((-u : Circle) : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hu ?_, Circle.coe_ne_zero _⟩
      rw [← neg_neg u, ← hexp u, h, hπ, neg_neg]
    exact (Complex.continuousAt_arg h).comp (f := fun u : Circle => ((-u : Circle) : ℂ))
      (by fun_prop)
  have ha1 : ∀ᶠ u in 𝓝 (1 : Circle), ε ≤ |a u| := by
    have h : ∀ᶠ u : Circle in 𝓝 1, (u : ℂ).re > 0 :=
      (by fun_prop : Continuous fun u : Circle => (u : ℂ).re).continuousAt.eventually
        (lt_mem_nhds (by simp))
    filter_upwards [h] with u hu
    by_contra hlt
    obtain ⟨h0, h1⟩ := abs_lt.1 (not_le.1 hlt)
    have h2 := Real.cos_pos_of_mem_Ioo (x := a u)
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have h3 := congrArg (fun z : Circle => (z : ℂ).re) (hexp u)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h3
    have h4 : ((-u : Circle) : ℂ).re = -(u : ℂ).re := by simp
    rw [h4] at h3
    linarith
  have ha0 : a (-1) = 0 := by simp [a]
  have hr : Continuous fun u => -Circle.exp (π * c (a u)) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases eq_or_ne u 1 with rfl | hu
    · exact continuousAt_const.congr (ha1.mono fun u hu => (hc1 _ hu).symm)
    · exact (Circle.exp.continuous.continuousAt.comp
        (continuousAt_const.mul (hc.continuousAt.comp (ha u hu)))).neg
  let r : C(Circle, Circle) := ⟨_, hr⟩
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  have hsmall : ∀ᶠ u in 𝓝 (-1 : Circle), |a u| < ε :=
    (ha (-1) hne).abs.eventually (gt_mem_nhds (by simpa only [ha0, abs_zero]))
  have him : ∀ᶠ u : Circle in 𝓝 (-1), ∀ s : ℝ, s * (u : ℂ).im < 0 → s * (r u : ℂ).im < 0 := by
    filter_upwards [hsmall] with u hu s hs
    have h1 : (u : ℂ).im = -Real.sin (a u) := by
      rw [← hI, show Circle.exp (a u) = -u from hexp u, neg_neg]
    have h2 : (r u : ℂ).im = -Real.sin (π * (a u / ε)) := by
      rw [← hI, ← hcs _ hu]
      rfl
    rw [h1] at hs
    rw [h2]
    obtain ⟨h3, h4⟩ := abs_lt.1 hu
    have hπ3 := Real.pi_gt_three
    rcases lt_trichotomy (a u) 0 with h | h | h
    · have h5 := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith)
      have h6 : Real.sin (π * (a u / ε)) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
        (mul_neg_of_pos_of_neg Real.pi_pos (div_neg_of_neg_of_pos h hε)) (by
          have : -1 < a u / ε := by rwa [lt_div_iff₀ hε, neg_one_mul]
          nlinarith)
      nlinarith
    · simp [h] at hs
    · have h5 := Real.sin_pos_of_pos_of_lt_pi h (by linarith)
      have h6 : 0 < Real.sin (π * (a u / ε)) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (div_pos h hε)) (by
          have : a u / ε < 1 := (div_lt_one hε).2 h4
          nlinarith)
      nlinarith
  have hroot : ∀ u, r u = -1 ↔ u = -1 := fun u => by
    constructor
    · intro h
      have h1 : Circle.exp (π * c (a u)) = 1 := neg_injective h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
      have hcb : |c (a u)| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have h2 : c (a u) = m * 2 := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
      have h3 : |a u| < ε := by
        by_contra h3
        rw [show r u = 1 from hc1 _ (not_lt.1 h3)] at h
        exact hne h.symm
      have hm0 : m = 0 := by
        by_contra hm0
        have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        rw [h2, abs_mul, abs_two] at hcb
        linarith
      rw [hm0, Int.cast_zero, zero_mul, hcs _ h3, div_eq_zero_iff, or_iff_left hε.ne'] at h2
      rw [← neg_neg u, ← hexp u, show Complex.arg _ = 0 from h2, Circle.exp_zero]
    · rintro rfl
      show -Circle.exp (π * c (a (-1))) = -1
      rw [ha0, hcs 0 (by simpa), zero_div, mul_zero, Circle.exp_zero]
  refine ⟨r, ?_, hroot, fun u hu => hc1 _ (not_lt.1 fun h => hu (hεO u h)), him⟩
  have hcross : ∀ t, Circle.exp t = -1 → ∀ᶠ u in 𝓝 t, ∀ s : ℝ,
      s * (Circle.exp u : ℂ).im < 0 → s * (r (Circle.exp u) : ℂ).im < 0 := fun t ht =>
    (Circle.exp.continuous.tendsto t).eventually (ht ▸ him)
  have hsin : ∀ t, Circle.exp t = -1 → ∀ u, (Circle.exp u : ℂ).im = -Real.sin (u - t) :=
    fun t ht u => by
    rw [← hI, ← mul_neg_one, ← ht, ← Circle.exp_add, sub_add_cancel]
  simpa using FloerAnalysis.BDC.degree_eq_sum_of_crossings (φ := r) (fun _ : Unit => (-1 : Circle))
    (injective_of_subsingleton _) (fun u => by simp [hroot]) (fun _ => 1)
    (fun _ t ht => by
      filter_upwards [(hcross t ht).filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT (show t < t + 1 by simp)] with u hu hu'
      have := Real.sin_pos_of_pos_of_lt_pi (x := u - t) (by linarith [hu'.1])
        (by linarith [hu'.2, Real.pi_gt_three])
      simpa using hu 1 (by rw [hsin t ht]; linarith))
    (fun _ t ht => by
      filter_upwards [(hcross t ht).filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsLT (show t - 1 < t by simp)] with u hu hu'
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := u - t) (by linarith [hu'.2])
        (by linarith [hu'.1, Real.pi_gt_three])
      simpa using hu (-1) (by rw [hsin t ht]; linarith))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **Concentrated dual maps.**  A circle on a compact Riemann surface has a map to the circle which
is `-1` on the circle only, one on a given closed set that misses the circle, has along embedded
circles that cross it transversally the intersection number as its degree, and whose imaginary part
changes from positive to negative where a curve crosses the circle positively. -/
theorem exists_dualMap {γ : Circle → S} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    {K : Set S} (hK : IsClosed K) (hd : Disjoint (range γ) K) :
    ∃ w : C(S, Circle), (∀ x, w x = -1 ↔ x ∈ range γ) ∧ (∀ x ∈ K, w x = 1) ∧
      IsDualClass γ (cls w) ∧ ∀ δ : C(Circle, S),
        (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) → γ 1 = δ 1 →
          0 < (conj (velocity γ 1) * velocity δ 1).im →
            ∀ᶠ s in 𝓝[≠] (0 : ℝ), s * (w (δ (Circle.exp s)) : ℂ).im < 0 := by
  obtain ⟨v, hv, -, hloc, hdeg⟩ := GenusDetection.exists_dualMaps (c := fun _ : Fin 1 => γ)
    (fun _ => hγ) Subsingleton.pairwise
  obtain ⟨r, hr, hr1, hrO, hrI⟩ := exists_squeeze (O := (v 0 '' K)ᶜ)
    ((hK.isCompact.image (v 0).continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, hx, h⟩ => disjoint_left.1 hd ((hv 0 x).1 h) hx)
  refine ⟨r.comp (v 0), fun x => (hr1 _).trans (hv 0 x),
    fun x hx => hrO _ (not_not.2 (mem_image_of_mem _ hx)), fun δ hδ htr => ?_,
    fun δ hδ h1 hpos => ?_⟩
  · have hfγ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
      Subsingleton.pairwise
    have hfδ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
      Subsingleton.pairwise
    have hfin : {p : Circle × Circle | γ p.1 = δ p.2}.Finite :=
      finite_crossings hfγ hfδ (fun _ _ s t e h0 => htr s t e (by simp [crossingSign, h0])) 0 0
    have hP : ∀ z, δ z ∈ range γ ↔ z ∈ (hfin.image Prod.snd).toFinset := fun z => by
      simp only [Set.Finite.mem_toFinset, mem_image, mem_range]
      exact ⟨fun ⟨s, hs⟩ => ⟨(s, z), hs, rfl⟩, fun ⟨p, hp, e⟩ => ⟨p.1, e ▸ hp⟩⟩
    have hσ : ∀ z ∈ (hfin.image Prod.snd).toFinset, γ (invFun γ (δ z)) = δ z := fun z hz =>
      invFun_eq ((hP z).2 hz)
    have hne : ∀ z ∈ (hfin.image Prod.snd).toFinset,
        (conj (velocity γ (invFun γ (δ z))) * velocity δ z).im ≠ 0 := fun z hz h0 =>
      htr _ _ (hσ z hz) (by simp [crossingSign, h0])
    rw [degree_cls, ContinuousMap.comp_assoc, Circle.degree_comp, hr, one_mul,
      hdeg 0 (circleMap hδ) ((hδ.comp_circleExp (by simp)).1.of_le (by simp)) _ _ hP
        fun z hz => ⟨hσ z hz, hne z hz⟩, algebraicIntersection,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_nbij' (fun z => (invFun γ (δ z), z)) Prod.snd
      (fun z hz => by simpa using hσ z hz) (fun p hp => (hP _).1 ⟨p.1, by simpa using hp⟩)
      (fun _ _ => rfl) (fun p hp => Prod.ext (hγ.isEmbedding.injective ?_) rfl) fun z hz => ?_
    · exact (hσ p.2 ((hP _).1 ⟨p.1, by simpa using hp⟩)).trans (by simpa using hp : γ p.1 = _).symm
    · rw [lineSign_eq]
      change ((if 0 < (conj (velocity γ (invFun γ (δ z))) * velocity δ z).im then 1 else -1 : ℤˣ) :
        ℤ) = SignType.sign (conj (velocity γ (invFun γ (δ z))) * velocity δ z).im
      rcases lt_or_gt_of_ne (hne z hz) with h | h
      · rw [if_neg h.not_gt, sign_neg h]
        rfl
      · rw [if_pos h, sign_pos h]
        rfl
  · have h2 := hloc 0 δ hδ 1 1 h1 hpos.ne' 0 Circle.exp_zero
    have h3 : Tendsto (fun s : ℝ => v 0 (δ (Circle.exp s))) (𝓝 0) (𝓝 (-1)) := by
      have h4 : Continuous fun s : ℝ => v 0 (δ (Circle.exp s)) := by fun_prop
      have h5 := h4.tendsto 0
      rwa [Circle.exp_zero, ← h1, (hv 0 (γ 1)).2 (mem_range_self 1)] at h5
    filter_upwards [h2, (h3.eventually hrI).filter_mono nhdsWithin_le_nhds] with s hs hs'
    refine hs' s ?_
    rw [lineSign_eq, if_pos hpos] at hs
    simpa using hs

end FloerTheory.CobordismDegree

end
