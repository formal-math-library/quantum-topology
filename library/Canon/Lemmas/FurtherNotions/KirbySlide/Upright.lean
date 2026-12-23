/-
Upright bands over curves in a thick region of the plane.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideDisc
import Canon.Lemmas.FurtherNotions.KirbySlide.ThickChart
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.PlanarAnnuli

/-!
# Upright bands over plane curves

In the product of a plane region with an interval, a closed curve of the region is the core of an
upright band, the product of the curve with a smaller interval.  Isotopies of the curve carry the
band along, and the flat band between two concentric circles may be turned upright.

## Main results

* `FurtherNotions.KirbySlide.isIsotopicIn_prod_Icc`: isotopies of upright bands.
* `FurtherNotions.KirbySlide.isIsotopicIn_ring_sphere`: a flat round ring is turned upright.
* `FurtherNotions.KirbySlide.isIsotopicIn_sphere`: upright bands over concentric circles.
-/

open Set Function TopologicalSpace Skein Skein.CircleBand Skein.PlanarAnnuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

/-- A bounded smooth function that is the identity near `[-1, 1]`. -/
theorem exists_contDiff_retract {R : ℝ} (hR : 1 < R) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, |κ t| < R) ∧
      ∀ t, |t| ≤ 1 → ∀ᶠ x in nhds t, κ x = x := by
  let f : ContDiffBump (0 : ℝ) := ⟨(1 + R) / 2, R, by linarith, by linarith⟩
  refine ⟨fun t => f t * t, f.contDiff.mul contDiff_id, fun t => ?_, fun t ht => ?_⟩
  · change |f t * t| < R
    by_cases h : |t| < R
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg t) f.le_one).trans_lt h
    · rw [f.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 h), zero_mul, abs_zero]
      linarith
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |t| < (1 + R) / 2 by linarith)] with x hx
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show |x| < _ from hx).le), one_mul]

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a map of the plane is injective when the partial derivatives are linearly
independent. -/
theorem injective_fderiv_of_hasDerivAt {f : ℝ × ℝ → F} {s t : ℝ} {v w : F}
    (hf : DifferentiableAt ℝ f (s, t)) (hv : HasDerivAt (fun x => f (x, t)) v s)
    (hw : HasDerivAt (fun x => f (s, x)) w t) (h : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0) :
    Injective (fderiv ℝ f (s, t)) := by
  have h1 : fderiv ℝ f (s, t) (1, 0) = v := (hf.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).unique hv
  have h2 : fderiv ℝ f (s, t) (0, 1) = w := (hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique hw
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have e : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul, h1, h2] at hx
  exact Prod.ext (h _ _ hx).1 (h _ _ hx).2

/-- A smooth family of embedded annuli in an open subset of a vector space is an isotopy. -/
theorem isIsotopicIn_image {O : Opens F} {G : ℝ → ℝ × ℝ → F} {R : ℝ} (hR : 1 < R)
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 p.2) (hp : ∀ u s t, G u (s + 1, t) = G u (s, t))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → Injective (fderiv ℝ (G u) (s, t)))
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → G u (s, t) = G u (s', t') →
      t = t' ∧ ∃ k : ℤ, s' = s + k)
    (hO : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| < R → G u (s, t) ∈ O) :
    IsIsotopicIn O (G 0 '' (univ ×ˢ Icc (-1) 1)) (G 1 '' (univ ×ˢ Icc (-1) 1)) := by
  obtain ⟨κ, hκ, hκR, hκid⟩ := exists_contDiff_retract hR
  let A : ℝ → Fin 1 → ℝ × ℝ → F := fun u _ q => G (Real.smoothTransition u) (q.1, κ q.2)
  have hτ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => A p.1 i p.2 := fun i =>
    hG.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (hκ.comp (contDiff_snd.comp contDiff_snd))))
  have hid : ∀ {t}, |t| ≤ 1 → κ t = t := fun {t} ht => (hκid t ht).self_of_nhds
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, F) (A u) := fun u _ => by
    refine isBandFamily_iff_fderiv.2 ⟨fun i => (hA i).comp (contDiff_const.prodMk contDiff_id),
      fun i s t => hp _ _ _, fun i s t ht => ?_, fun i j s t s' t' ht ht' e => ?_⟩
    · have he : A u i =ᶠ[nhds (s, t)] G (Real.smoothTransition u) := by
        filter_upwards [continuousAt_snd.eventually (hκid t ht)] with q hq
        exact congrArg (G _) (Prod.ext rfl hq)
      rw [he.fderiv_eq]
      exact hd _ (hτ u) s t ht
    · obtain ⟨h1, h2⟩ := hi _ (hτ u) s (κ t) s' (κ t') (by rwa [hid ht]) (by rwa [hid ht']) e
      rw [hid ht, hid ht'] at h1
      exact ⟨Subsingleton.elim i j, h1, h2⟩
  have hset : ∀ u, bandSet (A u) = G (Real.smoothTransition u) '' (univ ×ˢ Icc (-1) 1) := by
    intro u
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, congrArg (fun t => G _ (s, t)) (hid ht).symm⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨0, s, t, abs_le.2 ht, congrArg (fun t => G _ (s, t)) (hid (abs_le.2 ht))⟩
  have hmem : ∀ u i p, A u i p ∈ O := fun u i p => hO _ (hτ u) _ _ (hκR _)
  obtain ⟨K, hK⟩ := FramedLink.exists_of_forall_mem_opens (hb 0 ⟨le_rfl, zero_le_one⟩) (hmem 0)
  obtain ⟨K', hK'⟩ := FramedLink.exists_of_forall_mem_opens (hb 1 ⟨zero_le_one, le_rfl⟩) (hmem 1)
  refine ⟨K, K', (FramedLink.bandIsotopic_of_forall_mem_opens (fun i => (hA i).contMDiff) hb hmem hK
    hK').isotopic, ?_, ?_⟩
  · rw [hK, hset, Real.smoothTransition.zero]
  · rw [hK', hset, Real.smoothTransition.one]

end

variable {W : Opens ℂ} {w : ℝ}

/-- The upright band over a curve is the product of the curve with an interval. -/
theorem image_prod_Icc (hw : 0 < w) (c : ℝ → ℂ) :
    (fun q : ℝ × ℝ => (c q.1, w * q.2)) '' (univ ×ˢ Icc (-1) 1) = range c ×ˢ Icc (-w) w := by
  rw [← image_univ, show (fun q : ℝ × ℝ => (c q.1, w * q.2)) = Prod.map c (w * ·) from rfl,
    prodMap_image_prod, image_mul_left_Icc hw.le (by norm_num), mul_neg_one, mul_one]

/-- **Upright bands over plane curves.**  An isotopy of closed curves in a plane region carries the
upright bands over the curves along. -/
theorem isIsotopicIn_prod_Icc (hw : 0 < w) (hw1 : w < 1) {c : ℝ → ℝ → ℂ}
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) (hp : ∀ u s, c u (s + 1) = c u s)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (c u) s ≠ 0)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', c u s = c u s' → ∃ k : ℤ, s' = s + k)
    (hW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, c u s ∈ W) :
    IsIsotopicIn (thick W) (range (c 0) ×ˢ Icc (-w) w) (range (c 1) ×ˢ Icc (-w) w) := by
  have hcu : ∀ u, ContDiff ℝ ∞ (c u) := fun u => hc.comp (contDiff_const.prodMk contDiff_id)
  rw [← image_prod_Icc hw, ← image_prod_Icc hw]
  refine isIsotopicIn_image (G := fun u q => (c u q.1, w * q.2)) ((one_lt_inv₀ hw).2 hw1)
    ((hc.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
    (fun u s t => Prod.ext (hp u s) rfl) (fun u hu s t _ => ?_) (fun u hu s t s' t' _ _ e => ?_)
    fun u hu s t ht => mem_thick.2 ⟨hW u hu s, ?_⟩
  · refine injective_fderiv_of_hasDerivAt ((((hcu u).comp contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd)).differentiable (by simp) _)
      ((((hcu u).differentiable (by simp)) s).hasDerivAt.prodMk (hasDerivAt_const s (w * t)))
      ((hasDerivAt_const t (c u s)).prodMk ((hasDerivAt_id' t).const_mul w)) fun a b h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.snd_add, Prod.smul_snd,
      mul_zero, zero_add, mul_one, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact ⟨(smul_eq_zero.1 h1).resolve_right (hd u hu s), (mul_eq_zero.1 h2).resolve_right hw.ne'⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact ⟨mul_left_cancel₀ hw.ne' h2, hi u hu s s' h1⟩
  · rw [abs_mul, abs_of_pos hw]
    exact (mul_lt_mul_of_pos_left ht hw).trans_eq (mul_inv_cancel₀ hw.ne')

/-- A circle of the plane is parametrised by the unit circle. -/
theorem sphere_eq_range (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.sphere c ρ = range fun s => c + (ρ : ℂ) * curve s := by
  have h : (fun s => c + (ρ : ℂ) * curve s) = (fun z => c + (ρ : ℂ) * z) ∘ curve := rfl
  rw [h, range_comp, range_curve]
  ext z
  rw [mem_sphere_iff_norm]
  constructor
  · intro hz
    refine ⟨(ρ : ℂ)⁻¹ * (z - c), ?_, ?_⟩
    · show ‖(ρ : ℂ)⁻¹ * (z - c)‖ = 1
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, hz,
        inv_mul_cancel₀ hρ.ne']
    · show c + (ρ : ℂ) * ((ρ : ℂ)⁻¹ * (z - c)) = z
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel]
  · rintro ⟨y, hy, rfl⟩
    have hy : ‖y‖ = 1 := hy
    rw [add_sub_cancel_left, norm_mul, hy, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]

/-- **A round ring is turned upright.** -/
theorem isIsotopicIn_ring_sphere (hw : 0 < w) (hw1 : w < 1) {c : ℂ} {ρ₁ ρ₂ δ : ℝ} (h0 : 0 < ρ₁)
    (h12 : ρ₁ < ρ₂) (hδ : 0 < δ) (hW : ∀ z, ρ₁ - δ < ‖z - c‖ → ‖z - c‖ < ρ₂ + δ → z ∈ W) :
    IsIsotopicIn (thick W) ({z | ρ₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ₂} ×ˢ {0})
      (Metric.sphere c ((ρ₁ + ρ₂) / 2) ×ˢ Icc (-w) w) := by
  let G : ℝ → ℝ × ℝ → ℂ × ℝ := fun u q => (annulusBand c ρ₁ ρ₂ (q.1, (1 - u) * q.2), w * (u * q.2))
  have hm : 0 < ρ₂ - ρ₁ := sub_pos.2 h12
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 p.2 :=
    ((contDiff_annulusBand c ρ₁ ρ₂).comp ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)))).prodMk
      (contDiff_const.mul (contDiff_fst.mul (contDiff_snd.comp contDiff_snd)))
  have habs : ∀ {u t : ℝ}, u ∈ Icc (0 : ℝ) 1 → |(1 - u) * t| ≤ |t| := fun {u t} hu => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact mul_le_of_le_one_left (abs_nonneg t) (by linarith [hu.1])
  have hrad : ∀ {u t : ℝ}, u ∈ Icc (0 : ℝ) 1 → |t| ≤ 1 → 0 < radius ρ₁ ρ₂ ((1 - u) * t) :=
    fun {u t} hu ht => h0.trans_le (radius_mem ((habs hu).trans ht) h12.le).1
  have h := isIsotopicIn_image (O := thick W) (G := G)
    (R := min w⁻¹ (1 + 2 * min δ ρ₁ / (ρ₂ - ρ₁)))
    (lt_min ((one_lt_inv₀ hw).2 hw1) (lt_add_of_pos_right 1 (by positivity))) hG
    (fun u s t => Prod.ext (congrArg (fun z => c + _ * z) (periodic_curve s)) rfl)
    (fun u hu s t ht => ?_) (fun u hu s t s' t' ht ht' e => ?_) fun u hu s t ht => ?_
  · convert h using 1
    · rw [show G 0 = fun q => (annulusBand c ρ₁ ρ₂ q, 0) from funext fun q => by simp [G],
        ← image_annulusBand c h0 h12]
      ext ⟨z, t⟩
      simp only [mem_prod, mem_singleton_iff, mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨q, hq, hz⟩, ht⟩ => ⟨q, hq, hz, ht.symm⟩, fun ⟨q, hq, hz, ht⟩ =>
        ⟨⟨q, hq, hz⟩, ht.symm⟩⟩
    · rw [sphere_eq_range c (by linarith), ← image_prod_Icc hw]
      congr 1
      ext q <;> simp [G, annulusBand, radius]
  · have h1 : HasDerivAt (fun x => G u (x, t)) ((radius ρ₁ ρ₂ ((1 - u) * t) : ℂ) *
        (curve s * (2 * Real.pi * Complex.I)), (0 : ℝ)) s :=
      (hasDerivAt_annulusBand_fst c ρ₁ ρ₂ s ((1 - u) * t)).prodMk (hasDerivAt_const s (w * (u * t)))
    have h2 : HasDerivAt (fun x => G u (s, x))
        ((1 - u) • ((((ρ₂ - ρ₁) / 2 : ℝ) : ℂ) * curve s), w * u) t := by
      have h3 : HasDerivAt (fun x => (1 - u) * x) (1 - u) t := by
        simpa using (hasDerivAt_id' t).const_mul (1 - u)
      have h4 : HasDerivAt (fun x => w * (u * x)) (w * u) t := by
        simpa using ((hasDerivAt_id' t).const_mul u).const_mul w
      exact ((hasDerivAt_annulusBand_snd c ρ₁ ρ₂ s ((1 - u) * t)).scomp t h3).prodMk h4
    refine injective_fderiv_of_hasDerivAt ((hG.comp (contDiff_const.prodMk
      contDiff_id)).differentiable (by simp) _) h1 h2 fun a b h => ?_
    have h3 := congrArg Prod.fst h
    have h4 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, mul_zero, zero_add,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h3 h4
    have hz : curve s ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_curve]; exact one_ne_zero)
    have key : curve s * (((a * radius ρ₁ ρ₂ ((1 - u) * t) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I +
        ((b * ((1 - u) * ((ρ₂ - ρ₁) / 2)) : ℝ) : ℂ)) = 0 := by
      rw [← h3]
      simp only [Complex.real_smul]
      push_cast
      ring
    have key' := (mul_eq_zero.1 key).resolve_left hz
    have hre := congrArg Complex.re key'
    have him := congrArg Complex.im key'
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.zero_re,
      Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im] at hre him
    refine ⟨(mul_eq_zero.1 ((mul_eq_zero.1 him).resolve_right (by positivity))).resolve_right
      (hrad hu ht).ne', ?_⟩
    by_contra hb
    have h5 := (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hb)).resolve_left hw.ne'
    rw [h5] at hre
    simp [hb, hm.ne'] at hre
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    have h3 : radius ρ₁ ρ₂ ((1 - u) * t) = radius ρ₁ ρ₂ ((1 - u) * t') := by
      rw [← abs_of_pos (hrad hu ht), ← abs_of_pos (hrad hu ht'), ← norm_annulusBand_sub c,
        ← norm_annulusBand_sub c, h1]
    have h4 := mul_right_cancel₀ (by positivity : (ρ₂ - ρ₁) / 2 ≠ 0) (add_left_cancel h3)
    have h5 := mul_left_cancel₀ hw.ne' h2
    refine ⟨by linarith, ?_⟩
    have h6 : c + (radius ρ₁ ρ₂ ((1 - u) * t) : ℂ) * curve s =
        c + (radius ρ₁ ρ₂ ((1 - u) * t') : ℂ) * curve s' := h1
    rw [← h3] at h6
    exact curve_eq_imp (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hrad hu ht).ne')
      (add_left_cancel h6))
  · have h1 := ht.trans_le (min_le_left _ _)
    have h2 : |t| - 1 < 2 * min δ ρ₁ / (ρ₂ - ρ₁) := by linarith [ht.trans_le (min_le_right _ _)]
    rw [lt_div_iff₀ hm] at h2
    have h3 := abs_le.1 (habs (t := t) hu)
    have h4 := min_le_left δ ρ₁
    have h5 := min_le_right δ ρ₁
    have h6 : |t| * (ρ₂ - ρ₁) < ρ₂ - ρ₁ + 2 * min δ ρ₁ := by linarith
    have h7 : ρ₁ - min δ ρ₁ < radius ρ₁ ρ₂ ((1 - u) * t) := by
      rw [radius]
      nlinarith [mul_le_mul_of_nonneg_right h3.1 hm.le]
    have h8 : radius ρ₁ ρ₂ ((1 - u) * t) < ρ₂ + min δ ρ₁ := by
      rw [radius]
      nlinarith [mul_le_mul_of_nonneg_right h3.2 hm.le]
    have h9 : ‖annulusBand c ρ₁ ρ₂ (s, (1 - u) * t) - c‖ = radius ρ₁ ρ₂ ((1 - u) * t) := by
      rw [norm_annulusBand_sub, abs_of_pos (by linarith)]
    refine mem_thick.2 ⟨hW _ (by rw [h9]; linarith) (by rw [h9]; linarith), ?_⟩
    show |w * (u * t)| < 1
    rw [abs_mul, abs_of_pos hw, abs_mul, abs_of_nonneg hu.1]
    calc w * (u * |t|) ≤ w * |t| := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg t) hu.2) hw.le
      _ < w * w⁻¹ := mul_lt_mul_of_pos_left h1 hw
      _ = 1 := mul_inv_cancel₀ hw.ne'

/-- Upright bands over concentric circles are isotopic. -/
theorem isIsotopicIn_sphere (hw : 0 < w) (hw1 : w < 1) {c : ℂ} {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀)
    (h₁ : 0 < ρ₁) (hW : ∀ z, ‖z - c‖ ∈ uIcc ρ₀ ρ₁ → z ∈ W) :
    IsIsotopicIn (thick W) (Metric.sphere c ρ₀ ×ˢ Icc (-w) w)
      (Metric.sphere c ρ₁ ×ˢ Icc (-w) w) := by
  have hmem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → (1 - u) * ρ₀ + u * ρ₁ ∈ uIcc ρ₀ ρ₁ := fun {u} hu => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, rfl⟩
  have hpos : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 0 < (1 - u) * ρ₀ + u * ρ₁ := fun {u} hu =>
    (lt_min h₀ h₁).trans_le (hmem hu).1
  have h := isIsotopicIn_prod_Icc (W := W) hw hw1
    (c := fun u s => c + (((1 - u) * ρ₀ + u * ρ₁ : ℝ) : ℂ) * curve s)
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
      contDiff_const).add (contDiff_fst.mul contDiff_const))).mul
      (contDiff_curve.comp contDiff_snd))) (fun u s => by simp only [periodic_curve s])
    (fun u hu s => ?_) (fun u hu s s' e => ?_) fun u hu s => hW _ ?_
  · rw [sphere_eq_range c h₀, sphere_eq_range c h₁]
    convert h using 5 <;> simp
  · rw [(((hasDerivAt_curve s).const_mul _).const_add c).deriv]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos hu).ne') (mul_ne_zero
      (norm_ne_zero_iff.1 (by rw [norm_curve]; exact one_ne_zero)) ?_)
    simp [Real.pi_ne_zero]
  · exact curve_eq_imp (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos hu).ne')
      (add_left_cancel e))
  · rw [add_sub_cancel_left, norm_mul, norm_curve, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hpos hu).le]
    exact hmem hu

end FurtherNotions.KirbySlide

end
