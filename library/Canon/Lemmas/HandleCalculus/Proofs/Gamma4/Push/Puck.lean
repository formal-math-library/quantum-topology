/-
Any two pucks mark the puck ball alike.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Model
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation

/-!
# Pucks are equivalent

A puck moves every level into a level and keeps rays, increasing along each of them. Averaging
two pucks level by level keeps these properties, so any two pucks give the same class of markings.

## Main results

* `HandleCalculus.Gamma4.IsPuck.markingEquiv`
* `HandleCalculus.Gamma4.IsPuck.isPositive`, `HandleCalculus.Gamma4.Cut.isPositive_map`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace HandleCalculus.Gamma4

/-- The plane part of a map is radial, increasing at positive speed on every ray and onto it. -/
structure IsRadial (A : ℂ × ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ A
  exists_eq : ∀ p, ∃ r : ℝ, 0 < r ∧ A p = r • p.1
  ray : ∀ (x : ℂ) (u : ℝ), x ≠ 0 → ∀ s : ℝ, ∃ a : ℝ, 0 < a ∧
    fderiv ℝ A (s • x, u) (x, 0) = a • x
  surj : ∀ (x : ℂ) (u c : ℝ), x ≠ 0 → ∃ s : ℝ, A (s • x, u) = c • x

/-- The differential of a diffeomorphism of space is injective. -/
theorem injective_fderiv (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) :
    Injective (fderiv ℝ φ p) := by
  have h := fderiv_comp p (φ.symm.contDiff.differentiable (by simp) (φ p))
    (φ.contDiff.differentiable (by simp) p)
  rw [show (φ.symm ∘ φ : ℂ × ℝ → ℂ × ℝ) = id from funext φ.symm_apply_apply, fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ φ.symm (φ p)) fun v =>
    (DFunLike.congr_fun h v).symm

/-- The coordinate along a ray. -/
theorem inner_smul_self_div {x : ℂ} (hx : x ≠ 0) (a : ℝ) : ⟪x, a • x⟫ / ‖x‖ ^ 2 = a := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))

/-- The velocity of the coordinate along a ray. -/
theorem hasDerivAt_rayCoord {A : ℂ × ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (x : ℂ) (u s : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪x, A (s • x, u)⟫ / ‖x‖ ^ 2)
      (⟪x, fderiv ℝ A (s • x, u) (x, 0)⟫ / ‖x‖ ^ 2) s ∧
    HasDerivAt (fun s : ℝ => A (s • x, u)) (fderiv ℝ A (s • x, u) (x, 0)) s := by
  have hγ : HasDerivAt (fun s : ℝ => (s • x, u)) (x, 0) s :=
    (by simpa using (hasDerivAt_id s).smul_const x :
      HasDerivAt (fun s : ℝ => s • x) x s).prodMk (hasDerivAt_const s u)
  have h := (hA.differentiable (by simp) (s • x, u)).hasFDerivAt.comp_hasDerivAt s hγ
  refine ⟨?_, h⟩
  simpa using ((hasDerivAt_const s x).inner ℝ h).div_const (‖x‖ ^ 2)

/-- The plane part of a puck is radial. -/
theorem IsPuck.isRadial {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsPuck G) :
    IsRadial fun p => (G p).1 := by
  obtain ⟨hz, hr, -⟩ := hG
  have hA : ContDiff ℝ ∞ fun p => (G p).1 := contDiff_fst.comp G.contDiff
  refine ⟨hA, hr, fun x u hx s => ?_, fun x u c hx => ?_⟩
  · set γ : ℝ → ℂ × ℝ := fun s => (s • x, u)
    set f : ℝ → ℝ := fun s => ⟪x, (G (γ s)).1⟫ / ‖x‖ ^ 2
    have hf : ∀ s, (G (γ s)).1 = f s • x := fun s => by
      obtain ⟨r, -, e⟩ := hr (γ s)
      simp only [f]
      rw [e, show r • (γ s).1 = (r * s) • x from smul_smul r s x, inner_smul_self_div hx]
    have hd : ∀ s, HasDerivAt f (⟪x, (fderiv ℝ (fun p => (G p).1) (γ s)) (x, 0)⟫ / ‖x‖ ^ 2) s ∧
        HasDerivAt (fun s => (G (γ s)).1) ((fderiv ℝ (fun p => (G p).1) (γ s)) (x, 0)) s :=
      hasDerivAt_rayCoord hA x u
    have hinj : Injective f := fun a b e => by
      have h : G (γ a) = G (γ b) := Prod.ext (by rw [hf, hf, e]) (by rw [hz, hz])
      exact smul_left_injective ℝ hx (congrArg Prod.fst (G.injective h))
    have hmono : StrictMono f := by
      refine (Continuous.strictMono_of_inj
        (continuous_iff_continuousAt.2 fun s => (hd s).1.continuousAt) hinj).resolve_right
        fun hanti => ?_
      obtain ⟨r, hr0, e⟩ := hr (γ 1)
      obtain ⟨r', hr0', e'⟩ := hr (γ 0)
      have h1 : f 1 = r := by
        simp only [f]
        rw [e, show r • (γ 1).1 = r • x by simp [γ], inner_smul_self_div hx]
      have h0 : f 0 = 0 := by
        simp only [f]
        rw [e']
        simp [γ]
      linarith [hanti (show (0 : ℝ) < 1 by norm_num)]
    obtain ⟨h1, h2⟩ := hd s
    set a := ⟪x, (fderiv ℝ (fun p => (G p).1) (γ s)) (x, 0)⟫ / ‖x‖ ^ 2
    have he : (fderiv ℝ (fun p => (G p).1) (γ s)) (x, 0) = a • x := by
      have h3 := h1.smul_const x
      rw [← funext hf] at h3
      exact h2.unique h3
    refine ⟨a, lt_of_le_of_ne (h1.deriv ▸ hmono.monotone.deriv_nonneg) fun h => ?_, he⟩
    have hsnd : HasFDerivAt (fun p => (G p).2)
        ((3 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ) (γ s) := by
      rw [funext hz]
      exact (hasFDerivAt_snd.const_mul (3 / 2 : ℝ)).const_add (-5 / 2)
    have hG' : fderiv ℝ G (γ s) (x, 0) = 0 := by
      rw [((hA.differentiable (by simp) (γ s)).hasFDerivAt.prodMk hsnd).fderiv]
      simp [he, ← h]
    exact hx (congrArg Prod.fst (injective_fderiv G (γ s) (hG'.trans (map_zero _).symm)))
  · obtain ⟨q, hq⟩ := G.surjective (c • x, -5 / 2 + 3 / 2 * u)
    obtain ⟨r, hr0, e⟩ := hr q
    have h2 : q.2 = u := by
      have h : (G q).2 = -5 / 2 + 3 / 2 * u := congrArg Prod.snd hq
      rw [hz] at h
      linarith
    have h1 : r • q.1 = c • x := e.symm.trans (congrArg Prod.fst hq)
    refine ⟨c / r, ?_⟩
    have hq1 : (c / r) • x = q.1 := by
      rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hr0.ne']
    rw [hq1, ← h2]
    exact congrArg Prod.fst hq

/-- Two vectors of the plane spanning no area are dependent. -/
theorem eq_smul_of_area_eq_zero {x v : ℂ} (hx : x ≠ 0) (h : x.re * v.im - x.im * v.re = 0) :
    v = ((x.re * v.re + x.im * v.im) / Complex.normSq x) • x := by
  have h0 : x.re * x.re + x.im * x.im ≠ 0 := fun e =>
    Complex.normSq_pos.2 hx |>.ne' (by rw [Complex.normSq_apply, e])
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re, smul_eq_mul, Complex.normSq_apply, div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination (-x.im) * h
  · rw [Complex.smul_im, smul_eq_mul, Complex.normSq_apply, div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination x.re * h

namespace IsRadial

variable {A A' : ℂ × ℝ → ℂ}

/-- Averages of radial maps are radial. -/
theorem combine (hA : IsRadial A) (hA' : IsRadial A') {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsRadial fun p => (1 - t) • A p + t • A' p := by
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := fun {a b} ha hb => by
    rcases h0.lt_or_eq with h | rfl
    · linarith [mul_nonneg (sub_nonneg.2 h1) ha.le, mul_pos h hb]
    · simpa using ha
  refine ⟨(hA.contDiff.const_smul _).add (hA'.contDiff.const_smul _), fun p => ?_,
    fun x u hx s => ?_, fun x u c hx => ?_⟩
  · obtain ⟨r, hr, e⟩ := hA.exists_eq p
    obtain ⟨r', hr', e'⟩ := hA'.exists_eq p
    exact ⟨_, hpos hr hr', by simp only [e, e', smul_smul, add_smul]⟩
  · obtain ⟨a, ha, e⟩ := hA.ray x u hx s
    obtain ⟨b, hb, e'⟩ := hA'.ray x u hx s
    refine ⟨_, hpos ha hb, ?_⟩
    have hd : HasFDerivAt (fun p => (1 - t) • A p + t • A' p)
        ((1 - t) • fderiv ℝ A (s • x, u) + t • fderiv ℝ A' (s • x, u)) (s • x, u) :=
      ((hA.contDiff.differentiable (by simp) _).hasFDerivAt.const_smul (1 - t)).add
        ((hA'.contDiff.differentiable (by simp) _).hasFDerivAt.const_smul t)
    rw [hd.fderiv, add_apply, smul_apply, smul_apply,
      e, e', smul_smul, smul_smul, add_smul]
  · set f : (ℂ × ℝ → ℂ) → ℝ → ℝ := fun F s => ⟪x, F (s • x, u)⟫ / ‖x‖ ^ 2
    have hf : ∀ {F : ℂ × ℝ → ℂ}, IsRadial F → (Continuous (f F)) ∧
        (∀ s, F (s • x, u) = f F s • x) ∧ Monotone (f F) := fun {F} hF => by
      have hc : ∀ s, HasDerivAt (f F) (⟪x, fderiv ℝ F (s • x, u) (x, 0)⟫ / ‖x‖ ^ 2) s :=
        fun s => (hasDerivAt_rayCoord hF.contDiff x u s).1
      refine ⟨continuous_iff_continuousAt.2 fun s => (hc s).continuousAt, fun s => ?_,
        monotone_of_deriv_nonneg (fun s => (hc s).differentiableAt) fun s => ?_⟩
      · obtain ⟨r, -, e⟩ := hF.exists_eq (s • x, u)
        simp only [f]
        rw [e, smul_smul, inner_smul_self_div hx]
      · obtain ⟨a, ha, e⟩ := hF.ray x u hx s
        rw [(hc s).deriv, e, inner_smul_self_div hx]
        exact ha.le
    obtain ⟨c1, e1, m1⟩ := hf hA
    obtain ⟨c2, e2, m2⟩ := hf hA'
    have hval : ∀ {F : ℂ × ℝ → ℂ}, IsRadial F → ∀ d, ∃ s, f F s = d := fun {F} hF d => by
      obtain ⟨s, e⟩ := hF.surj x u d hx
      exact ⟨s, by simp only [f, e, inner_smul_self_div hx]⟩
    obtain ⟨a, ha⟩ := hval hA c
    obtain ⟨b, hb⟩ := hval hA' c
    have hmix : ∀ s, (1 - t) • A (s • x, u) + t • A' (s • x, u) =
        ((1 - t) * f A s + t * f A' s) • x := fun s => by
      rw [e1 s, e2 s, smul_smul, smul_smul, add_smul]
    have hlo : (1 - t) * f A (min a b) + t * f A' (min a b) ≤ c := by
      nlinarith [(m1 (min_le_left a b)).trans ha.le, (m2 (min_le_right a b)).trans hb.le]
    have hhi : c ≤ (1 - t) * f A (max a b) + t * f A' (max a b) := by
      nlinarith [ha.ge.trans (m1 (le_max_left a b)), hb.ge.trans (m2 (le_max_right a b))]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc
      (min_le_max : min a b ≤ max a b)
      ((continuous_const.mul c1).add (continuous_const.mul c2)).continuousOn ⟨hlo, hhi⟩
    exact ⟨s, by rw [hmix]; exact congrArg (· • x) hs⟩

/-- With the height of a puck a radial map is bijective. -/
theorem bijective (hA : IsRadial A) :
    Bijective fun p : ℂ × ℝ => (A p, -5 / 2 + 3 / 2 * p.2) := by
  constructor
  · rintro ⟨x, u⟩ ⟨y, w⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : u = w := by linarith [show -5 / 2 + 3 / 2 * u = -5 / 2 + 3 / 2 * w from e2]
    obtain ⟨r, hr, er⟩ := hA.exists_eq (x, u)
    obtain ⟨r', hr', er'⟩ := hA.exists_eq (y, u)
    have hxy : r • x = r' • y := by rw [← er, ← er']; exact e1
    have hy : y = (r'⁻¹ * r) • x := by rw [mul_smul, hxy, inv_smul_smul₀ hr'.ne']
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hy, smul_zero]
    set g : ℝ → ℝ := fun s => ⟪x, A (s • x, u)⟫ / ‖x‖ ^ 2
    have hg : StrictMono g := strictMono_of_deriv_pos fun s => by
      obtain ⟨a, ha, ea⟩ := hA.ray x u hx s
      have h : HasDerivAt g _ s := (hasDerivAt_rayCoord hA.contDiff x u s).1
      rw [h.deriv, ea, inner_smul_self_div hx]
      exact ha
    have h1 : g 1 = g (r'⁻¹ * r) := by simp only [g, one_smul, ← hy, e1]
    rw [hy, ← hg.injective h1, one_smul]
  · rintro ⟨y, z⟩
    set u : ℝ := 2 / 3 * (z + 5 / 2)
    have hu : -5 / 2 + 3 / 2 * u = z := by simp only [u]; ring
    rcases eq_or_ne y 0 with rfl | hy
    · obtain ⟨r, -, e⟩ := hA.exists_eq (0, u)
      exact ⟨(0, u), Prod.ext (by simpa using e) hu⟩
    · obtain ⟨s, hs⟩ := hA.surj y u 1 hy
      exact ⟨(s • y, u), Prod.ext (hs.trans (one_smul ℝ y)) hu⟩

/-- With the height of a puck a radial map has an injective differential. -/
theorem injective_fderiv (hA : IsRadial A) (p : ℂ × ℝ) :
    Injective (fderiv ℝ (fun p : ℂ × ℝ => (A p, -5 / 2 + 3 / 2 * p.2)) p) := by
  have hh : HasFDerivAt (fun q : ℂ × ℝ => -5 / 2 + 3 / 2 * q.2)
      ((3 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    (hasFDerivAt_snd.const_mul (3 / 2 : ℝ)).const_add (-5 / 2)
  rw [((hA.contDiff.differentiable (by simp) p).hasFDerivAt.prodMk hh).fderiv]
  refine (injective_iff_map_eq_zero _).2 fun ⟨v, w⟩ hv => ?_
  obtain ⟨hv1, hv2⟩ := Prod.mk_eq_zero.1 hv
  obtain rfl : w = 0 := by simpa using hv2
  by_contra hne
  have hv0 : v ≠ 0 := fun h => hne (by rw [h]; rfl)
  obtain ⟨x, u⟩ := p
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨a, ha, e⟩ := hA.ray v u hv0 0
    rw [zero_smul] at e
    exact hv0 (((smul_eq_zero.1 (e.symm.trans hv1)).resolve_left ha.ne'))
  -- the area spanned with the base point has a fixed factor
  obtain ⟨r, hr, er⟩ := hA.exists_eq (x, u)
  have hγ : HasDerivAt (fun τ : ℝ => (x + τ • v, u)) (v, 0) 0 :=
    ((by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x :
      HasDerivAt (fun τ : ℝ => x + τ • v) v 0)).prodMk (hasDerivAt_const 0 u)
  have hγA : HasDerivAt (fun τ : ℝ => A (x + τ • v, u)) 0 0 := by
    have h := (hA.contDiff.differentiable (by simp) (x + (0 : ℝ) • v, u)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) hγ
    rw [zero_smul, add_zero] at h
    rw [show fderiv ℝ A (x, u) (v, 0) = 0 from hv1] at h
    exact h
  have hy : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
  have hre' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγA
  have him' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγA
  have hω := (hre.mul him').sub (him.mul hre')
  have hzero : (fun τ : ℝ => (x + τ • v).re * (A (x + τ • v, u)).im -
      (x + τ • v).im * (A (x + τ • v, u)).re) = fun _ => 0 := funext fun τ => by
    obtain ⟨c, -, e⟩ := hA.exists_eq (x + τ • v, u)
    rw [e]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hω' : HasDerivAt (fun τ : ℝ => (x + τ • v).re * (A (x + τ • v, u)).im -
      (x + τ • v).im * (A (x + τ • v, u)).re) _ 0 := hω
  rw [hzero] at hω'
  have h0 := hω'.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp [er] at h0
  have harea : x.re * v.im - x.im * v.re = 0 := by
    have : r * (x.re * v.im - x.im * v.re) = 0 := by linear_combination -h0
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  set l := (x.re * v.re + x.im * v.im) / Complex.normSq x
  have hl : v = l • x := eq_smul_of_area_eq_zero hx harea
  obtain ⟨a, ha, e⟩ := hA.ray x u hx 1
  rw [one_smul] at e
  have h1 : fderiv ℝ A (x, u) (v, 0) = (l * a) • x := by
    rw [hl, mul_smul, ← e, ← map_smul]
    simp
  have h2 : (l * a) • x = 0 := h1.symm.trans hv1
  have h3 := (smul_eq_zero.1 h2).resolve_right hx
  exact hv0 (by rw [hl, (mul_eq_zero.1 h3).resolve_right ha.ne', zero_smul])

end IsRadial

/-- **Any two pucks mark the puck ball alike.** -/
theorem IsPuck.markingEquiv {G G' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsPuck G) (hG' : IsPuck G') :
    MarkingEquiv G G' := by
  set σ := Real.smoothTransition
  have hR : ∀ t, IsRadial fun p => (1 - σ t) • (G p).1 + σ t • (G' p).1 := fun t =>
    hG.isRadial.combine hG'.isRadial (Real.smoothTransition.nonneg t)
      (Real.smoothTransition.le_one t)
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_isDiffeoPath
    (f := fun t p => ((1 - σ t) • (G p).1 + σ t • (G' p).1, -5 / 2 + 3 / 2 * p.2))
    ((((contDiff_const.sub hσ).smul (contDiff_fst.comp (G.contDiff.comp contDiff_snd))).add
      (hσ.smul (contDiff_fst.comp (G'.contDiff.comp contDiff_snd)))).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
    (fun t => (hR t).bijective) fun t p => (hR t).injective_fderiv p
  obtain ⟨hz, hr, hGi⟩ := hG
  obtain ⟨hz', hr', hGi'⟩ := hG'
  have hmem : ∀ {F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, F '' unitBall = puckBall → ∀ p,
      (p ∈ unitBall ↔ F p ∈ puckBall) := fun {F} hF p => by
    rw [← hF]
    exact F.injective.mem_set_image.symm
  have himg : ∀ t, Φ t '' unitBall = puckBall := fun t => by
    have key : ∀ p, (p ∈ unitBall ↔ Φ t p ∈ puckBall) := fun p => by
      obtain ⟨r, hr0, e⟩ := hr p
      obtain ⟨r', hr0', e'⟩ := hr' p
      have a := hmem hGi p
      have b := hmem hGi' p
      simp only [puckBall, mem_ofPred_eq, hz, hz', e, e', norm_smul,
        Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hr0'.le] at a b
      have hs0 : 0 ≤ σ t := Real.smoothTransition.nonneg t
      have hs1 : σ t ≤ 1 := Real.smoothTransition.le_one t
      rw [hΦa]
      simp only [puckBall, mem_ofPred_eq, e, e', smul_smul, ← add_smul, norm_smul,
        Real.norm_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hs1) hr0.le)
          (mul_nonneg hs0 hr0'.le))]
      refine ⟨fun hp => ⟨(a.1 hp).1, ?_⟩, fun hp => ?_⟩
      · rcases le_total r r' with h | h
        · refine le_trans ?_ (b.1 hp).2
          gcongr
          nlinarith
        · refine le_trans ?_ (a.1 hp).2
          gcongr
          nlinarith
      · rcases le_total r r' with h | h
        · refine a.2 ⟨hp.1, le_trans ?_ hp.2⟩
          gcongr
          nlinarith
        · refine b.2 ⟨hp.1, le_trans ?_ hp.2⟩
          gcongr
          nlinarith
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (key p).1 hp
    · obtain ⟨p, rfl⟩ := (Φ t).surjective q
      exact ⟨p, (key p).2 hq, rfl⟩
  refine ⟨Φ, hΦ, fun t => by rw [himg, hGi], fun p _ => ?_, fun p _ => ?_⟩
  · rw [hΦa]
    exact Prod.ext (by simp [σ]) (hz p).symm
  · rw [hΦa]
    exact Prod.ext (by simp [σ]) (hz' p).symm

/-- The determinant of the differential of a map acting on plane and height separately. -/
theorem det_fderiv_prod {f : ℂ → ℂ} {g : ℝ → ℝ} {g' : ℝ} {p : ℂ × ℝ}
    (hf : DifferentiableAt ℝ f p.1) (hg : HasDerivAt g g' p.2) :
    LinearMap.det ((fderiv ℝ (fun q : ℂ × ℝ => (f q.1, g q.2)) p : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) :
        (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) =
      LinearMap.det ((fderiv ℝ f p.1 : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * g' := by
  have h : HasFDerivAt (fun q : ℂ × ℝ => (f q.1, g q.2))
      ((fderiv ℝ f p.1).prodMap (g' • ContinuousLinearMap.id ℝ ℝ)) p :=
    (hf.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hg.hasFDerivAt.comp p hasFDerivAt_snd).congr_fderiv (by ext <;> simp))
  rw [h.fderiv]
  have e : ((fderiv ℝ f p.1).prodMap (g' • ContinuousLinearMap.id ℝ ℝ) :
        (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) =
      ((fderiv ℝ f p.1 : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).prodMap (g' • LinearMap.id) := rfl
  rw [e, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id]
  simp

/-- The chart of space of a cut preserves the orientation. -/
theorem Cut.isPositive_map (c : Cut) : IsPositive c.map := fun p => by
  rw [show (c.map : ℂ × ℝ → ℂ × ℝ) = fun q => (c.chart q.1, c.height + c.scale * q.2) from
    funext fun q => c.map_apply q, det_fderiv_prod (c.chart.contDiff.differentiable (by simp) _)
    ((hasDerivAt_id' p.2).const_mul c.scale |>.const_add c.height)]
  simpa using c.positive p.1

/-- A puck preserves the orientation. -/
theorem IsPuck.isPositive {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsPuck G) : IsPositive G := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hid : IsRadial fun p : ℂ × ℝ => p.1 :=
    ⟨contDiff_fst, fun p => ⟨1, one_pos, (one_smul ℝ p.1).symm⟩, fun x u _ s =>
      ⟨1, one_pos, by rw [fderiv_fst]; simp⟩, fun x u c _ => ⟨c, rfl⟩⟩
  have hR : ∀ t, IsRadial fun p : ℂ × ℝ => (1 - σ t) • p.1 + σ t • (G p).1 := fun t =>
    hid.combine hG.isRadial (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_isDiffeoPath
    (f := fun t p => ((1 - σ t) • p.1 + σ t • (G p).1, -5 / 2 + 3 / 2 * p.2))
    ((((contDiff_const.sub hσ).smul (contDiff_fst.comp contDiff_snd)).add
      (hσ.smul (contDiff_fst.comp (G.contDiff.comp contDiff_snd)))).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
    (fun t => (hR t).bijective) fun t p => (hR t).injective_fderiv p
  have h0 : IsPositive (Φ 0) := fun p => by
    rw [show (Φ 0 : ℂ × ℝ → ℂ × ℝ) = fun q => (id q.1, -5 / 2 + 3 / 2 * q.2) from
      funext fun q => by simp [hΦa, σ], det_fderiv_prod differentiableAt_id
      ((hasDerivAt_id' p.2).const_mul (3 / 2 : ℝ) |>.const_add (-5 / 2)), fderiv_id,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num
  have h1 : Φ 1 = G := Diffeomorph.ext fun q => by
    rw [hΦa]
    exact Prod.ext (by simp [σ]) (hG.1 q).symm
  exact h1 ▸ IsPositive.of_path hΦ h0 1

end HandleCalculus.Gamma4

end
