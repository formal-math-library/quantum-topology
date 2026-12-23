/-
Thin tubes around a moving knot with a moving frame, and the knots they carry.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.FramedTwist
import Mathlib.Analysis.Complex.Basic

/-!
# Knots in a thin tube along a frame

A closed curve `c` of `ℝ³` with two periodic fields `e₁`, `e₂`, the three vectors `deriv c`, `e₁`,
`e₂` being linearly independent, has a thin tube `(s, a) ↦ c s + re a • e₁ s + im a • e₂ s`.  A
periodic function `w` of period `N` turns that does not repeat after fewer turns gives a knot
`t ↦ c (N t) + ε re (w (N t)) • e₁ (N t) + ε im (w (N t)) • e₂ (N t)` for small `ε`, and a
family of such curves and fields gives an isotopy of these knots.

## Main definitions and results

* `Knot.ringPoint`: the point of the tube.
* `Knot.exists_pos_ring_injective`: a family of thin tubes has one width.
* `Knot.exists_pos_ring_isotopic`: the knots in the thin tubes of a family are isotopic.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Knot

/-- The point of the tube along the frame `e₁`, `e₂` of the curve `c` with the disc coordinate
`a`. -/
def ringPoint (c e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) (a : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  c s + a.re • e₁ s + a.im • e₂ s

/-- The triple product does not change when its three vectors are permuted cyclically. -/
theorem inner_cross_cycle (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, cross y z⟫_ℝ = ⟪y, cross z x⟫_ℝ := by
  simp [inner_eq_three, cross]
  ring

/-- Three vectors with triple product different from zero are linearly independent. -/
theorem eq_zero_of_inner_cross_ne_zero {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : ⟪x, cross y z⟫_ℝ ≠ 0) {p q r : ℝ} (h0 : p • x + q • y + r • z = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have e : ∀ v, p * ⟪x, v⟫_ℝ + q * ⟪y, v⟫_ℝ + r * ⟪z, v⟫_ℝ = 0 := fun v => by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left,
      ← inner_add_left, ← inner_add_left, h0, inner_zero_left]
  have hl : ∀ a b, ⟪a, cross a b⟫_ℝ = 0 := fun a b => by
    rw [real_inner_comm]; exact inner_cross_left a b
  have hr : ∀ a b, ⟪b, cross a b⟫_ℝ = 0 := fun a b => by
    rw [real_inner_comm]; exact inner_cross_right a b
  refine ⟨?_, ?_, ?_⟩
  · have := e (cross y z)
    rw [hl, hr, mul_zero, mul_zero, add_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right h
  · have := e (cross z x)
    rw [hl, hr, mul_zero, mul_zero, zero_add, add_zero, ← inner_cross_cycle] at this
    exact (mul_eq_zero.1 this).resolve_right h
  · have := e (cross x y)
    rw [hl, hr, mul_zero, mul_zero, zero_add, zero_add, ← inner_cross_cycle,
      ← inner_cross_cycle] at this
    exact (mul_eq_zero.1 this).resolve_right h

section Family

variable {C E₁ E₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The tubes of a family, with the parameter kept as a coordinate. -/
private def ringFamilyMap (C E₁ E₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℂ) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (x.1, ringPoint (C x.1) (E₁ x.1) (E₂ x.1) x.2.1 x.2.2)

/-- The tubes of a family have injective strict derivative at the points of the curves. -/
private theorem exists_hasStrictFDerivAt_ringFamilyMap
    (hC : ContDiff ℝ 1 fun p : ℝ × ℝ => C p.1 p.2)
    (h₁ : ContDiff ℝ 1 fun p : ℝ × ℝ => E₁ p.1 p.2)
    (h₂ : ContDiff ℝ 1 fun p : ℝ × ℝ => E₂ p.1 p.2) {u s : ℝ}
    (hd : ⟪deriv (C u) s, cross (E₁ u s) (E₂ u s)⟫_ℝ ≠ 0) :
    ∃ D : ℝ × ℝ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt (ringFamilyMap C E₁ E₂) D (u, s, 0) ∧ Function.Injective D := by
  set π : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) with hπ
  set ρ : ℝ × ℝ × ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) with hρ
  have key : ∀ {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) →
      HasStrictFDerivAt (fun x : ℝ × ℝ × ℂ => F x.1 x.2.1)
        ((fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (u, s)).comp π) (u, s, 0) := fun {F} hF =>
    (hF.hasStrictFDerivAt one_ne_zero).comp (u, s, (0 : ℂ)) π.hasStrictFDerivAt
  have hre : HasStrictFDerivAt (fun x : ℝ × ℝ × ℂ => x.2.2.re) (Complex.reCLM.comp ρ) (u, s, 0) :=
    (Complex.reCLM.comp ρ).hasStrictFDerivAt
  have him : HasStrictFDerivAt (fun x : ℝ × ℝ × ℂ => x.2.2.im) (Complex.imCLM.comp ρ) (u, s, 0) :=
    (Complex.imCLM.comp ρ).hasStrictFDerivAt
  have h5 : HasStrictFDerivAt (ringFamilyMap C E₁ E₂) _ (u, s, 0) :=
    hasStrictFDerivAt_fst.prodMk (((key hC).add (hre.smul (key h₁))).add (him.smul (key h₂)))
  refine ⟨_, h5, ?_⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨du, ds, da⟩ hw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', Complex.zero_re, Complex.zero_im, zero_smul, zero_add,
    Prod.mk_eq_zero, hπ, hρ, Complex.reCLM_apply, Complex.imCLM_apply] at hw
  obtain ⟨hdu, hw2⟩ := hw
  subst hdu
  have e1 : ((0 : ℝ), ds) = ds • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e1, map_smul, ← NormalBand.deriv_eq_fderiv_snd hC u s] at hw2
  obtain ⟨g1, g2, g3⟩ := eq_zero_of_inner_cross_ne_zero hd hw2
  have hda : da = 0 := Complex.ext g2 g3
  rw [g1, hda]
  rfl

variable (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2)
  (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => E₁ p.1 p.2)
  (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => E₂ p.1 p.2)
  (hCp : ∀ u, Function.Periodic (C u) (2 * Real.pi))
  (h₁p : ∀ u, Function.Periodic (E₁ u) (2 * Real.pi))
  (h₂p : ∀ u, Function.Periodic (E₂ u) (2 * Real.pi))
  (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, C u s = C u t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
  (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ⟪deriv (C u) s, cross (E₁ u s) (E₂ u s)⟫_ℝ ≠ 0)

include hC h₁ h₂ hCp h₁p h₂p hinj hd in
/-- The tubes of a family are injective, modulo the period, on discs of one radius. -/
theorem exists_pos_ring_injective :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (s t : ℝ) (a b : ℂ), ‖a‖ ≤ δ → ‖b‖ ≤ δ →
      ringPoint (C u) (E₁ u) (E₂ u) s a = ringPoint (C u) (E₁ u) (E₂ u) t b →
        a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  set T := 2 * Real.pi with hTdef
  have hT : 0 < T := Real.two_pi_pos
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  set Φ : Unit → ℝ × ℝ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3) := fun _ => ringFamilyMap C E₁ E₂
    with hΦ
  have hπc : Continuous fun x : ℝ × ℝ × ℂ => (x.1, x.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hac : Continuous fun x : ℝ × ℝ × ℂ => x.2.2 := continuous_snd.comp continuous_snd
  have hΦc : ∀ i, Continuous (Φ i) := fun _ =>
    continuous_fst.prodMk (((hC.continuous.comp hπc).add
      ((Complex.continuous_re.comp hac).smul (h₁.continuous.comp hπc))).add
      ((Complex.continuous_im.comp hac).smul (h₂.continuous.comp hπc)))
  set τ : ℤ → ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun k x => (x.1, x.2.1 + k * T, x.2.2) with hτ
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add continuous_const).prodMk hac)
  set K : Set (ℝ × ℝ × ℂ) := Icc 0 1 ×ˢ Icc 0 T ×ˢ Metric.closedBall 0 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, ‖x.2.2‖ ≤ 0 → ‖y.2.2‖ ≤ 0 → Φ i x = Φ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set (ℝ × ℝ × ℂ)), IsOpen U ∧ InjOn (Φ i) U ∧ x ∈ U ∧ τ k y ∈ U := by
    rintro i j ⟨u, s, a⟩ ⟨hu, -⟩ ⟨u', t, b⟩ - ha hb heq
    have ha0 : a = 0 := norm_le_zero_iff.1 ha
    have hb0 : b = 0 := norm_le_zero_iff.1 hb
    subst ha0 hb0
    simp only [hΦ, ringFamilyMap, ringPoint, Complex.zero_re, Complex.zero_im, zero_smul,
      add_zero, Prod.mk.injEq] at heq
    obtain ⟨huu, hcc⟩ := heq
    subst huu
    obtain ⟨k, hk⟩ := hinj u hu s t hcc
    obtain ⟨D, hD, hDinj⟩ := exists_hasStrictFDerivAt_ringFamilyMap (hC.of_le hle) (h₁.of_le hle)
      (h₂.of_le hle) (hd u hu s)
    obtain ⟨U₀, hU₀, hU₀inj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hD hDinj
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨rfl, k, U, hUo, hU₀inj.mono hUU₀, hU, ?_⟩
    have : t + k * T = s := by linarith
    simpa [hτ, this] using hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΦc hτc hK
    (continuous_norm.comp hac) h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu s t a b ha hb heq => ?_⟩
  have hmem : ∀ r, toIcoMod hT 0 r ∈ Icc (0 : ℝ) T := fun r => by
    have := toIcoMod_mem_Ico hT 0 r
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  set s₀ := toIcoMod hT 0 s with hs₀
  set t₀ := toIcoMod hT 0 t with ht₀
  have hxK : ((u, s₀, a) : ℝ × ℝ × ℂ) ∈ K :=
    ⟨hu, hmem s, mem_closedBall_zero_iff.2 (ha.trans (min_le_right _ _))⟩
  have hyK : ((u, t₀, b) : ℝ × ℝ × ℂ) ∈ K :=
    ⟨hu, hmem t, mem_closedBall_zero_iff.2 (hb.trans (min_le_right _ _))⟩
  have hxy : Φ () (u, s₀, a) = Φ () (u, t₀, b) := by
    simp only [hΦ, ringFamilyMap, ringPoint] at heq ⊢
    rw [hs₀, ht₀, NormalBand.periodic_toIcoMod (hCp u) hT, NormalBand.periodic_toIcoMod (h₁p u) hT,
      NormalBand.periodic_toIcoMod (h₂p u) hT, NormalBand.periodic_toIcoMod (hCp u) hT,
      NormalBand.periodic_toIcoMod (h₁p u) hT, NormalBand.periodic_toIcoMod (h₂p u) hT, heq]
  obtain ⟨-, k, U, -, hUinj, hxU, hyU⟩ := hmain () () _ hxK _ hyK (ha.trans (min_le_left _ _))
    (hb.trans (min_le_left _ _)) hxy
  have hval : Φ () (u, s₀, a) = Φ () (τ k (u, t₀, b)) := by
    rw [hxy]
    simp only [hΦ, hτ, ringFamilyMap, ringPoint]
    rw [(hCp u).int_mul k t₀, (h₁p u).int_mul k t₀, (h₂p u).int_mul k t₀]
  have hpair := hUinj hxU hyU hval
  simp only [hτ, Prod.mk.injEq, true_and] at hpair
  obtain ⟨e1, e2⟩ := hpair
  refine ⟨e2, k + toIcoDiv hT 0 s - toIcoDiv hT 0 t, ?_⟩
  have hs := toIcoMod_add_toIcoDiv_zsmul hT 0 s
  have ht := toIcoMod_add_toIcoDiv_zsmul hT 0 t
  rw [zsmul_eq_mul] at hs ht
  rw [← hs₀] at hs
  rw [← ht₀] at ht
  push_cast
  linarith

include hC h₁ h₂ hCp h₁p h₂p hd in
/-- On discs of a small radius the velocity of the core stays transverse to the frame. -/
theorem exists_pos_ring_transverse :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (s : ℝ) (a : ℂ), ‖a‖ ≤ δ →
      ⟪deriv (C u) s + a.re • deriv (E₁ u) s + a.im • deriv (E₂ u) s,
        cross (E₁ u s) (E₂ u s)⟫_ℝ ≠ 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  set G : (ℝ × ℝ) × ℂ → ℝ := fun q =>
    ⟪deriv (C q.1.1) q.1.2 + q.2.re • deriv (E₁ q.1.1) q.1.2 + q.2.im • deriv (E₂ q.1.1) q.1.2,
      cross (E₁ q.1.1 q.1.2) (E₂ q.1.1 q.1.2)⟫_ℝ with hG
  have hGc : Continuous G := by
    refine Continuous.inner (((NormalBand.continuous_deriv_snd (hC.of_le hle)).comp
        continuous_fst).add ((Complex.continuous_re.comp continuous_snd).smul
        ((NormalBand.continuous_deriv_snd (h₁.of_le hle)).comp continuous_fst))
        |>.add ((Complex.continuous_im.comp continuous_snd).smul
        ((NormalBand.continuous_deriv_snd (h₂.of_le hle)).comp continuous_fst))) ?_
    exact (contDiff_cross h₁ h₂).continuous.comp continuous_fst
  have hO : IsOpen (G ⁻¹' {x | x ≠ 0}) := isOpen_ne.preimage hGc
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ ({0} : Set ℂ) ⊆
      G ⁻¹' {x | x ≠ 0} := by
    rintro ⟨⟨u, s⟩, a⟩ ⟨⟨hu, -⟩, ha⟩
    have ha0 : a = 0 := ha
    simpa [hG, ha0] using hd u hu s
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_Icc) isCompact_singleton hO hsub
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo 0 (hV rfl)
  refine ⟨δ / 2, half_pos hδ, fun u hu s a ha => ?_⟩
  have hmem : ((u, toIcoMod hT 0 s), a) ∈ U ×ˢ V := by
    refine ⟨hU ⟨hu, ?_⟩, hδV ?_⟩
    · have := toIcoMod_mem_Ico hT 0 s
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    · rw [mem_ball_zero_iff]
      linarith
  have h := hUV hmem
  simp only [mem_preimage, mem_ofPred_eq, hG] at h
  rwa [NormalBand.periodic_toIcoMod (NormalBand.periodic_deriv (hCp u)) hT,
    NormalBand.periodic_toIcoMod (NormalBand.periodic_deriv (h₁p u)) hT,
    NormalBand.periodic_toIcoMod (NormalBand.periodic_deriv (h₂p u)) hT,
    NormalBand.periodic_toIcoMod (h₁p u) hT, NormalBand.periodic_toIcoMod (h₂p u) hT] at h

include hC h₁ h₂ hCp h₁p h₂p hinj hd in
/-- **Knots in thin tubes of a family are isotopic.**  The function `w` has period `N` turns and
takes different values at parameters that differ by fewer turns. -/
theorem exists_pos_ring_isotopic {N : ℕ} (hN : 0 < N) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwp : Function.Periodic w (N * (2 * Real.pi)))
    (hwinj : ∀ (s : ℝ) (k : ℤ), w (s + k * (2 * Real.pi)) = w s → (N : ℤ) ∣ k) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ t, L 0 t = ringPoint (C 0) (E₁ 0) (E₂ 0) (N * t) (ε * w (N * t))) ∧
        (∀ t, L' 0 t = ringPoint (C 1) (E₁ 1) (E₂ 1) (N * t) (ε * w (N * t))) ∧
        L.IsotopicB L' := by
  obtain ⟨δ₁, hδ₁, hI⟩ := exists_pos_ring_injective hC h₁ h₂ hCp h₁p h₂p hinj hd
  obtain ⟨δ₂, hδ₂, hD⟩ := exists_pos_ring_transverse hC h₁ h₂ hCp h₁p h₂p hd
  have hwT : (0 : ℝ) < N * (2 * Real.pi) := by positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuous.continuousOn (s := Icc (0 : ℝ) (N * (2 * Real.pi))))
  have hMw : ∀ s, ‖w s‖ ≤ M := fun s => by
    rw [← NormalBand.periodic_toIcoMod hwp hwT s]
    refine hM _ ?_
    have := toIcoMod_mem_Ico hwT 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMw 0)
  refine ⟨min δ₁ δ₂ / (M + 1), by positivity, fun ε hε hle => ?_⟩
  have hsmall : ∀ s, ‖(ε : ℂ) * w s‖ ≤ min δ₁ δ₂ := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have h1 : ε * (M + 1) ≤ min δ₁ δ₂ := (le_div_iff₀ (by positivity)).1 hle
    nlinarith [hMw s, norm_nonneg (w s)]
  set Γ : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun u _ t =>
    ringPoint (C u) (E₁ u) (E₂ u) (N * t) (ε * w (N * t)) with hΓ
  have hNt : ContDiff ℝ ∞ fun p : ℝ × ℝ => (N : ℝ) * p.2 := contDiff_const.mul contDiff_snd
  have hπ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (N : ℝ) * p.2) := contDiff_fst.prodMk hNt
  have hεw : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ε : ℂ) * w (N * p.2) :=
    contDiff_const.mul (hw.comp hNt)
  have hΓs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := fun i =>
    ((hC.comp hπ).add ((Complex.reCLM.contDiff.comp hεw).smul (h₁.comp hπ))).add
      ((Complex.imCLM.contDiff.comp hεw).smul (h₂.comp hπ))
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    have e : (N : ℝ) * (t + 2 * Real.pi) = N * t + N * (2 * Real.pi) := by ring
    simp only [hΓ, ringPoint, e, hwp _, (hCp u).nat_mul N _, (h₁p u).nat_mul N _,
      (h₂p u).nat_mul N _]
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t h0
    have hCu : ContDiff ℝ ∞ (C u) := hC.comp (contDiff_const.prodMk contDiff_id)
    have h₁u : ContDiff ℝ ∞ (E₁ u) := h₁.comp (contDiff_const.prodMk contDiff_id)
    have h₂u : ContDiff ℝ ∞ (E₂ u) := h₂.comp (contDiff_const.prodMk contDiff_id)
    set s : ℝ := N * t with hs
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hwd : HasDerivAt (fun r => (ε : ℂ) * w r) ((ε : ℂ) * deriv w s) s :=
      (hw.differentiable hne s).hasDerivAt.const_mul _
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hwd
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hwd
    have hf := (((hCu.differentiable hne s).hasDerivAt).add
      (hre.smul (h₁u.differentiable hne s).hasDerivAt)).add
      (him.smul (h₂u.differentiable hne s).hasDerivAt)
    have hN' : HasDerivAt (fun r : ℝ => (N : ℝ) * r) (N : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (N : ℝ)
    have hg := hf.scomp t hN'
    have hval : deriv (Γ u i) t = _ := hg.deriv
    rw [h0] at hval
    have h3 := congrArg (fun v => ⟪v, cross (E₁ u s) (E₂ u s)⟫_ℝ) hval
    simp only [inner_zero_left, real_inner_smul_left, inner_add_left] at h3
    have hl : ⟪E₁ u s, cross (E₁ u s) (E₂ u s)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_cross_left _ _
    have hr : ⟪E₂ u s, cross (E₁ u s) (E₂ u s)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact inner_cross_right _ _
    rw [hl, hr] at h3
    have h4 := hD u hu s _ ((hsmall s).trans (min_le_right _ _))
    simp only [inner_add_left, real_inner_smul_left] at h4
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, mul_zero,
      add_zero] at h3
    exact h4 ((mul_eq_zero.1 h3.symm).resolve_left (Nat.cast_ne_zero.2 hN.ne'))
  have hinjΓ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    obtain ⟨hab, k, hk⟩ := hI u hu (N * s) (N * t) _ _ ((hsmall _).trans (min_le_left _ _))
      ((hsmall _).trans (min_le_left _ _)) h
    have hw' : w (N * t + k * (2 * Real.pi)) = w (N * t) := by
      rw [← hk, add_sub_cancel]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') hab
    obtain ⟨q, rfl⟩ := hwinj _ k hw'
    refine ⟨Subsingleton.elim i j, q, ?_⟩
    push_cast at hk
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    apply mul_left_cancel₀ hN'
    linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Link.ofContDiff (Γ 0) (fun i => (hΓs i).comp (contDiff_const.prodMk contDiff_id))
      (hper 0) (hderiv 0 h01) (hinjΓ 0 h01),
    Link.ofContDiff (Γ 1) (fun i => (hΓs i).comp (contDiff_const.prodMk contDiff_id))
      (hper 1) (hderiv 1 h11) (hinjΓ 1 h11), fun t => rfl, fun t => rfl, ?_⟩
  exact Link.isotopic_of_curveFamily _ _ Γ hΓs (fun u _ => hper u) hderiv hinjΓ
    (fun _ _ => rfl) (fun _ _ => rfl)

end Family

end Knot

end
