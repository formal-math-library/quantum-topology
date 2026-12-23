import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopImage
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies

/-!
# Loops that cross the real axis twice

A smooth loop in the plane that crosses the real axis in exactly two points is carried to a round
circle about the origin by a diffeomorphism that keeps the two half planes and is the identity off a
compact set.  First the loop is made to follow the circle near the two crossings, by moves along
horizontal lines.  Then each of its two halves is straightened in its half plane.

## Main definitions

* `Published2.Links.FreeStabilisation.CrossesTwice`: the loops.

## Main results

* `Published2.Links.FreeStabilisation.exists_crossesTwice`: loops with two crossings.
* `Published2.Links.FreeStabilisation.CrossesTwice.exists_diffeomorph`: the diffeomorphism.
-/

noncomputable section

open Canon.PlaneCurves Complex Filter Function Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

namespace Published2.Links.FreeStabilisation

/-- A graph over the height is carried near the axis onto another one by a diffeomorphism of the
plane that keeps the heights, is the identity off a compact set and moves only points of a vertical
strip. -/
theorem exists_diffeomorph_graph {g g' : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W) (h0 : (0 : ℝ) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (hg' : ContDiffOn ℝ ∞ g' W) {l u : ℝ} (hl : g 0 ∈ Ioo l u)
    (hl' : g' 0 ∈ Ioo l u) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ, (∀ z, (H z).im = z.im) ∧ (∃ K, IsCompact K ∧ ∀ z ∉ K, H z = z) ∧
      (∀ z : ℂ, z.re ∉ Ioo l u → H z = z) ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), H (g y + y * I) = g' y + y * I := by
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds h0)
  let η : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set s : ℝ → ℝ := fun y => η y • (g' y - g y)
  have hs : ContDiff ℝ ∞ s := Canon.contDiff_bump_smul η.contDiff hW (hg'.sub hg)
    (by rwa [η.tsupport_eq])
  have hs0 : ∀ y ∉ closedBall (0 : ℝ) r, s y = 0 := fun y hy => by
    simp only [s, η.zero_of_le_dist (not_le.1 hy).le, zero_smul]
  obtain ⟨S, hS⟩ := hs.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall _ _) hs0)
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hl.1 hl'.1)
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hl.2 hl'.2)
  obtain ⟨Φ, hΦ, -, hΦs, hΦf⟩ := Canon.exists_diffeomorph_shift hs hS ha hb'
  set κ : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have hκ (z : ℂ) : κ z = (z.im, z.re) := rfl
  set H : ℂ ≃ₘ[ℝ] ℂ := (κ.toDiffeomorph.trans Φ).trans κ.symm.toDiffeomorph
  have hH (z : ℂ) : H z = κ.symm (Φ (z.im, z.re)) := rfl
  have hfix {z : ℂ} (hz : s z.im = 0 ∨ z.re ∉ Ioo l u) : H z = z := by
    rw [hH, hΦf _ _ hz, ← hκ, κ.symm_apply_apply]
  refine ⟨H, fun z => ?_, ⟨Icc l u ×ℂ closedBall 0 r,
    isCompact_Icc.reProdIm (isCompact_closedBall _ _), fun z hz => hfix ?_⟩,
    fun z hz => hfix (Or.inr hz), ?_⟩
  · have h := congrArg Prod.fst (κ.apply_symm_apply (Φ (z.im, z.re)))
    rwa [hκ, hΦ] at h
  · by_contra! h
    exact hz ⟨Ioo_subset_Icc_self h.2, by_contra fun h' => h.1 (hs0 _ h')⟩
  · have hc : ContinuousAt g 0 := hg.continuousOn.continuousAt (hW.mem_nhds h0)
    have hc' : ContinuousAt g' 0 := hg'.continuousOn.continuousAt (hW.mem_nhds h0)
    filter_upwards [η.eventuallyEq_one,
      hc.eventually (Icc_mem_nhds (ha'.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hb)),
      hc'.eventually (Icc_mem_nhds (ha'.trans_le (min_le_right _ _))
        ((le_max_right _ _).trans_lt hb))] with y h1 h2 h3
    have hsy : g y + s y = g' y := by simp [s, h1]
    rw [hH, show ((g y : ℂ) + y * I).im = y by simp, show ((g y : ℂ) + y * I).re = g y by simp,
      hΦs _ _ h2 (hsy ▸ h3), hsy, ContinuousLinearEquiv.symm_apply_eq, hκ]
    simp

/-- A curve that crosses the axis at two places is carried near them to the round circle about the
origin of radius `1 / 2` by a diffeomorphism of the plane that keeps the heights and is the identity
off a compact set. -/
theorem exists_diffeomorph_circle_germs {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {t₁ t₂ : ℝ}
    (h₁ : (c t₁).im = 0) (h₂ : (c t₂).im = 0) (hd₁ : (deriv c t₁).im ≠ 0)
    (hd₂ : (deriv c t₂).im ≠ 0) (hlt : (c t₁).re < (c t₂).re) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ, (∀ z, (H z).im = z.im) ∧ (∃ K, IsCompact K ∧ ∀ z ∉ K, H z = z) ∧
      (∀ᶠ t in 𝓝 t₁, ‖H (c t)‖ = 1 / 2) ∧ ∀ᶠ t in 𝓝 t₂, ‖H (c t)‖ = 1 / 2 := by
  obtain ⟨g₁, W₁, hW₁, h0₁, hg₁, hx₁, he₁⟩ :=
    exists_graph_of_transverse isOpen_univ (mem_univ t₁) hc.contDiffOn h₁ hd₁
  obtain ⟨g₂, W₂, hW₂, h0₂, hg₂, hx₂, he₂⟩ :=
    exists_graph_of_transverse isOpen_univ (mem_univ t₂) hc.contDiffOn h₂ hd₂
  rw [← hx₁, ← hx₂] at hlt
  set q : ℝ → ℝ := fun y => √(1 / 4 - y ^ 2)
  set V : Set ℝ := {y | 0 < 1 / 4 - y ^ 2}
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have h0V : (0 : ℝ) ∈ V := by simp [V]
  have hq : ContDiffOn ℝ ∞ q V := fun y hy =>
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hy.ne').contDiffWithinAt
  have hq0 : q 0 = 1 / 2 := by
    simp only [q]
    rw [show (1 / 4 - 0 ^ 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn {y x : ℝ} (hy : y ∈ V) (hx : x ^ 2 = q y ^ 2) : ‖(x : ℂ) + y * I‖ = 1 / 2 := by
    rw [Complex.norm_add_mul_I, hx, Real.sq_sqrt (le_of_lt hy), sub_add_cancel,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- the second crossing is moved far to the right, the first one to its place, the second one back
  set X : ℝ := max (g₂ 0) 1
  have hX : max (g₁ 0) (-(1 / 2)) < X :=
    max_lt (hlt.trans_le (le_max_left _ _)) (lt_max_of_lt_right (by norm_num))
  obtain ⟨l, hl, hl'⟩ := exists_between hlt
  obtain ⟨u, hu, hu'⟩ := exists_between hX
  have hX1 : 1 ≤ X := le_max_right _ _
  have hX2 : g₂ 0 ≤ X := le_max_left _ _
  obtain ⟨A, hA, ⟨KA, hKA, hKA'⟩, hAf, hAg⟩ := exists_diffeomorph_graph
    (g' := fun y => g₂ y + (X - g₂ 0)) hW₂ h0₂ hg₂ (hg₂.add contDiffOn_const) (l := l) (u := X + 1)
    ⟨hl', by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨B, hB, ⟨KB, hKB, hKB'⟩, hBf, hBg⟩ := exists_diffeomorph_graph (g' := fun y => -q y)
    (hW₁.inter hV) ⟨h0₁, h0V⟩ (hg₁.mono inter_subset_left) (hq.neg.mono inter_subset_right)
    (l := min (g₁ 0) (-(1 / 2)) - 1) (u := u)
    ⟨by linarith [min_le_left (g₁ 0) (-(1 / 2))], (le_max_left _ _).trans_lt hu⟩
    ⟨by rw [hq0]; linarith [min_le_right (g₁ 0) (-(1 / 2))], by
      rw [hq0]; exact (le_max_right _ _).trans_lt hu⟩
  obtain ⟨C, hC, ⟨KC, hKC, hKC'⟩, hCf, hCg⟩ := exists_diffeomorph_graph
    (g := fun y => g₂ y + (X - g₂ 0)) (g' := q)
    (hW₂.inter hV) ⟨h0₂, h0V⟩ ((hg₂.add contDiffOn_const).mono inter_subset_left)
    (hq.mono inter_subset_right) (l := 0) (u := X + 1) ⟨by linarith, by linarith⟩
    ⟨by rw [hq0]; norm_num, by rw [hq0]; linarith⟩
  have him {t₀ : ℝ} (h : (c t₀).im = 0) : Tendsto (fun t => (c t).im) (𝓝 t₀) (𝓝 0) :=
    h ▸ (continuous_im.comp hc.continuous).tendsto t₀
  have hqc : ContinuousAt q 0 := (hq.continuousOn.continuousAt (hV.mem_nhds h0V))
  refine ⟨(A.trans B).trans C, fun z => ?_, ⟨KA ∪ KB ∪ KC, (hKA.union hKB).union hKC,
    fun z hz => ?_⟩, ?_, ?_⟩
  · exact ((hC _).trans (hB _)).trans (hA z)
  · simp only [mem_union, not_or] at hz
    change C (B (A z)) = z
    rw [hKA' z hz.1.1, hKB' z hz.1.2, hKC' z hz.2]
  · have hre : Tendsto (fun t => (c t).re) (𝓝 t₁) (𝓝 (g₁ 0)) :=
      hx₁ ▸ (continuous_re.comp hc.continuous).tendsto t₁
    filter_upwards [he₁, (him h₁).eventually hBg, (him h₁).eventually (hV.mem_nhds h0V),
      hre.eventually (gt_mem_nhds hl),
      (him h₁).eventually (hqc.eventually (lt_mem_nhds (a := 0) (by rw [hq0]; norm_num)))]
      with t h1 h2 h3 h4 h5
    change ‖C (B (A (c t)))‖ = 1 / 2
    rw [hAf _ fun h => h.1.not_gt h4]
    conv_lhs => rw [h1, h2]
    rw [hCf _ fun h => h5.not_gt (by simpa using h.1)]
    exact hn h3 (neg_sq _)
  · filter_upwards [he₂, (him h₂).eventually hAg, (him h₂).eventually (hV.mem_nhds h0V),
      (him h₂).eventually hCg,
      (him h₂).eventually (((hg₂.continuousOn.continuousAt (hW₂.mem_nhds h0₂)).add
        (continuousAt_const (y := X - g₂ 0))).eventually (lt_mem_nhds (a := u) (by simpa)))]
      with t h1 h2 h3 h4 h5
    change ‖C (B (A (c t)))‖ = 1 / 2
    conv_lhs => rw [h1, h2]
    rw [hBf _ fun h => h.2.not_gt (by simpa using h5), h4]
    exact hn h3 rfl

/-- The part of a loop between two crossings of the axis is an arc in the half plane. -/
theorem isHalfPlaneArc_of_isLoop {c : ℝ → ℂ} (hc : IsLoop c) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) (ha0 : (c a).im = 0) (hb0 : (c b).im = 0) (hpos : ∀ t ∈ Ioo a b, 0 < (c t).im)
    (hda : (deriv c a).im ≠ 0) (hdb : (deriv c b).im ≠ 0) :
    IsHalfPlaneArc fun t => c (a + (b - a) * t) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hd (t) :
      deriv (fun t => c (a + (b - a) * t)) t = (b - a : ℝ) • deriv c (a + (b - a) * t) := by
    have h1 : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
      simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    exact (((hc.contDiff.differentiable (by simp) _).hasDerivAt).scomp t h1).deriv
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (hc.contDiff.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffOn⟩, fun t _ => ?_,
    fun s hs t ht hst => ?_, fun t ht => hpos _ ⟨?_, ?_⟩, by simpa, by simpa, ?_, ?_⟩
  · rw [hd]
    exact smul_ne_zero hba.ne' (hc.deriv_ne _)
  · obtain ⟨m, hm⟩ := hc.inj _ _ hst
    have h1 : (b - a) * (t - s) = m := by linarith
    have h2 : |(b - a) * (t - s)| < 1 := by
      rw [abs_mul, abs_of_pos hba]
      have : |t - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      nlinarith
    rw [h1, ← Int.cast_abs] at h2
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [hm0, Int.cast_zero, mul_eq_zero] at h1
    linarith [h1.resolve_left hba.ne']
  · nlinarith [ht.1]
  · nlinarith [ht.2]
  · rw [hd, Complex.real_smul, im_ofReal_mul]
    exact mul_ne_zero hba.ne' (by simpa)
  · rw [hd, Complex.real_smul, im_ofReal_mul]
    exact mul_ne_zero hba.ne' (by simpa)

/-- A diffeomorphism of the plane has injective differentials. -/
theorem injective_fderiv (G : ℂ ≃ₘ[ℝ] ℂ) (z : ℂ) : Injective (fderiv ℝ G z) := by
  rw [← mfderiv_eq_fderiv]
  exact (G.mfderivToContinuousLinearEquiv (by simp) z).injective

/-- The part of a loop between two crossings of the axis that follows near them the round circle
about the origin of radius `1 / 2` is carried onto a half of it by a diffeomorphism with compact
support in the half plane. -/
theorem exists_diffeomorph_semicircle {c : ℝ → ℂ} (hc : IsLoop c) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) (ha0 : (c a).im = 0) (hb0 : (c b).im = 0) (hpos : ∀ t ∈ Ioo a b, 0 < (c t).im)
    (hda : (deriv c a).im ≠ 0) (hdb : (deriv c b).im ≠ 0) (hga : ∀ᶠ t in 𝓝 a, ‖c t‖ = 1 / 2)
    (hgb : ∀ᶠ t in 𝓝 b, ‖c t‖ = 1 / 2) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ, (∃ K ⊆ {z : ℂ | 0 < z.im}, IsCompact K ∧ ∀ z ∉ K, H z = z) ∧
      H '' (c '' Icc a b) = {z | 0 ≤ z.im ∧ ‖z‖ = 1 / 2} := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hu := isHalfPlaneArc_of_isLoop hc hab hb ha0 hb0 hpos hda hdb
  have hcont : Continuous fun t : ℝ => a + (b - a) * t := by fun_prop
  -- the ends are the two points of the circle on the axis
  have hreal {z : ℂ} (hz : z.im = 0) (hn : ‖z‖ = 1 / 2) :
      z = ((0 - 1 / 2 : ℝ) : ℂ) ∨ z = ((0 + 1 / 2 : ℝ) : ℂ) := by
    have h : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    rw [h, norm_real, Real.norm_eq_abs] at hn
    rw [h, ofReal_inj, ofReal_inj, zero_sub, zero_add]
    exact ((abs_eq (by norm_num)).1 hn).symm
  have hne : c a ≠ c b := fun e => zero_ne_one
    (hu.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (by simpa using e))
  obtain ⟨T, K, hK, hKs, hT, hTu⟩ := hu.exists_motion_semicircle' (m := 0) (c := 1 / 2)
    (by norm_num) (by
      simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
      rcases hreal ha0 hga.self_of_nhds with h | h <;>
        rcases hreal hb0 hgb.self_of_nhds with h' | h'
      exacts [(hne (h.trans h'.symm)).elim, Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩,
        (hne (h.trans h'.symm)).elim])
    (((hcont.tendsto' 0 a (by simp)).eventually hga).filter_mono nhdsWithin_le_nhds |>.mono
      fun t ht => by simpa using ht)
    (((hcont.tendsto' 1 b (by simp)).eventually hgb).filter_mono nhdsWithin_le_nhds |>.mono
      fun t ht => by simpa using ht)
  refine ⟨⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩, T.contMDiff_toFun_apply 1,
    T.contMDiff_invFun_apply 1⟩, ⟨K, hKs, hK, hT 1⟩, ?_⟩
  have himg : (fun t => c (a + (b - a) * t)) '' Icc 0 1 = c '' Icc a b := by
    rw [show (fun t => c (a + (b - a) * t)) = c ∘ fun t => a + (b - a) * t from rfl, image_comp]
    congr 1
    have h1 := image_affine_Icc' hba a 0 1
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h1
    simpa only [add_comm] using h1
  rw [himg] at hTu
  refine hTu.trans ?_
  ext z
  simp [semicircle]

/-- A loop which is above the axis between the parameters `0` and `θ` and below it between `θ` and
`1`, and crosses it there. -/
structure CrossesTwice (c : ℝ → ℂ) (θ : ℝ) : Prop where
  isLoop : IsLoop c
  mem : θ ∈ Ioo (0 : ℝ) 1
  im_zero : (c 0).im = 0
  im_eq : (c θ).im = 0
  im_pos : ∀ t ∈ Ioo 0 θ, 0 < (c t).im
  im_neg : ∀ t ∈ Ioo θ 1, (c t).im < 0
  transverse_zero : (deriv c 0).im ≠ 0
  transverse : (deriv c θ).im ≠ 0

/-- The imaginary part of a velocity is the derivative of the imaginary part. -/
theorem deriv_im {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    (deriv c t).im = deriv (fun t => (c t).im) t :=
  (imCLM.hasFDerivAt.comp_hasDerivAt t ((hc.differentiable (by simp) t).hasDerivAt)).deriv.symm

/-- A loop that crosses the axis twice is carried to the circle about the origin of radius `1 / 2`
by a diffeomorphism of the plane that keeps the two half planes and is the identity off a compact
set. -/
theorem CrossesTwice.exists_diffeomorph {c : ℝ → ℂ} {θ : ℝ} (h : CrossesTwice c θ) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ, (∃ K, IsCompact K ∧ ∀ z ∉ K, H z = z) ∧
      (∀ z, SignType.sign (H z).im = SignType.sign z.im) ∧ H '' range c = sphere 0 (1 / 2) := by
  obtain ⟨hc, hθ, h0, h1, hpos, hneg, hd0, hd1⟩ := h
  have hp1 : c 1 = c 0 := by simpa using hc.periodic 0
  have hre : (c 0).re ≠ (c θ).re := fun e => by
    obtain ⟨m, hm⟩ := hc.inj 0 θ (Complex.ext e (h0.trans h1.symm))
    rw [zero_add] at hm
    rw [hm] at hθ
    have h2 : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hθ.1, by exact_mod_cast hθ.2⟩
    omega
  obtain ⟨G, hG, ⟨K, hK, hKf⟩, hG0, hG1⟩ : ∃ G : ℂ ≃ₘ[ℝ] ℂ, (∀ z, (G z).im = z.im) ∧
      (∃ K, IsCompact K ∧ ∀ z ∉ K, G z = z) ∧ (∀ᶠ t in 𝓝 0, ‖G (c t)‖ = 1 / 2) ∧
        ∀ᶠ t in 𝓝 θ, ‖G (c t)‖ = 1 / 2 := by
    rcases hre.lt_or_gt with h | h
    · exact exists_diffeomorph_circle_germs hc.contDiff h0 h1 hd0 hd1 h
    · obtain ⟨G, h1, h2, h3, h4⟩ := exists_diffeomorph_circle_germs hc.contDiff h1 h0 hd1 hd0 h
      exact ⟨G, h1, h2, h4, h3⟩
  have hGc : IsLoop (G ∘ c) :=
    hc.comp_immersion G.contMDiff.contDiff G.injective (injective_fderiv G)
  have hGd (t) : (deriv (G ∘ c) t).im = (deriv c t).im := by
    rw [deriv_im hGc.contDiff, deriv_im hc.contDiff]
    simp only [comp_apply, hG]
  -- the upper arc
  obtain ⟨U, ⟨KU, hKU, hKUc, hU⟩, hUc⟩ := exists_diffeomorph_semicircle hGc hθ.1
    (by simpa using hθ.2) ((hG _).trans h0) ((hG _).trans h1)
    (fun t ht => (hpos t ht).trans_eq (hG _).symm) ((hGd _).trans_ne hd0) ((hGd _).trans_ne hd1)
    hG0 hG1
  -- the lower arc
  have hper : ∀ᶠ t in 𝓝 1, ‖G (c t)‖ = 1 / 2 := by
    have h : Tendsto (fun t : ℝ => t - 1) (𝓝 1) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
    filter_upwards [h.eventually hG0] with t ht
    rwa [← hc.periodic (t - 1), sub_add_cancel] at ht
  have hGc' := hGc.map conjCLE
  have hGd' (t) : (deriv (conjCLE ∘ G ∘ c) t).im = -(deriv c t).im := by
    rw [deriv_im hGc'.contDiff, deriv_im hc.contDiff, ← deriv.fun_neg]
    simp only [comp_apply, conjCLE_apply, conj_im, hG]
  obtain ⟨L, ⟨KL, hKL, hKLc, hL⟩, hLc⟩ := exists_diffeomorph_semicircle hGc' hθ.2
    (by linarith [hθ.1]) (by simp [hG, h1]) (by simp [hG, hp1, h0])
    (fun t ht => by simpa [hG] using hneg t ht) (by rw [hGd']; exact neg_ne_zero.2 hd1)
    (by
      have h := deriv_comp_add_const c 1 0
      rw [funext hc.periodic, zero_add] at h
      rwa [hGd', neg_ne_zero, ← h])
    (by simpa using hG1) (by simpa using hper)
  -- maps with support in a half plane keep it
  have hkeep {H : ℂ ≃ₘ[ℝ] ℂ} {K : Set ℂ} (hK : K ⊆ {z : ℂ | 0 < z.im}) (hH : ∀ z ∉ K, H z = z)
      (z : ℂ) : SignType.sign (H z).im = SignType.sign z.im := by
    have hfix {z : ℂ} (hz : ¬0 < z.im) : H z = z := hH z fun h => hz (hK h)
    by_cases hz : 0 < z.im
    · have h : 0 < (H z).im := by
        by_contra h
        exact h ((H.injective (hfix h)).symm ▸ hz)
      rw [sign_pos h, sign_pos hz]
    · rw [hfix hz]
  set κ : ℂ ≃ₘ[ℝ] ℂ := conjCLE.toDiffeomorph
  have hκ (z : ℂ) : κ z = conj z := rfl
  have hκ' (z : ℂ) : κ.symm z = conj z := rfl
  set L' : ℂ ≃ₘ[ℝ] ℂ := (κ.trans L).trans κ.symm
  have hL' (z : ℂ) : L' z = conj (L (conj z)) := rfl
  have hL'f {z : ℂ} (hz : 0 ≤ z.im) : L' z = z := by
    rw [hL', hL _ fun h => hz.not_gt (by simpa using hKL h), conj_conj]
  have hUf {z : ℂ} (hz : z.im ≤ 0) : U z = z := hU z fun h => hz.not_gt (hKU h)
  have hH (z : ℂ) : ((G.trans U).trans L') z = L' (U (G z)) := rfl
  refine ⟨(G.trans U).trans L', ⟨K ∪ KU ∪ κ '' KL, (hK.union hKUc).union (hKLc.image κ.continuous),
    fun z hz => ?_⟩, fun z => ?_, ?_⟩
  · simp only [mem_union, not_or] at hz
    rw [hH, hKf z hz.1.1, hU z hz.1.2, hL', hL _ fun h => hz.2 ⟨_, h, conj_conj z⟩, conj_conj]
  · have h := hkeep hKL hL (conj (U (G z)))
    rw [conj_im, Left.sign_neg] at h
    rw [hH, hL', conj_im, Left.sign_neg, h, neg_neg, hkeep hKU hU, hG]
  · have hIcc : range c = c '' Icc 0 θ ∪ c '' Icc θ 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc hθ.1.le hθ.2.le, ← zero_add (1 : ℝ)]
      exact (hc.periodic.image_Icc one_pos 0).symm
    have hle {t : ℝ} (ht : t ∈ Icc θ 1) : (c t).im ≤ 0 := by
      obtain h | h := ht.1.eq_or_lt
      · rw [← h, h1]
      obtain h' | h' := ht.2.eq_or_lt
      exacts [by rw [h', hp1, h0], (hneg t ⟨h, h'⟩).le]
    have e1 : (G.trans U).trans L' '' (c '' Icc 0 θ) = {z | 0 ≤ z.im ∧ ‖z‖ = 1 / 2} := by
      rw [← hUc, image_image, image_image]
      refine image_congr fun t ht => hL'f ?_
      exact (hUc.subset (mem_image_of_mem U (mem_image_of_mem (G ∘ c) ht))).1
    have e2 : (G.trans U).trans L' '' (c '' Icc θ 1) =
        κ '' {z | 0 ≤ z.im ∧ ‖z‖ = 1 / 2} := by
      rw [← hLc, image_image, image_image, image_image]
      refine image_congr fun t ht => ?_
      rw [hH, hUf ((hG _).trans_le (hle ht)), hL']
      rfl
    rw [hIcc, image_union, e1, e2]
    ext z
    rw [mem_sphere_zero_iff_norm]
    refine ⟨?_, fun hz => (le_total 0 z.im).imp (fun h => ⟨h, hz⟩) fun h =>
      ⟨conj z, ⟨by simpa using h, by simpa using hz⟩, conj_conj z⟩⟩
    rintro (hz | ⟨y, hy, rfl⟩)
    exacts [hz.2, (norm_conj y).trans hy.2]

/-- A loop that meets the axis at two parameters of a period and crosses it there crosses it twice
when it is started at one of them. -/
theorem exists_crossesTwice {c : ℝ → ℂ} (hc : IsLoop c) {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (ha : (c a).im = 0) (hb : (c b).im = 0) (hda : (deriv c a).im ≠ 0) (hdb : (deriv c b).im ≠ 0)
    (h : ∀ t ∈ Ioo a b ∪ Ioo b (a + 1), (c t).im ≠ 0) :
    ∃ s θ, CrossesTwice (fun t => c (s + t)) θ := by
  have hcont : Continuous fun t => (c t).im := continuous_im.comp hc.contDiff.continuous
  have hper (t) : c (t + 1) = c t := hc.periodic t
  have hsign {x y : ℝ} (h : ∀ t ∈ Ioo x y, (c t).im ≠ 0) :
      (∀ t ∈ Ioo x y, 0 < (c t).im) ∨ ∀ t ∈ Ioo x y, (c t).im < 0 := by
    by_contra! hn
    obtain ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩ := hn
    obtain ⟨r, hr, hr'⟩ := isPreconnected_Ioo.intermediate_value hs ht hcont.continuousOn ⟨hs', ht'⟩
    exact h r hr hr'
  have hloop (s : ℝ) : IsLoop fun t => c (s + t) := by
    simpa only [add_comm s] using (hc.isotopic_shift s).isLoop_right
  have hd (s t : ℝ) : deriv (fun t => c (s + t)) t = deriv c (s + t) := deriv_comp_const_add c s t
  have hnhds : Ioo a b ∪ {b} ∪ Ioo b (a + 1) ∈ 𝓝 b := by
    refine mem_of_superset (Ioo_mem_nhds hab hba) fun t ht => ?_
    obtain h | h | h := lt_trichotomy t b
    exacts [Or.inl (Or.inl ⟨ht.1, h⟩), Or.inl (Or.inr h), Or.inr ⟨h, ht.2⟩]
  have hda1 : deriv c (a + 1) = deriv c a := by
    rw [← deriv_comp_add_const, funext hper]
  rcases hsign fun t ht => h t (Or.inl ht) with hA | hA <;>
    rcases hsign fun t ht => h t (Or.inr ht) with hB | hB
  · refine (hdb ?_).elim
    rw [deriv_im hc.contDiff]
    refine IsLocalMin.deriv_eq_zero (mem_of_superset hnhds fun t ht => ?_)
    change (c b).im ≤ (c t).im
    obtain (ht | ht) | ht := ht
    exacts [hb.trans_le (hA t ht).le, (congrArg (fun t => (c t).im) ht).ge,
      hb.trans_le (hB t ht).le]
  · exact ⟨a, b - a, hloop a, ⟨by linarith, by linarith⟩, by simpa, by simpa,
      fun t ht => hA _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun t ht => hB _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa [hd], by simpa [hd]⟩
  · refine ⟨b, a + 1 - b, hloop b, ⟨by linarith, by linarith⟩, by simpa, ?_,
      fun t ht => hB _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_, by simpa [hd], ?_⟩
    · rwa [add_sub_cancel, hper]
    · have h1 := hA (b + t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [← hper, sub_add_cancel] at h1
    · rwa [hd, add_sub_cancel, hda1]
  · refine (hdb ?_).elim
    rw [deriv_im hc.contDiff]
    refine IsLocalMax.deriv_eq_zero (mem_of_superset hnhds fun t ht => ?_)
    change (c t).im ≤ (c b).im
    obtain (ht | ht) | ht := ht
    exacts [(hA t ht).le.trans_eq hb.symm, (congrArg (fun t => (c t).im) ht).le,
      (hB t ht).le.trans_eq hb.symm]

end Published2.Links.FreeStabilisation
