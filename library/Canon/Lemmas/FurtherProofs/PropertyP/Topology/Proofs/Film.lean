/-
The level of the map that cuts a side is connected as soon as its part before the old edge is.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Descent
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Cut

/-!
# The film on the sheet

When a side is cut along a sheet, the part of the level `-1` of the new map which lies on the old
side is a thin film next to the sheet.  On it the height of the new side can be lowered, so every
part of the level goes down to the outside of the old side.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_of_descent`
* `FurtherProofs.PropertyP.IsReady.isPreconnected_level_cut`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- The part of a closed set below a height is connected if it is so in an open set, outside of
which the height can always be lowered. -/
theorem isPreconnected_of_descent {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {L U : Set Y}
    {f : Y → ℝ} {c : ℝ} (hf : Continuous f) (hL : IsClosed L)
    (h0 : IsPreconnected ({x | f x < c ∧ x ∈ L} ∩ U))
    (hstep : ∀ q, f q < c → q ∈ L → q ∉ U → ∃ᶠ y in 𝓝 q, y ∈ L ∧ f y < f q) :
    IsPreconnected {x | f x < c ∧ x ∈ L} := by
  have key : ∀ u v : Set Y, IsOpen u → IsOpen v → {x | f x < c ∧ x ∈ L} ⊆ u ∪ v →
      ¬ ({x | f x < c ∧ x ∈ L} ∩ (u ∩ v)).Nonempty → ({x | f x < c ∧ x ∈ L} ∩ u).Nonempty →
      ({x | f x < c ∧ x ∈ L} ∩ U ∩ u).Nonempty := by
    rintro u v hu hv huv hd ⟨p, ⟨hp, hpL⟩, hpu⟩
    have hK : IsCompact (L ∩ ({x | f x ≤ f p} ∩ vᶜ)) :=
      (hL.inter ((isClosed_le hf continuous_const).inter hv.isClosed_compl)).isCompact
    obtain ⟨q, ⟨hqL, hqp, hqv⟩, hmin⟩ := hK.exists_isMinOn
      ⟨p, hpL, le_refl (f p), fun h => hd ⟨p, ⟨hp, hpL⟩, hpu, h⟩⟩ hf.continuousOn
    have hq : f q < c := lt_of_le_of_lt hqp hp
    have hqu : q ∈ u := (huv ⟨hq, hqL⟩).resolve_right hqv
    by_contra h
    obtain ⟨y, ⟨hyL, hy⟩, hyu⟩ := ((hstep q hq hqL fun hU => h ⟨q, ⟨⟨hq, hqL⟩, hU⟩, hqu⟩)
      |>.and_eventually (hu.mem_nhds hqu)).exists
    have hyp : f y ≤ f p := hy.le.trans hqp
    exact (hmin ⟨hyL, hyp, fun hv' => hd ⟨y, ⟨hyp.trans_lt hp, hyL⟩, hyu, hv'⟩⟩).not_gt hy
  intro u v hu hv huv hau hav
  by_contra hd
  refine hd ?_
  obtain ⟨y, hy, hyu⟩ := h0 u v hu hv (inter_subset_left.trans huv) (key u v hu hv huv hd hau)
    (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) hav)
  exact ⟨y, hy.1, hyu⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A level of a map to the circle goes down next to a point at which the map turns along one vector
and along another one only a function changes. -/
theorem frequently_lt_on_fibre {G : N → ℂ} {f : N → ℝ} {q : N} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G)
    (hG1 : ∀ x, ‖G x‖ = 1) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hq : G q = -1)
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : turnRate (fun _ => v) G q = 0)
    (hvf : rateAlong (fun _ => v) f q ≠ 0) (hw : turnRate (fun _ => w) G q ≠ 0) :
    ∃ᶠ y in 𝓝 q, G y = -1 ∧ f y < f q := by
  have hG' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) G q := hG.mdifferentiableAt (by simp)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (G y).im := imCLM.contDiff.contMDiff.comp hG
  have hrate : ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) (fun y => (G y).im) q =
      -turnRate (fun _ => v) G q := fun v => by
    rw [(rateAlong_re_im hG').2, complexRate_eq hG' (Eventually.of_forall hG1), hq]
    simp
  have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((G y).im, f y)) q) := by
    have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((G y).im, f y)) q :=
      (him.mdifferentiableAt (by simp)).prodMk_space (hf.mdifferentiableAt (by simp))
    let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((G y).im, f y)) q
    have hT : ∀ v, T v = (-turnRate (fun _ => v) G q, rateAlong (fun _ => v) f q) := fun v => by
      rw [← hrate]
      exact Prod.ext (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp q
        hF.hasMFDerivAt).mfderiv v).symm (DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ ℝ ℝ)
        |>.hasMFDerivAt.comp q hF.hasMFDerivAt).mfderiv v).symm
    set a := turnRate (fun _ => w) G q
    set b := rateAlong (fun _ => v) f q
    set c := rateAlong (fun _ => w) f q
    rintro ⟨s, t⟩
    refine ⟨(-(s / a)) • w + ((t + s / a * c) / b) • v, ?_⟩
    show T _ = _
    rw [map_add, map_smul, map_smul, hT, hT, hv]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      field_simp
      ring
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      field_simp
      ring
  have hre : ∀ᶠ y in 𝓝 q, (G y).re < 0 :=
    (continuous_re.comp hG.continuous).continuousAt.eventually_lt_const (by simp [hq])
  refine ((frequently_lt_on_level isOpen_univ (mem_univ q) him.contMDiffOn hf.contMDiffOn
    hs).and_eventually hre).mono fun y hy => ⟨?_, hy.1.2⟩
  have h1 : (G y).im = 0 := by rw [hy.1.1, hq]; simp
  have h2 : (G y).re * (G y).re + (G y).im * (G y).im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hG1, one_pow]
  rw [h1, mul_zero, add_zero] at h2
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · exact absurd hy.2 (by rw [h3]; norm_num)
  · exact Complex.ext (by simpa using h3) (by simpa using h1)

variable [CompactSpace N] {X Z : N → EuclideanSpace ℝ (Fin 3)} {h : N → ℝ} {E ψ Φ : N → ℂ} {d : ℝ}

/-- **The film is no part of its own.**  When a side is cut along the sheet `Φ = 1` with a small
width `ε`, the level `-1` of the new map outside the new side is connected if its part outside the
old side is. -/
theorem IsReady.isPreconnected_level_cut [T2Space N] (R : IsReady h E ψ X Z d)
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ) (hΦ1 : ∀ x, ‖Φ x‖ = 1) (hΦψ : ∀ x, -d ≤ h x → Φ x = ψ x) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ m > 0, ∀ k : ℕ, ∀ G : N → ℂ,
      G = (fun x => sheetTurn h E Φ d m (ε / 4) x * edgePower h E d k x) →
      IsPreconnected {x | h x < 0 ∧ G x = -1} →
      IsPreconnected {x | cutSide h Φ ε x < 0 ∧ G x = -1} := by
  have hd := R.pos
  have hh := R.isCompactSide.contMDiff
  have hE := R.contMDiff_map
  have hE1 := R.norm_map
  have hh' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := fun x => hh.mdifferentiableAt (by simp)
  have hE' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E x := fun x => hE.mdifferentiableAt (by simp)
  have hΦ' : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) Φ x := fun x => hΦ.mdifferentiableAt (by simp)
  have hnear : ∀ {x}, -d < h x → Φ =ᶠ[𝓝 x] ψ := fun hx =>
    (hh.continuous.continuousAt.eventually_const_lt hx).mono fun y hy => hΦψ y hy.le
  have hre : ∀ x, (Φ x).re * (Φ x).re + (Φ x).im * (Φ x).im = 1 := fun x => by
    rw [← normSq_apply, normSq_eq_norm_sq, hΦ1, one_pow]
  have hg : ∀ x, normSq (Φ x - 1) = 2 - 2 * (Φ x).re := fun x => normSq_sub_one (hΦ1 x)
  obtain ⟨d₀, hd₀, hreg⟩ := exists_subset_of_le (f := fun x => |h x|) hh.continuous.abs
    (Manifold.isOpen_setOf_mfderiv_ne_zero hh) fun x hx =>
      R.isCompactSide.regular x (abs_nonpos_iff.1 hx)
  have hcre : Continuous fun x => (Φ x).re := continuous_re.comp hΦ.continuous
  have hcim : Continuous fun x => (Φ x).im := continuous_im.comp hΦ.continuous
  have hcn : Continuous fun x => normSq (Φ x - 1) := by
    simp_rw [hg]
    fun_prop
  have hcE : Continuous fun x => (E x).im := continuous_im.comp hE.continuous
  have hch := hh.continuous
  obtain ⟨η, hη, hfilm⟩ := exists_subset_of_le (f := fun x => max (normSq (Φ x - 1)) (d - h x))
    (hcn.max (continuous_const.sub hch))
    (isOpen_lt continuous_const (by fun_prop) :
      IsOpen {x | 0 < (1 + (Φ x).re) * h x + 2 * (Φ x).im * (E x).im}) fun x hx => by
      obtain ⟨h1, h2⟩ := max_le_iff.1 hx
      have h3 : Φ x = 1 := sub_eq_zero.1 (normSq_eq_zero.1 (h1.antisymm (normSq_nonneg _)))
      simp only [mem_ofPred_eq, h3, one_im, one_re, mul_zero, zero_mul, add_zero]
      linarith
  refine ⟨min (min d₀ d) (η * d), by positivity, fun ε hε hε₀ m hm k G hG h0 => ?_⟩
  have hε1 : ε ≤ d₀ := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ d := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ η * d := hε₀.trans (min_le_right _ _)
  have hδ : 0 < ε / 4 := by positivity
  have hcut : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutSide h Φ ε) := by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (2 - 2 * q.1.re) * q.2 - ε :=
      ((contDiff_const.sub (contDiff_const.mul (reCLM.contDiff.comp contDiff_fst))).mul
        contDiff_snd).sub contDiff_const
    exact (h1.contMDiff.comp (hΦ.prodMk_space hh)).congr fun x => by
      rw [cutSide, hg]
      rfl
  -- the new map
  set F := sheetTurn h E Φ d m (ε / 4)
  set w := edgePower h E d k
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F := contMDiff_sheetTurn hm hδ hh hE hΦ hΦ1
  have hF1 : ∀ x, ‖F x‖ = 1 := fun x => norm_cutMap (sheetTurn_pos hm hδ _) (hΦ1 x)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w := contMDiff_edgePower hd hh hE hE1 R.re_map
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => norm_edgePower hd (hE1 x)
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1 * q.2 := contDiff_mul
    exact hG ▸ h1.contMDiff.comp (hF.prodMk_space hw)
  have hG1 : ∀ x, ‖G x‖ = 1 := fun x => by rw [hG, norm_mul, hF1, hw1, one_mul]
  have hroot : ∀ x, 0 < normSq (cutRoot (m * -(E x).im) (m / 2 * raise (ε / 4) (h x)) (Φ x)) :=
    fun x => normSq_cutRoot_pos (mul_pos (by linarith) (raise_pos hδ)) (hΦ1 x)
  have hturn : ∀ x, 0 ≤ h x → ∀ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) G x =
      2 * m / normSq (cutRoot (m * -(E x).im) (m / 2 * raise (ε / 4) (h x)) (Φ x)) *
        (raise (ε / 4) (h x) * turnRate (fun _ => v) Φ x -
          (Φ x).im * (deriv (raise (ε / 4)) (h x) * rateAlong (fun _ => v) h x) -
          normSq (Φ x - 1) * ((E x).re * turnRate (fun _ => v) E x)) := fun x hx v => by
    rw [hG, turnRate_mul (hF.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)) (hF1 x)
      (hw1 x), turnRate_edgePower_of_nonneg hd (hh' x) (hE' x) hE1 (R.re_map x (by linarith)) hx,
      add_zero, turnRate_sheetTurn hm hδ hd hh hE hE1 hΦ hΦ1 (by linarith)]
  -- the level on the old side
  have hlevel : ∀ x, 0 ≤ h x → G x = -1 → 0 < normSq (Φ x - 1) ∧
      raise (ε / 4) (h x) * (Φ x).im = -(E x).im * normSq (Φ x - 1) := fun x hx hx1 => by
    have h1 : G x = cutMap (m * -(E x).im) (m / 2 * raise (ε / 4) (h x)) (Φ x) := by
      rw [hG]
      show F x * w x = _
      rw [show w x = 1 from edgePower_of_nonneg hd (hE1 x) hx, mul_one]
      exact sheetTurn_eq hd (by linarith)
    have h2 := congrArg Complex.im (hx1.symm.trans h1)
    have h3 := congrArg Complex.re (hx1.symm.trans h1)
    have h4 := hroot x
    rw [im_cutMap (hΦ1 x), eq_div_iff (hroot x).ne'] at h2
    rw [re_cutMap (hΦ1 x), eq_div_iff (hroot x).ne', normSq_cutRoot (hΦ1 x)] at h3
    rw [normSq_cutRoot (hΦ1 x)] at h4
    simp only [neg_im, one_im, neg_zero, zero_mul, neg_re, one_re] at h2 h3
    constructor
    · linarith
    · have h5 : 2 * m * (raise (ε / 4) (h x) * (Φ x).im - -(E x).im * normSq (Φ x - 1)) = 0 := by
        linear_combination -h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (by positivity))
  refine isPreconnected_of_descent (L := {x | G x = -1}) (U := {x | h x < 0}) (c := 0)
    hcut.continuous (isClosed_eq hGs.continuous continuous_const) ?_ fun q hq hqL hqU => ?_
  · convert h0 using 1
    ext x
    refine ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨?_, hx.2⟩, hx.1⟩⟩
    have h1 := mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (Φ x - 1)) hx.1.le
    show cutSide h Φ ε x < 0
    rw [cutSide]
    linarith
  have hq0 : 0 ≤ h q := not_lt.1 hqU
  obtain ⟨hgq, hlev⟩ := hlevel q hq0 hqL
  have hcutq : normSq (Φ q - 1) * h q < ε := by
    rw [cutSide] at hq
    linarith
  have hrate : ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) (cutSide h Φ ε) q =
      normSq (Φ q - 1) * rateAlong (fun _ => v) h q +
        2 * h q * (Φ q).im * turnRate (fun _ => v) Φ q := fun v =>
    rateAlong_cutSide (hh' q) (hΦ' q) hΦ1
  have hlin : ∀ (Ψ : N → ℂ) (a b : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)),
      turnRate (fun _ => a • v + b • v') Ψ q =
        a * turnRate (fun _ => v) Ψ q + b * turnRate (fun _ => v') Ψ q := fun Ψ a b v v' => by
    simp only [turnRate, rateAlong_add_smul_const]
    ring
  -- the film does not reach far into the old side
  have hqd : h q < d := by
    by_contra! h1
    have h2 : normSq (Φ q - 1) * d ≤ η * d :=
      ((mul_le_mul_of_nonneg_left h1 (normSq_nonneg _)).trans hcutq.le).trans hε3
    have h3 : 0 < (1 + (Φ q).re) * h q + 2 * (Φ q).im * (E q).im :=
      hfilm q (max_le (le_of_mul_le_mul_right h2 hd) (by linarith))
    rw [raise_of_le hδ (by linarith), hg] at hlev
    have h4 : (Φ q).im * ((1 + (Φ q).re) * h q + 2 * (Φ q).im * (E q).im) = 0 := by
      linear_combination (1 + (Φ q).re) * hlev + 2 * (E q).im * hre q
    have h5 : (Φ q).im = 0 := (mul_eq_zero.1 h4).resolve_right h3.ne'
    have h6 := hre q
    rw [h5, mul_zero, add_zero] at h6
    rcases mul_self_eq_one_iff.1 h6 with h7 | h7
    · rw [hg, h7] at hgq
      linarith
    · rw [h5, h7] at h3
      simp at h3
  have habs : |h q| ≤ d := abs_le.2 ⟨by linarith, hqd.le⟩
  have hX1 : rateAlong (fun _ => X q) h q = (E q).im := R.height_along q habs
  have hX2 : turnRate (fun _ => X q) Φ q = 0 :=
    (turnRate_congr (hnear (by linarith))).trans (R.sheet_along q habs)
  have hX3 : 0 < -((E q).re * turnRate (fun _ => X q) E q) := by
    have h1 : 0 < turnRate (fun _ => X q) E q := R.turn_along q hqd.le
    nlinarith [R.re_map q (by linarith)]
  have hfac : 0 < 2 * m /
      normSq (cutRoot (m * -(E q).im) (m / 2 * raise (ε / 4) (h q)) (Φ q)) :=
    div_pos (by linarith) (hroot q)
  have hyE : 0 ≤ -((Φ q).im * (E q).im) := by
    have h1 : raise (ε / 4) (h q) * -((Φ q).im * (E q).im) =
        normSq (Φ q - 1) * ((E q).im * (E q).im) := by linear_combination -(E q).im * hlev
    exact (mul_nonneg_iff_of_pos_left (raise_pos hδ)).1
      (h1 ▸ mul_nonneg hgq.le (mul_self_nonneg _))
  have hX : 0 < turnRate (fun _ => X q) G q := by
    rw [hturn q hq0, hX1, hX2]
    refine mul_pos hfac ?_
    have h1 : 0 ≤ deriv (raise (ε / 4)) (h q) * -((Φ q).im * (E q).im) :=
      mul_nonneg (monotone_raise hδ).deriv_nonneg hyE
    have h2 := mul_pos hgq hX3
    linarith
  by_cases hne : Φ q = -1
  · -- on the top of the film
    have hg4 : normSq (Φ q - 1) = 4 := by rw [hne]; norm_num [normSq_apply]
    have hE0 : (E q).im = 0 := by
      rw [hg4, hne] at hlev
      simpa using hlev
    rw [hg4] at hcutq
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) h q ≠ 0 := by
      by_contra! h1
      exact hreg q (by rw [abs_of_nonneg hq0]; linarith) (ContinuousLinearMap.ext fun v => h1 v)
    refine frequently_lt_on_fibre hGs hG1 hcut hqL (v := turnRate (fun _ => X q) G q • v +
      (-turnRate (fun _ => v) G q) • X q) (w := X q) ?_ ?_ hX.ne'
    · rw [hlin]
      ring
    · rw [hrate, rateAlong_add_smul_const, hX1, hE0, hg4, hne]
      simp [hv, hX.ne']
  · -- next to the sheet
    have hZ1 := R.edge_across q habs (by rwa [← hΦψ q (by linarith)])
    have hZ2 : rateAlong (fun _ => Z q) h q = 0 := hZ1.1
    have hZ3 : turnRate (fun _ => Z q) E q = 0 := hZ1.2
    have hZ4 : 0 < turnRate (fun _ => Z q) Φ q :=
      (R.sheet_across q (by linarith) (by rwa [← hΦψ q (by linarith)])).trans_eq
        (turnRate_congr (hnear (by linarith))).symm
    have hZ : 0 < turnRate (fun _ => Z q) G q := by
      rw [hturn q hq0, hZ2, hZ3]
      refine mul_pos hfac ?_
      have := mul_pos (raise_pos hδ (t := h q)) hZ4
      linarith
    refine frequently_lt_on_fibre hGs hG1 hcut hqL (v := turnRate (fun _ => Z q) G q • X q +
      (-turnRate (fun _ => X q) G q) • Z q) (w := X q) ?_ ?_ hX.ne'
    · rw [hlin]
      ring
    · have hy : (Φ q).im ≠ 0 := fun h1 => by
        have h2 := hre q
        rw [h1, mul_zero, add_zero] at h2
        rcases mul_self_eq_one_iff.1 h2 with h3 | h3
        · rw [hg, h3] at hgq
          linarith
        · exact hne (Complex.ext (by simpa using h3) (by simpa using h1))
      have hE0 : (E q).im ≠ 0 := fun h1 => by
        rw [h1, neg_zero, zero_mul] at hlev
        exact hy ((mul_eq_zero.1 hlev).resolve_left (raise_pos hδ).ne')
      intro h1
      rw [hrate, rateAlong_add_smul_const, hX1, hZ2, hlin, hX2] at h1
      have h2 := mul_pos (mul_pos hgq hZ) (mul_self_pos.2 hE0)
      have h3 := mul_nonneg (mul_nonneg hq0 (mul_pos hX hZ4).le) hyE
      have h4 := congrArg (· * (E q).im) h1
      simp only [zero_mul] at h4
      nlinarith

end FurtherProofs.PropertyP
