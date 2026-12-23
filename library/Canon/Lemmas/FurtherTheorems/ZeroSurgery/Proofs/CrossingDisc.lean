/-
Discs off a sheet whose rim is beside its crossing with a turned one.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FreeTurn

/-!
# Discs of a narrow cut with rim in a turned sheet

A disc in a narrow cut along a taut sheet, whose rim lies on the edge of the cut and in a turned
sheet, is enlarged by an annulus in the turned sheet until its rim lies on the sheet. As the sheet
is incompressible, a part of the crossing bounds a disc in it.

## Main results

* `FurtherTheorems.ZeroSurgery.height_pos_of_isDiscMap`
* `FurtherTheorems.ZeroSurgery.eventually_exists_disc_crossing`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The inside of a disc in a sheet is off the edge. -/
theorem height_pos_of_isDiscMap (hφ : P.IsSheet φ) {D : ℂ → N} (hD : IsDiscMap D)
    (hDs : MapsTo D (closedBall 0 1) (P.sheet φ)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < P.height (D z) := by
  refine (hDs (ball_subset_closedBall hz)).1.lt_of_ne' fun h0 => ?_
  obtain ⟨e, hze, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im)
    (hφ.transverse _ h0 (hDs (ball_subset_closedBall hz)).2) (k := 1) (by simp)
  let L : (ℝ × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq
    (show Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = Module.finrank ℝ ℂ by simp)
  set U : Set ℂ := ball 0 1 ∩ D ⁻¹' e.source
  have hU : IsOpen U :=
    (hD.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball e.open_source
  have hval : ∀ v ∈ U, (e (D v)).1 = (P.height (D v), 0) := fun v hv => by
    rw [he _ hv.2, (hDs (ball_subset_closedBall hv.1)).2, Complex.one_im]
  let q : ℂ → ℂ := fun v => L ((e (D v)).1.1, (e (D v)).2)
  have hq : ContinuousOn q U := L.continuous.comp_continuousOn
    ((continuous_fst.comp continuous_fst |>.prodMk continuous_snd).comp_continuousOn
      (e.continuousOn.comp (hD.continuousOn.mono (inter_subset_left.trans ball_subset_closedBall))
        fun v hv => hv.2))
  have hqi : InjOn q U := fun a ha b hb h => by
    have h' := Prod.ext_iff.1 (L.injective h)
    refine hD.injOn (ball_subset_closedBall ha.1) (ball_subset_closedBall hb.1)
      (e.injOn ha.2 hb.2 (Prod.ext ?_ h'.2))
    have h1 := h'.1
    rw [hval a ha, hval b hb] at h1 ⊢
    exact Prod.ext h1 rfl
  have hopen := isOpen_image_of_continuousOn_injOn hU hq hqi
  have hmem : q z ∈ q '' U := mem_image_of_mem q ⟨hz, hze⟩
  -- the height would take negative values
  let γ : ℝ → ℂ := fun t => L ((e (D z)).1.1 - t, (e (D z)).2)
  have hγ : Continuous γ := by fun_prop
  obtain ⟨t, ht, ht0⟩ : ∃ t > (0 : ℝ), γ t ∈ q '' U := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ q '' U := nhdsWithin_le_nhds
      (hγ.continuousAt.eventually_mem (hopen.mem_nhds (by simpa [γ] using hmem)))
    exact ((h.and self_mem_nhdsWithin).exists).imp fun t h => ⟨h.2, h.1⟩
  obtain ⟨v, hv, hvt⟩ := ht0
  have h1 := (Prod.ext_iff.1 (L.injective hvt)).1
  simp only [hval v hv, hval z ⟨hz, hze⟩, h0] at h1
  linarith [(hDs (ball_subset_closedBall hv.1)).1]

/-- The gauge of a cut is the square of this function of the value and the height, which changes
its sign across the sheet. -/
private def cutRoot (z : ℂ) (η : ℝ) : ℝ := z.im * √(2 * η / (1 + z.re))

private theorem cutRoot_sq {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) {η : ℝ} (hη : 0 ≤ η) :
    cutRoot z η ^ 2 = Complex.normSq (z - 1) * η := by
  have hs := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz] at hs
  rw [cutRoot, mul_pow, Real.sq_sqrt (by positivity), Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  field_simp
  linear_combination η * (z.re - 1) * hs

private theorem contDiffAt_cutRoot {p : ℂ × ℝ} (hre : 0 < p.1.re) (hη : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => cutRoot p.1 p.2) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.re) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.im) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).contDiff.contDiffAt
  have h3 : 1 + p.1.re ≠ 0 := by positivity
  have h4 : 2 * p.2 / (1 + p.1.re) ≠ 0 := by positivity
  unfold cutRoot
  fun_prop (disch := assumption)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Off the edge, where the sheet meets the turned one, the root of the gauge and the imaginary part
of the turned map are independent. -/
private theorem surjective_crossing {v : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v) {x : N} (hx : 0 < P.height x) (h1 : φ x = 1) {k : ℤ}
    (hk : v x = k) (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, v y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (cutRoot (φ y) (P.height y), (Sutured.turn φ v y).im)) x) := by
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x :=
    (hf x).mdifferentiableAt (by simp)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ
  have hh := P.isCompactSide.contMDiff
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x
  -- the factor of the root
  have hroot : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => √(2 * P.height y / (1 + (φ y).re))) x := by
    have hb : DifferentiableAt ℝ (fun p : ℂ × ℝ => p.1.re) (φ x, P.height x) :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).differentiableAt
    have h2 : 1 + (φ x, P.height x).1.re ≠ 0 := by norm_num [h1]
    have h3 : 2 * (φ x, P.height x).2 / (1 + (φ x, P.height x).1.re) ≠ 0 := by
      norm_num [h1, hx.ne']
    have h : DifferentiableAt ℝ (fun p : ℂ × ℝ => √(2 * p.2 / (1 + p.1.re))) (φ x, P.height x) := by
      fun_prop (disch := assumption)
    exact MDifferentiableAt.comp x (f := fun y => (φ y, P.height y)) (I' := 𝓘(ℝ, ℂ × ℝ))
      (g := fun p : ℂ × ℝ => √(2 * p.2 / (1 + p.1.re))) h.mdifferentiableAt
      (hd (hφ.prodMk_space hh))
  have hm := (hd him).hasMFDerivAt.mul hroot.hasMFDerivAt
  have hT := hasMFDerivAt_turn_im (hd hφ) h1 hk (hd him).hasMFDerivAt (hd hv).hasMFDerivAt
  intro w
  obtain ⟨z, hz⟩ := hs (((show ℝ × ℝ from w).1 / √(P.height x),
    ((show ℝ × ℝ from w).2 - (show ℝ × ℝ from w).1 / √(P.height x)) / (2 * π)) : ℝ × ℝ)
  have e := (mfderiv_pair_apply (hd him) (hd hv) z).symm.trans hz
  have eA : A z = (show ℝ × ℝ from w).1 / √(P.height x) := congrArg Prod.fst e
  have eB : B z = ((show ℝ × ℝ from w).2 - (show ℝ × ℝ from w).1 / √(P.height x)) / (2 * π) :=
    congrArg Prod.snd e
  refine ⟨z, (mfderiv_pair_apply hm.mdifferentiableAt hT.mdifferentiableAt z).trans
    (Prod.ext ?_ ?_)⟩
  · refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) hm.mfderiv).trans ?_
    have e3 : √(2 * P.height x / (1 + (φ x).re)) = √(P.height x) := by
      rw [h1, Complex.one_re, one_add_one_eq_two, mul_div_cancel_left₀ _ two_ne_zero]
    have e4 : √(P.height x) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    show (φ x).im * _ + √(2 * P.height x / (1 + (φ x).re)) * A z = (show ℝ × ℝ from w).1
    rw [e3, eA, h1, Complex.one_im, zero_mul, zero_add, mul_div_cancel₀ _ e4]
  · refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) hT.mfderiv).trans ?_
    show A z + 2 * π * B z = _
    rw [eA, eB]
    field_simp
    ring

variable [T2Space N] [SigmaCompactSpace N]

/-- **Discs beside a crossing.**  If a disc in a narrow cut has its rim on the edge of the cut and
in a turned sheet, then part of the crossing of the two sheets bounds a disc in the first. -/
theorem eventually_exists_disc_crossing (hN : IsOrientableManifold 3 N) (h : P.IsTautCut φ)
    {v : N → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ x ∈ P.sheet φ, ∀ k : ℤ, v x = k →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, v y)) x))
    (hgap : ∀ x ∈ P.sheet φ, P.height x = ρ → Sutured.turn φ v x ≠ 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D : ℂ → N, IsDiscMap D →
      MapsTo D (closedBall 0 1) {x | 0 ≤ P.cutHeight φ δ x} →
      MapsTo D (sphere 0 1)
        {x | P.cutHeight φ δ x = 0 ∧ ρ ≤ P.height x ∧ Sutured.turn φ v x = 1} →
      ∃ D', IsDiscMap D' ∧ MapsTo D' (closedBall 0 1) (P.sheet φ) ∧
        MapsTo D' (closedBall 0 1) {x | 0 < P.height x} ∧
        ∀ z ∈ sphere (0 : ℂ) 1, ρ < P.height (D' z) ∧ ∃ k : ℤ, v (D' z) = k := by
  have hφ := h.isSheet
  have hφc := hφ.contMDiff.continuous
  have hhc := P.continuous_height
  have hT := contMDiff_turn hφ.contMDiff hv
  have hnT : ∀ x, 0 ≤ P.height x → ‖Sutured.turn φ v x‖ = 1 := fun x hx => by
    rw [Sutured.turn, norm_mul, Circle.norm_coe, mul_one, hφ.norm_eq_one x hx]
  have hre1 : ∀ z : ℂ, ‖z‖ = 1 → 0 < z.re → z.im = 0 → z = 1 := fun z hz hr hi => by
    have h1 := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hz, hi] at h1
    exact Complex.ext (by rw [Complex.one_re]; nlinarith) hi
  set G : N → ℝ × ℝ := fun x => (cutRoot (φ x) (P.height x), (Sutured.turn φ v x).im)
  set W : Set N := {x | ρ < P.height x ∧ 0 < (φ x).re ∧ 0 < (Sutured.turn φ v x).re}
  have hW : IsOpen W := (isOpen_lt continuous_const hhc).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hφc)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hT.continuous)))
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G W := fun x hx =>
    (((contDiffAt_cutRoot (p := (φ x, P.height x)) hx.2.1 (hρ.trans hx.1)).contMDiffAt.comp x
      (hφ.contMDiff.prodMk_space P.isCompactSide.contMDiff x)).prodMk_space
      (Complex.imCLM.contDiff.contMDiff.comp hT x)).contMDiffWithinAt
  -- the crossing
  set C : Set N := {x | ρ ≤ P.height x ∧ φ x = 1 ∧ Sutured.turn φ v x = 1}
  have hCG : C = {x | x ∈ W ∧ (0 : ℝ) ≤ 1 ∧ G x = 0} := by
    refine Set.ext fun x => ⟨fun hx => ⟨⟨hx.1.lt_of_ne fun h0 =>
      hgap x ⟨(hρ.trans_le hx.1).le, hx.2.1⟩ h0.symm hx.2.2, by simp [hx.2.1], by simp [hx.2.2]⟩,
      zero_le_one, Prod.ext (by simp [G, cutRoot, hx.2.1]) (by simp [G, hx.2.2])⟩,
      fun ⟨hx, _, h0⟩ => ?_⟩
    have hx0 := hρ.trans hx.1
    refine ⟨hx.1.le, hre1 _ (hφ.norm_eq_one x hx0.le) hx.2.1 ?_,
      hre1 _ (hnT x hx0.le) hx.2.2 (congrArg Prod.snd h0)⟩
    have h1 := hx.2.1
    exact (mul_eq_zero.1 (congrArg Prod.fst h0)).resolve_right (Real.sqrt_pos.2 (by positivity)).ne'
  have hCc : IsCompact C := P.isCompact_side.of_isClosed_subset
    ((isClosed_le continuous_const hhc).inter ((isClosed_eq hφc continuous_const).inter
      (isClosed_eq hT.continuous continuous_const))) fun x hx => hρ.le.trans hx.1
  obtain ⟨O, hO, hCO, hOW, r, hr, hbox⟩ := exists_productBox (C := C) (G := G)
    (f := fun _ => (1 : ℝ)) hW hG contMDiffOn_const hCG hCc (fun x hx => by
      obtain ⟨k, hk⟩ := (turn_eq_one_iff hx.2.1).1 hx.2.2
      exact surjective_crossing hφ.contMDiff hv (hρ.trans_le hx.1) hx.2.1 hk
        (hc x ⟨(hρ.trans_le hx.1).le, hx.2.1⟩ k hk)) fun _ _ h => absurd h one_ne_zero
  obtain ⟨e, he, -, -⟩ := hbox r ⟨hr, le_rfl⟩
  have hsq : ∀ x ∈ O, (G x).1 ^ 2 = Piece.cutGauge φ x * P.height x := fun x hx =>
    have hx' := hOW hx
    cutRoot_sq (hφ.norm_eq_one x (hρ.trans hx'.1).le) hx'.2.1 (hρ.trans hx'.1).le
  -- on the edge of a narrow cut the turned sheet is near the crossing
  set K : Set N := {x | ρ ≤ P.height x ∧ Sutured.turn φ v x = 1} \ O
  have hK : IsCompact K := (P.isCompact_side.of_isClosed_subset
    ((isClosed_le continuous_const hhc).inter (isClosed_eq hT.continuous continuous_const))
    fun x hx => hρ.le.trans hx.1).diff hO
  have h0 : (0 : ℝ) ∉ (fun x => Piece.cutGauge φ x * P.height x) '' K := by
    rintro ⟨x, ⟨hx, hxO⟩, hx0⟩
    exact hxO (hCO ⟨hx.1, sub_eq_zero.1 (Complex.normSq_eq_zero.1
      ((mul_eq_zero.1 hx0).resolve_right (hρ.trans_le hx.1).ne')), hx.2⟩)
  have hgc : Continuous fun x => Piece.cutGauge φ x * P.height x :=
    (Complex.continuous_normSq.comp (hφc.sub continuous_const)).mul hhc
  filter_upwards [nhdsWithin_le_nhds ((hK.image hgc).isClosed.isOpen_compl.mem_nhds h0),
    Ioo_mem_nhdsGT (sq_pos_of_pos hr)] with δ hδK hδ D hD hm hrim
  have hval : ∀ ζ ∈ sphere (0 : ℂ) 1, Piece.cutGauge φ (D ζ) * P.height (D ζ) = δ := fun ζ hζ =>
    sub_eq_zero.1 (hrim hζ).1
  have hDO : ∀ ζ ∈ sphere (0 : ℂ) 1, D ζ ∈ O := fun ζ hζ => by_contra fun h' =>
    hδK ⟨D ζ, ⟨⟨(hrim hζ).2.1, (hrim hζ).2.2⟩, h'⟩, hval ζ hζ⟩
  obtain ⟨p, hp, hpc⟩ : ∃ p : ℝ, p ^ 2 = δ ∧ ∀ ζ ∈ sphere (0 : ℂ) 1, (G (D ζ)).1 = p := by
    rcases (isPreconnected_sphere (by simp [Complex.rank_real_complex])
      (0 : ℂ) 1).eq_or_eq_neg_of_sq_eq (f := fun ζ => (G (D ζ)).1) (g := fun _ => √δ)
      (continuous_fst.comp_continuousOn (hG.continuousOn.comp
        (hD.continuousOn.mono sphere_subset_closedBall) fun ζ hζ => hOW (hDO ζ hζ)))
      continuousOn_const (fun ζ hζ => (hsq _ (hDO ζ hζ)).trans
        ((hval ζ hζ).trans (Real.sq_sqrt hδ.1.le).symm)) (fun _ => (Real.sqrt_pos.2 hδ.1).ne')
      with h' | h'
    · exact ⟨√δ, Real.sq_sqrt hδ.1.le, h'⟩
    · exact ⟨-√δ, by rw [neg_sq, Real.sq_sqrt hδ.1.le], h'⟩
  have hp0 : p ≠ 0 := fun h' => hδ.1.ne' (by rw [← hp, h', sq, mul_zero])
  have hpr : |p| < r := abs_lt_of_sq_lt_sq (hp.trans_lt hδ.2) hr.le
  -- the annulus in the turned sheet
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) * p, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := fun t ht => by
    refine mem_ball_zero_iff.2 (max_lt ?_ (by simpa using hr))
    refine lt_of_le_of_lt ?_ hpr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
    exact mul_le_of_le_one_left (abs_nonneg p) (by linarith [ht.1])
  have hbase : ∀ ζ ∈ sphere (0 : ℂ) 1, G (D ζ) = (p, 0) := fun ζ hζ =>
    Prod.ext (hpc ζ hζ) (by simp [G, (hrim hζ).2.2])
  have hin : ∀ ζ ∈ sphere (0 : ℂ) 1, D ζ ∈ O ∧ (0 : ℝ) ≤ 1 ∧ G (D ζ) ∈ ball (0 : ℝ × ℝ) r :=
    fun ζ hζ => ⟨hDO ζ hζ, zero_le_one, by
      have h' := hball 0 ⟨le_rfl, zero_le_one⟩
      rwa [sub_zero, one_mul, ← hbase ζ hζ] at h'⟩
  let a : sphere (0 : ℂ) 1 × Icc (0 : ℝ) 1 → N := fun q =>
    (e.symm ((e ⟨D q.1, hin q.1 q.1.2⟩).1, ⟨((1 - q.2) * p, 0), hball q.2 q.2.2⟩)).1
  have ha : Continuous a := by
    refine continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.prodMk
      (continuous_fst.comp (e.continuous.comp (Continuous.subtype_mk
        (hD.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
          fun q => sphere_subset_closedBall q.1.2) _))) (Continuous.subtype_mk ?_ _)))
    fun_prop
  have haO : ∀ q, a q ∈ O := fun q => (e.symm _).2.1
  have haG : ∀ q, G (a q) = ((1 - q.2) * p, 0) := fun q => by
    rw [← he, e.apply_symm_apply]
  have hai : Injective a := fun q q' h' => by
    have h1 : (1 - (q.2 : ℝ)) * p = (1 - q'.2) * p := by
      simpa [haG] using congrArg (fun x => (G x).1) h'
    have h2 : q.2 = q'.2 := Subtype.ext (by linarith [mul_right_cancel₀ hp0 h1])
    have h3 := congrArg Prod.fst (e.symm.injective (Subtype.ext h'))
    have h4 : D q.1 = D q'.1 := congrArg Subtype.val (e.injective (Prod.ext h3 (Subtype.ext (by
      rw [he, he]
      exact (hbase _ q.1.2).trans (hbase _ q'.1.2).symm))))
    exact Prod.ext (Subtype.ext (hD.injOn (sphere_subset_closedBall q.1.2)
      (sphere_subset_closedBall q'.1.2) h4)) h2
  classical
  let A : ℂ → ℝ → N := fun ζ t =>
    if h : ζ ∈ sphere (0 : ℂ) 1 ∧ t ∈ Icc (0 : ℝ) 1 then a (⟨ζ, h.1⟩, ⟨t, h.2⟩) else D ζ
  have hA : ∀ ζ (hζ : ζ ∈ sphere (0 : ℂ) 1) t (ht : t ∈ Icc (0 : ℝ) 1),
      A ζ t = a (⟨ζ, hζ⟩, ⟨t, ht⟩) := fun ζ hζ t ht => dif_pos ⟨hζ, ht⟩
  have hAG : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      A ζ t ∈ O ∧ G (A ζ t) = ((1 - t) * p, 0) := fun ζ hζ t ht => by
    rw [hA ζ hζ t ht]
    exact ⟨haO _, haG _⟩
  have hDδ : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ Piece.cutGauge φ (D z) * P.height (D z) :=
    fun z hz => sub_nonneg.1 (hm hz)
  have ha' : Continuous fun q : ↥(sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      a (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩) := ha.comp (by fun_prop)
  obtain ⟨f, hf, hfr, hfm⟩ := hD.exists_extend_annulus (A := A)
    (continuousOn_iff_continuous_domRestrict.2 (ha'.congr fun q => (hA _ q.2.1 _ q.2.2).symm))
    (fun q hq q' hq' h' => by
      have h1 := hai ((hA _ hq.1 _ hq.2).symm.trans (h'.trans (hA _ hq'.1 _ hq'.2)))
      exact Prod.ext (congrArg (fun w => (w.1 : ℂ)) h1) (congrArg (fun w => (w.2 : ℝ)) h1))
    (fun ζ hζ => by
      rw [hA ζ hζ 0 ⟨le_rfl, zero_le_one⟩]
      refine congrArg Subtype.val (e.symm_apply_eq.2 (show ((e ⟨D ζ, hin ζ hζ⟩).1,
        ⟨((1 - (0 : ℝ)) * p, (0 : ℝ)), hball 0 ⟨le_rfl, zero_le_one⟩⟩) = e ⟨D ζ, hin ζ hζ⟩ from
          Prod.ext rfl (Subtype.ext ?_)))
      exact (show ((1 - (0 : ℝ)) * p, (0 : ℝ)) = (p, 0) by rw [sub_zero, one_mul]).trans
        ((he _).trans (hbase ζ hζ)).symm)
    (fun ζ hζ t ht ⟨z, hz, hzA⟩ => by
      have h1 := hAG ζ hζ t ⟨ht.1.le, ht.2⟩
      have h2 := hsq _ h1.1
      have h3 := hDδ z hz
      rw [hzA, ← h2, h1.2, mul_pow, hp] at h3
      have h4 : (1 - t) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      nlinarith [hδ.1])
  have hfC : ∀ z ∈ sphere (0 : ℂ) 1, f z ∈ C := fun z hz => by
    have h1 := hAG z hz 1 ⟨zero_le_one, le_rfl⟩
    rw [hfr z hz]
    exact hCG.symm.subset ⟨hOW h1.1, zero_le_one, by rw [h1.2, sub_self, zero_mul]; rfl⟩
  have hpos : ∀ x, 0 < Piece.cutGauge φ x * P.height x → 0 < P.height x ∧ φ x ≠ 1 := fun x hx =>
    ⟨pos_of_mul_pos_right hx (Complex.normSq_nonneg _), fun h' => by
      rw [Piece.cutGauge, h', sub_self, map_zero, zero_mul] at hx
      exact lt_irrefl _ hx⟩
  obtain ⟨D', hD', hDs, hDr⟩ := h.exists_disc_sheet hN hf (fun z hz => by
      rcases hfm z hz with ⟨w, hw, hwz⟩ | ⟨ζ, hζ, t, ht, hz', -⟩
      · exact hwz ▸ (hpos _ (hδ.1.trans_le (hDδ w hw))).1
      · exact hz' ▸ hρ.trans (hOW (hAG ζ hζ t ht).1).1)
    (fun z hz hzs => by
      rcases hfm z (ball_subset_closedBall hz) with ⟨w, hw, hwz⟩ | ⟨ζ, hζ, t, ht, hz', ht1⟩
      · exact (hpos _ (hδ.1.trans_le (hDδ w hw))).2 (hwz ▸ hzs.2)
      · have h1 := congrArg Prod.fst (hAG ζ hζ t ht).2
        have h2 : (1 - t) * p = 0 := h1.symm.trans (by simp [G, cutRoot, ← hz', hzs.2])
        exact hp0 ((mul_eq_zero.1 h2).resolve_left (sub_pos.2 (ht1 hz)).ne'))
    fun z hz => ⟨(hρ.trans_le (hfC z hz).1).le, (hfC z hz).2.1⟩
  have hrimC : ∀ z ∈ sphere (0 : ℂ) 1, D' z ∈ C := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hDr.subset (mem_image_of_mem D' hz)
    exact hwz ▸ hfC w hw
  refine ⟨D', hD', hDs, fun z hz => ?_, fun z hz => ⟨(hCG.subset (hrimC z hz)).1.1,
    (turn_eq_one_iff (hrimC z hz).2.1).1 (hrimC z hz).2.2⟩⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact height_pos_of_isDiscMap hφ hD' hDs (mem_ball_zero_iff.2 h1)
  · exact hρ.trans_le (hrimC z (mem_sphere_zero_iff_norm.2 h1)).1

end FurtherTheorems.ZeroSurgery

end
