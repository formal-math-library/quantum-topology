/-
Small changes along the middle line of a box, realised by isotopies with small support.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Moves along the middle line of a box

A map of space that fixes the middle line of the box, differs from the identity only away from the
ends of the line, and has derivative near the identity along it, agrees near the line with the
last map of an isotopy supported in any given neighbourhood of the part of the line where it
moves.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Exact.IsMoveIn O Φ`: an isotopy with compact support in `O`.
* `FieldTheoryResults.SurgeryHQFT.Exact.midLine`: the middle line of the box.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.exists_isMoveIn_perturb`: the moves.
-/

open Set Filter Function Metric IsotopyExtension
open scoped ContDiff Topology NNReal

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

section Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An ambient isotopy that is the identity outside a compact subset of `O`. -/
def IsMoveIn (O : Set E) (Φ : ℝ → E → E) : Prop :=
  IsAmbientIsotopyRel ∅ Φ ∧ ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ u, ∀ x ∉ K, Φ u x = x

namespace IsMoveIn

variable {O O' : Set E} {Φ Φ' : ℝ → E → E}

/-- The constant isotopy moves nothing. -/
theorem refl (O : Set E) : IsMoveIn O fun _ x => x :=
  ⟨IsAmbientIsotopyRel.refl ∅, ∅, isCompact_empty, empty_subset O, fun _ _ _ => rfl⟩

/-- A move in a smaller set is one in a larger set. -/
theorem mono (h : IsMoveIn O Φ) (hO : O ⊆ O') : IsMoveIn O' Φ := by
  obtain ⟨h₁, K, hK, hKO, h⟩ := h
  exact ⟨h₁, K, hK, hKO.trans hO, h⟩

/-- Moves compose stage by stage. -/
theorem comp (h : IsMoveIn O Φ) (h' : IsMoveIn O Φ') : IsMoveIn O fun u x => Φ' u (Φ u x) := by
  obtain ⟨h₁, K, hK, hKO, hKx⟩ := h
  obtain ⟨h₁', K', hK', hK'O, hK'x⟩ := h'
  refine ⟨h₁.comp h₁', K ∪ K', hK.union hK', union_subset hKO hK'O, fun u x hx => ?_⟩
  simp only [mem_union, not_or] at hx
  dsimp only
  rw [hKx u x hx.1, hK'x u x hx.2]

/-- Outside its set a move is the identity. -/
theorem eq_self (h : IsMoveIn O Φ) {x : E} (hx : x ∉ O) (u : ℝ) : Φ u x = x := by
  obtain ⟨-, K, -, hKO, hKx⟩ := h
  exact hKx u x fun hK => hx (hKO hK)

/-- A move can be undone by a move. -/
theorem exists_reverse (h : IsMoveIn O Φ) :
    ∃ Ψ : ℝ → E → E, IsMoveIn O Ψ ∧ (∀ x, Ψ 1 (Φ 1 x) = x) ∧ ∀ x, Φ 1 (Ψ 1 x) = x := by
  obtain ⟨h₁, K, hK, hKO, hKx⟩ := h
  obtain ⟨⟨G, hG, hl, hr⟩, -⟩ := h₁.2.2 1
  have hGx : ∀ x ∉ K, G x = x := fun x hx => by
    conv_lhs => rw [← hKx 1 x hx]
    exact hl x
  refine ⟨fun u x => Φ (1 - u) (G x), ⟨⟨h₁.1.comp (g := fun p : ℝ × E => Φ p.1 p.2)
    (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk (hG.comp contDiff_snd)), fun x => ?_, fun u => ⟨?_, by simp, mapsTo_empty _ _,
      fun _ _ => notMem_empty _⟩⟩, K, hK, hKO, fun u x hx => ?_⟩, fun x => ?_, fun x => ?_⟩
  · simp only [sub_zero]
    exact hr x
  · obtain ⟨⟨F, hF, hFl, hFr⟩, -⟩ := h₁.2.2 (1 - u)
    refine ⟨Φ 1 ∘ F, (h₁.1.comp (contDiff_prodMk_right 1)).comp hF, fun x => ?_, fun x => ?_⟩
    · show Φ 1 (F (Φ (1 - u) (G x))) = x
      rw [hFl, hr]
    · show Φ (1 - u) (G (Φ 1 (F x))) = x
      rw [hl, hFr]
  · dsimp only
    rw [hGx x hx, hKx _ x hx]
  · simp only [sub_self]
    rw [hl, h₁.2.1]
  · simp only [sub_self]
    rw [h₁.2.1, hr]

end IsMoveIn

/-- A map with compact support and derivative of norm at most `1 / 2` is the displacement of a
move. -/
theorem exists_isMoveIn_id_add [FiniteDimensional ℝ E] {O K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ O) {g : E → E} (hg : ContDiff ℝ ∞ g) (hgK : ∀ x ∉ K, g x = 0)
    (hsmall : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) :
    ∃ Φ : ℝ → E → E, IsMoveIn O Φ ∧ ∀ x, Φ 1 x = x + g x := by
  let τ : ℝ → ℝ := Real.smoothTransition
  refine ⟨fun u x => x + (fun p : ℝ × E => p.1 • g p.2) (τ u, x), ⟨?_, K, hK, hKO, fun u x hx => ?_⟩,
    fun x => ?_⟩
  · refine isAmbientIsotopyRel_id_add isClosed_empty (contDiff_fst.smul (hg.comp contDiff_snd))
      Real.smoothTransition.contDiff (fun x => ?_) (fun _ x hx => by simp at hx) fun u x => ?_
    · simp [τ, Real.smoothTransition.zero]
    · rw [← NNReal.coe_le_coe, coe_nnnorm]
      show ‖fderiv ℝ (fun y => τ u • g y) x‖ ≤ _
      rw [fderiv_fun_const_smul ((hg.differentiable (by simp)) x), norm_smul]
      calc ‖τ u‖ * ‖fderiv ℝ g x‖ ≤ 1 * (1 / 2) := by
            refine mul_le_mul ?_ (hsmall x) (norm_nonneg _) zero_le_one
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg u)]
            exact Real.smoothTransition.le_one u
        _ = (((1 / 2 : ℝ≥0)) : ℝ) := by simp
  · simp [hgK x hx]
  · simp [τ, Real.smoothTransition.one]

end Move

/-- The middle line of the box, run upwards. -/
def midLine (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, t, 0)

/-- The place in the cross-section of a point of the box, from the middle line. -/
def sectionPos (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - 1 / 2, q.2.2)

/-- The middle line is continuous. -/
theorem continuous_midLine : Continuous midLine := by unfold midLine; fun_prop

/-- The place in the cross-section is smooth. -/
theorem contDiff_sectionPos : ContDiff ℝ ∞ sectionPos := by unfold sectionPos; fun_prop

/-- The distance from the middle line is that in the cross-section. -/
theorem dist_midLine (q : ℝ × ℝ × ℝ) : dist q (midLine q.2.1) = ‖sectionPos q‖ := by
  simp [dist_eq_norm, midLine, sectionPos, Prod.norm_def]

/-- The closed tube of radius `r` about the middle line over `[a, b]`. -/
def lineTube (r a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ‖sectionPos q‖ ≤ r ∧ q.2.1 ∈ Icc a b}

/-- The tube is compact. -/
theorem isCompact_lineTube (r a b : ℝ) : IsCompact (lineTube r a b) := by
  refine ((isCompact_Icc (a := 1 / 2 - r) (b := 1 / 2 + r)).prod ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := -r) (b := r)))).of_isClosed_subset
    ((isClosed_le contDiff_sectionPos.continuous.norm continuous_const).inter
      (isClosed_Icc.preimage (by fun_prop))) fun q hq => ?_
  have h := hq.1
  rw [sectionPos, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, abs_le,
    abs_le] at h
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, hq.2, h.2.1, h.2.2⟩

/-- A set open about the middle line contains a tube about it. -/
theorem exists_lineTube_subset {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) {a b : ℝ}
    (h : ∀ t ∈ Icc a b, midLine t ∈ O) : ∃ r > 0, lineTube r a b ⊆ O := by
  obtain ⟨r, hr, hsub⟩ := ((isCompact_Icc (a := a) (b := b)).image
    continuous_midLine).exists_cthickening_subset_open hO (image_subset_iff.2 h)
  exact ⟨r, hr, fun q hq => hsub (mem_cthickening_of_dist_le q (midLine q.2.1) r _
    (mem_image_of_mem _ hq.2) ((dist_midLine q).le.trans hq.1))⟩

/-- A bump in the cross-section. -/
def sectionBump : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cutoff about the middle line of radius `r`. -/
def lineCutoff (r : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  sectionBump (r⁻¹ • sectionPos q)

/-- The cutoff is smooth. -/
theorem contDiff_lineCutoff (r : ℝ) : ContDiff ℝ ∞ (lineCutoff r) :=
  sectionBump.contDiff.comp (contDiff_sectionPos.const_smul r⁻¹)

/-- The cutoff is `1` near the line and `0` outside the tube. -/
theorem lineCutoff_spec {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ × ℝ) :
    (‖sectionPos q‖ ≤ r / 2 → lineCutoff r q = 1) ∧ (r ≤ ‖sectionPos q‖ → lineCutoff r q = 0) := by
  refine ⟨fun h => sectionBump.one_of_mem_closedBall ?_, fun h => sectionBump.zero_of_le_dist ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_le_iff₀ hr]
    show ‖sectionPos q‖ ≤ r * (1 / 2)
    linarith
  · rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, le_inv_mul_iff₀ hr]
    show r * 1 ≤ ‖sectionPos q‖
    linarith

/-- The derivative of the cutoff is bounded by a constant over the radius. -/
theorem exists_norm_fderiv_lineCutoff :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ q, ‖fderiv ℝ (lineCutoff r) q‖ ≤ C / r := by
  obtain ⟨C, hC⟩ := (sectionBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((sectionBump.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun r hr q => ?_⟩
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp only [P, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', comp_apply, one_mul,
      Prod.norm_def]
    exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have hs : HasFDerivAt sectionPos P q := by
    have e : sectionPos = fun x => P x - (1 / 2, 0) := funext fun x => by simp [sectionPos, P]
    rw [e]
    exact P.hasFDerivAt.sub_const _
  have h : HasFDerivAt (lineCutoff r)
      ((fderiv ℝ sectionBump (r⁻¹ • sectionPos q)).comp (r⁻¹ • P)) q :=
    (((sectionBump.contDiff (n := 1)).differentiable one_ne_zero) _).hasFDerivAt.comp q
      (hs.const_smul r⁻¹)
  rw [h.fderiv]
  calc _ ≤ ‖fderiv ℝ sectionBump (r⁻¹ • sectionPos q)‖ * ‖r⁻¹ • P‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * r⁻¹ := by
        refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) hP
    _ = C / r := (div_eq_mul_inv C r).symm

/-- **Small changes along the middle line.** -/
theorem exists_isMoveIn_perturb :
    ∃ η > (0 : ℝ), ∀ (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (N O : Set (ℝ × ℝ × ℝ)) (δ : ℝ), 0 < δ →
      IsOpen N → (∀ t ∈ Icc (0 : ℝ) 1, midLine t ∈ N) → ContDiffOn ℝ ∞ f N →
      (∀ t ∈ Icc (0 : ℝ) 1, f (midLine t) = 0 ∧ ‖fderiv ℝ f (midLine t)‖ ≤ η) →
      (∀ q ∈ N, q.2.1 ∉ Icc δ (1 - δ) → f q = 0) →
      IsOpen O → (∀ t ∈ Icc δ (1 - δ), midLine t ∈ O) →
      ∃ Φ, IsMoveIn O Φ ∧ ∀ᶠ q in 𝓝ˢ (midLine '' Icc 0 1), Φ 1 q = q + f q := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_lineCutoff
  set η : ℝ := 1 / (4 * (1 + C)) with hηdef
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun f N O δ hδ hN hNl hf hf0 hfend hO hOl => ?_⟩
  have hfc : ContinuousOn (fderiv ℝ f) N := hf.continuousOn_fderiv_of_isOpen hN (by simp)
  set M := N ∩ fderiv ℝ f ⁻¹' {A | ‖A‖ < 2 * η} with hM
  have hMo : IsOpen M := hfc.isOpen_inter_preimage hN (isOpen_lt continuous_norm continuous_const)
  obtain ⟨d, hd, hdM⟩ := exists_lineTube_subset hMo (a := 0) (b := 1) fun t ht =>
    ⟨hNl t ht, (hf0 t ht).2.trans_lt (by linarith)⟩
  obtain ⟨d', hd', hdO⟩ := exists_lineTube_subset hO hOl
  set R := min d (min d' δ) with hR
  have hR0 : 0 < R := lt_min hd (lt_min hd' hδ)
  set r := R / 2 with hr
  have hr0 : 0 < r := by positivity
  set T := lineTube r δ (1 - δ) with hT
  have hTc : IsCompact T := isCompact_lineTube _ _ _
  set B := {q : ℝ × ℝ × ℝ | ‖sectionPos q‖ < R ∧ q.2.1 ∈ Ioo (δ - R) (1 - δ + R)} with hB
  have hBo : IsOpen B := (isOpen_lt contDiff_sectionPos.continuous.norm continuous_const).inter
    (isOpen_Ioo.preimage (by fun_prop))
  have hRd : R ≤ d ∧ R ≤ d' ∧ R ≤ δ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hBM : B ⊆ M := fun q hq => hdM
    ⟨(hq.1.trans_le hRd.1).le, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hTB : T ⊆ B := fun q hq =>
    ⟨hq.1.trans_lt (by linarith), by linarith [hq.2.1], by linarith [hq.2.2]⟩
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := T.indicator fun q => lineCutoff r q • f q with hg
  have hgB : ∀ q ∈ B, g q = lineCutoff r q • f q := fun q hq => by
    by_cases hqT : q ∈ T
    · simp [hg, hqT]
    · rw [hg, indicator_of_notMem hqT]
      by_cases h1 : ‖sectionPos q‖ ≤ r
      · rw [hfend q (hBM hq).1 fun h2 => hqT ⟨h1, h2⟩, smul_zero]
      · rw [(lineCutoff_spec hr0 q).2 (not_le.1 h1).le, zero_smul]
  have hgT : ∀ q ∉ T, g q = 0 := fun q hq => indicator_of_notMem hq _
  have hcf : ContDiffOn ℝ ∞ (fun q => lineCutoff r q • f q) B :=
    (contDiff_lineCutoff r).contDiffOn.smul (hf.mono fun q hq => (hBM hq).1)
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ T
    · exact ((hcf q (hTB hq)).contDiffAt (hBo.mem_nhds (hTB hq))).congr_of_eventuallyEq
        (eventually_of_mem (hBo.mem_nhds (hTB hq)) hgB)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hTc.isClosed.isOpen_compl.mem_nhds hq) hgT)
  have hBconv : Convex ℝ B := by
    have e : B = {q : ℝ × ℝ × ℝ | ‖sectionPos q‖ < R} ∩ {q | q.2.1 ∈ Ioo (δ - R) (1 - δ + R)} :=
      rfl
    rw [e]
    refine Convex.inter ?_ ((convex_Ioo _ _).is_linear_preimage
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    intro x hx y hy a b ha hb hab
    have e : sectionPos (a • x + b • y) = a • sectionPos x + b • sectionPos y := by
      ext
      · simp only [sectionPos, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (1 / 2 : ℝ) * hab
      · simp [sectionPos]
    show ‖sectionPos (a • x + b • y)‖ < R
    rw [e]
    exact mem_ball_zero_iff.1 (convex_ball 0 R (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy)
      ha hb hab)
  have hfsmall : ∀ q ∈ B, ‖f q‖ ≤ 2 * η * ‖sectionPos q‖ := fun q hq => by
    have hmid : midLine q.2.1 ∈ B := ⟨by simp [sectionPos, midLine, hR0], hq.2⟩
    have h0 := (hf0 q.2.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1
    have h := hBconv.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := 2 * η)
      (fun x hx => ((hf x (hBM hx).1).contDiffAt (hN.mem_nhds (hBM hx).1)).differentiableAt
        (by simp)) (fun x hx => le_of_lt (hBM hx).2) hmid hq
    rwa [h0, sub_zero, ← dist_eq_norm, dist_midLine] at h
  have hsmall : ∀ q, ‖fderiv ℝ g q‖ ≤ 1 / 2 := fun q => by
    by_cases hq : q ∈ T
    · have hqB := hTB hq
      rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hBo.mem_nhds hqB) hgB),
        fderiv_fun_smul (((contDiff_lineCutoff r).differentiable (by simp)) q)
          (((hf q (hBM hqB).1).contDiffAt (hN.mem_nhds (hBM hqB).1)).differentiableAt (by simp))]
      have h1 : ‖lineCutoff r q • fderiv ℝ f q‖ ≤ 1 * (2 * η) := by
        rw [norm_smul, Real.norm_eq_abs, lineCutoff, abs_of_nonneg sectionBump.nonneg]
        exact mul_le_mul sectionBump.le_one (le_of_lt (hBM hqB).2) (norm_nonneg _) zero_le_one
      have h2 : ‖(fderiv ℝ (lineCutoff r) q).smulRight (f q)‖ ≤ C / r * (2 * η * r) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hC r hr0 q) ((hfsmall q hqB).trans
          (mul_le_mul_of_nonneg_left hq.1 (by positivity))) (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [hηdef]
      field_simp
      ring
    · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ × ℝ × ℝ))
        (eventually_of_mem (hTc.isClosed.isOpen_compl.mem_nhds hq) hgT),
        fderiv_const_apply, norm_zero]
      norm_num
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isMoveIn_id_add hTc
    (fun q hq => hdO ⟨hq.1.trans (by linarith), hq.2⟩) hgs hgT hsmall
  refine ⟨Φ, hΦ, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  rintro _ ⟨t, ht, rfl⟩
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | ‖sectionPos q‖ < r / 2} :=
    isOpen_lt contDiff_sectionPos.continuous.norm continuous_const
  filter_upwards [hN.mem_nhds (hNl t ht),
    hopen.mem_nhds (show ‖sectionPos (midLine t)‖ < r / 2 by
      simp [sectionPos, midLine]; positivity)] with q hqN hq
  rw [hΦ1]
  congr 1
  by_cases h2 : q.2.1 ∈ Icc δ (1 - δ)
  · rw [hg, indicator_of_mem (show q ∈ T from ⟨by linarith [hq], h2⟩),
      (lineCutoff_spec hr0 q).1 hq.le, one_smul]
  · rw [hgT q fun h => h2 h.2, hfend q hqN h2]

end FieldTheoryResults.SurgeryHQFT.Exact

end
