/-
Motions with small support that keep the sides of a wall and realise a germ.
-/
import Canon.Lemmas.Analysis.GermPush

/-!
# Germs at a wall

In `F × ℝ` a germ at the origin that keeps the wall `x.2 = 0`, does not exchange its sides and
keeps the orientation is the end of an isotopy with small support all of whose stages fix the
origin and keep the wall and the sides.

## Main definitions and results

* `Lasagna.GlTwo.KeepsSides`: origin, wall and sides are kept.
* `Lasagna.GlTwo.exists_isIsotopy_wall_linear`: linear germs along a path.
* `Lasagna.GlTwo.exists_isIsotopy_wall_germ`: the germs.
-/

open scoped ContDiff Topology
open Set Filter Function Metric CompactFamily

noncomputable section

namespace Lasagna.GlTwo

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The origin, the wall and its two sides are kept. -/
def KeepsSides (f : F × ℝ → F × ℝ) : Prop :=
  f 0 = 0 ∧ ∀ x, (0 < (f x).2 ↔ 0 < x.2) ∧ ((f x).2 < 0 ↔ x.2 < 0)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem KeepsSides.comp {f g : F × ℝ → F × ℝ} (hg : KeepsSides g) (hf : KeepsSides f) :
    KeepsSides fun x => g (f x) :=
  ⟨show g (f 0) = 0 by rw [hf.1, hg.1], fun x =>
    ⟨(hg.2 (f x)).1.trans (hf.2 x).1, (hg.2 (f x)).2.trans (hf.2 x).2⟩⟩

variable (F) in
/-- **One step**: a small perturbation that keeps the wall. -/
theorem exists_isIsotopy_wall_step :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → ∀ h : F × ℝ → F × ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      (∀ x ∈ closedBall (0 : F × ℝ) r, ‖fderiv ℝ h x‖ ≤ ε) →
      (∀ x ∈ closedBall (0 : F × ℝ) r, x.2 = 0 → (h x).2 = 0) →
        ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧
          ∀ᶠ x in 𝓝 0, φ 1 x = x + h x := by
  obtain ⟨ε, hε, hcut⟩ := RibbonGraphB.exists_cutoff_of_small (F × ℝ)
  refine ⟨ε, hε, fun r hr h hh h0 hb hw => ?_⟩
  obtain ⟨g, hgs, hout, hg', hgh, hgc⟩ := hcut 0 r hr h hh h0 hb
  set σ := Real.smoothTransition
  have hσ : ∀ s, |σ s| ≤ 1 := fun s =>
    (abs_of_nonneg (Real.smoothTransition.nonneg s)).trans_le (Real.smoothTransition.le_one s)
  have hd := hgs.differentiable (by simp)
  have hφ : ∀ s, ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧
      φ 1 = fun x => x + σ s • g x := fun s => by
    obtain ⟨φ, hφ, hφ1⟩ := RibbonGraphB.exists_isIsotopy_id_add (hgs.const_smul (σ s))
      (isCompact_closedBall (0 : F × ℝ) r) (fun x hx => by simp [hout x hx]) fun x => by
        rw [fderiv_fun_const_smul (hd x), norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hσ s)).trans (hg' x)
    exact ⟨φ, hφ, funext hφ1⟩
  refine ⟨fun s x => x + σ s • g x, ⟨?_, fun x => by simp [σ], isCompact_closedBall _ _,
    fun s x hx => by simp [hout x hx], fun s => ?_, fun s x => ?_⟩, fun s => ⟨?_, fun x => ?_⟩, ?_⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hgs.comp contDiff_snd))
  · obtain ⟨φ, hφ, e⟩ := hφ s
    exact e ▸ hφ.bijective 1
  · obtain ⟨φ, hφ, e⟩ := hφ s
    exact e ▸ hφ.det_pos 1 x
  · obtain ⟨c, hc⟩ := hgc 0
    simp [hc, h0]
  · have hgw : ∀ y : F × ℝ, y.2 = 0 → (g y).2 = 0 := fun y hy => by
      by_cases hy' : y ∈ closedBall (0 : F × ℝ) r
      · obtain ⟨c, hc⟩ := hgc y
        rw [hc, Prod.smul_snd, hw y hy' hy, smul_zero]
      · simp [hout y hy']
    have hlip : LipschitzWith (1 / 2) g := lipschitzWith_of_nnnorm_fderiv_le hd fun y => by
      rw [← NNReal.coe_le_coe]
      simpa using hg' y
    have h1 : |(g x).2| ≤ |x.2| / 2 := by
      have h2 := hlip.dist_le_mul x (x.1, 0)
      rw [dist_eq_norm, dist_eq_norm] at h2
      have h3 : |(g x).2| ≤ ‖g x - g (x.1, 0)‖ :=
        le_of_eq_of_le (by simp [hgw (x.1, 0) rfl]) (norm_snd_le _)
      have h4 : ‖x - (x.1, 0)‖ = |x.2| := by simp [Prod.norm_def]
      rw [h4] at h2
      exact h3.trans (h2.trans_eq (by simp; ring))
    have h5 : |σ s * (g x).2| ≤ |x.2| / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ s)).trans h1
    show (0 < x.2 + σ s * (g x).2 ↔ _) ∧ (x.2 + σ s * (g x).2 < 0 ↔ _)
    rcases abs_le.1 h5 with ⟨h6, h7⟩
    rcases lt_trichotomy x.2 0 with hx | hx | hx
    · rw [abs_of_neg hx] at h7
      exact ⟨iff_of_false (by linarith) hx.le.not_gt, iff_of_true (by linarith) hx⟩
    · rw [hx, abs_zero] at h6 h7
      rw [hx]
      constructor <;> constructor <;> intro <;> linarith
    · rw [abs_of_pos hx] at h6
      exact ⟨iff_of_true (by linarith) hx, iff_of_false (by linarith) hx.le.not_gt⟩
  · filter_upwards [hgh] with x hx
    simp [σ, hx]

/-- An injective linear map that keeps the wall has no other point over it. -/
theorem snd_eq_zero_of_apply {L : F × ℝ →L[ℝ] F × ℝ} (hL : L.det ≠ 0)
    (hw : ∀ v : F × ℝ, v.2 = 0 → (L v).2 = 0) {v : F × ℝ} (hv : (L v).2 = 0) : v.2 = 0 := by
  by_contra hne
  have ha : ∀ u : F × ℝ, (L u).2 = u.2 * (L (0, 1)).2 := fun u => by
    have e : u = (u.1, 0) + u.2 • ((0 : F), (1 : ℝ)) := by simp
    conv_lhs => rw [e, map_add, map_smul, Prod.snd_add, hw (u.1, 0) rfl]
    simp
  have h0 : (L (0, 1)).2 = 0 := (mul_eq_zero.1 ((ha v).symm.trans hv)).resolve_left hne
  obtain ⟨u, hu⟩ := (L.toContinuousLinearEquivOfDetNeZero hL).surjective ((0 : F), (1 : ℝ))
  have h1 := congrArg Prod.snd hu
  rw [show ((L.toContinuousLinearEquivOfDetNeZero hL) u).2 = (L u).2 from rfl, ha, h0] at h1
  simp at h1

/-- **Linear germs along a path of linear maps that keep the wall.** -/
theorem exists_isIsotopy_wall_linear {γ : ℝ → F × ℝ →L[ℝ] F × ℝ} (hγ : Continuous γ)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0)
    (hwall : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : F × ℝ, v.2 = 0 → (γ t v).2 = 0) {r : ℝ} (hr : 0 < r)
    (h1 : ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧
      ∀ᶠ x in 𝓝 0, φ 1 x = γ 1 x) :
    ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧
      ∀ᶠ x in 𝓝 0, φ 1 x = γ 0 x := by
  obtain ⟨ε, hε, hstep⟩ := exists_isIsotopy_wall_step F
  let P : (F × ℝ →L[ℝ] F × ℝ) → Prop := fun B => ∃ φ : ℝ → F × ℝ → F × ℝ,
    IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧ ∀ᶠ x in 𝓝 0, φ 1 x = B x
  have hmul : ∀ Q B : F × ℝ →L[ℝ] F × ℝ, ‖Q - 1‖ ≤ ε →
      (∀ v : F × ℝ, v.2 = 0 → (Q v).2 = 0) → P B → P (Q.comp B) := by
    rintro Q B hQ hQw ⟨ψ, hψ, hψk, hψe⟩
    obtain ⟨φ, hφ, hφk, hφe⟩ := hstep r hr (fun x => (Q - 1) x) (Q - 1).contDiff
      (map_zero (Q - 1)) (fun x _ => by rw [(Q - 1).fderiv]; exact hQ) fun x _ hx => by
      simp [hQw x hx, hx]
    refine ⟨fun s y => φ s (ψ s y), by simpa using hφ.comp hψ,
      fun s => (hφk s).comp (hψk s), ?_⟩
    filter_upwards [hψe, (B.continuous.tendsto' 0 0 (map_zero B)).eventually hφe] with x hx hx'
    rw [hx, hx']
    simp
  suffices P (γ 1) → P (γ 0) from this h1
  refine isPreconnected_Icc.induction₂' (fun t t' => P (γ t) → P (γ t')) (fun t₀ ht₀ => ?_)
    (fun x y z _ _ _ hxy hyz h => hyz (hxy h)) (x := 1) (y := 0) (s := Icc (0 : ℝ) 1)
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  let e₀ := (γ t₀).toContinuousLinearEquivOfDetNeZero (hdet t₀ ht₀)
  let Q : ℝ → F × ℝ →L[ℝ] F × ℝ := fun t => (γ t).comp (e₀.symm : F × ℝ →L[ℝ] F × ℝ)
  have hQc : Continuous Q := hγ.clm_comp continuous_const
  have hQ₀ : Q t₀ = 1 := ContinuousLinearMap.ext fun y => e₀.apply_symm_apply y
  have hη : 0 < min (1 / 2) (ε / 2) := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hQc.tendsto t₀ (closedBall_mem_nhds (Q t₀) hη)), self_mem_nhdsWithin] with t ht htI
  rw [mem_preimage, mem_closedBall, dist_eq_norm, hQ₀] at ht
  let e := (γ t).toContinuousLinearEquivOfDetNeZero (hdet t htI)
  let Q' : F × ℝ →L[ℝ] F × ℝ := (γ t₀).comp (e.symm : F × ℝ →L[ℝ] F × ℝ)
  have hQw : ∀ v : F × ℝ, v.2 = 0 → (Q t v).2 = 0 := fun v hv =>
    hwall t htI _ (snd_eq_zero_of_apply (hdet t₀ ht₀) (hwall t₀ ht₀)
      (show (e₀ (e₀.symm v)).2 = 0 by rw [e₀.apply_symm_apply]; exact hv))
  have hQ'w : ∀ v : F × ℝ, v.2 = 0 → (Q' v).2 = 0 := fun v hv =>
    hwall t₀ ht₀ _ (snd_eq_zero_of_apply (hdet t htI) (hwall t htI)
      (show (e (e.symm v)).2 = 0 by rw [e.apply_symm_apply]; exact hv))
  have hinv : Q t * Q' = 1 := ContinuousLinearMap.ext fun y => by
    show γ t (e₀.symm (e₀ (e.symm y))) = y
    rw [e₀.symm_apply_apply]
    exact e.apply_symm_apply y
  have hQ' : ‖Q' - 1‖ ≤ ε := by
    have h2 : Q' - 1 = (1 - Q t) * Q' := by rw [sub_mul, one_mul, hinv]
    have h3 : ‖Q'‖ ≤ 1 + ‖Q' - 1‖ := by
      calc ‖Q'‖ = ‖1 + (Q' - 1)‖ := by rw [add_sub_cancel]
        _ ≤ ‖(1 : F × ℝ →L[ℝ] F × ℝ)‖ + ‖Q' - 1‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ContinuousLinearMap.norm_id_le le_rfl
    have h4 : ‖Q' - 1‖ ≤ ‖Q t - 1‖ * (1 + ‖Q' - 1‖) :=
      calc ‖Q' - 1‖ ≤ ‖1 - Q t‖ * ‖Q'‖ := (congrArg _ h2).le.trans (norm_mul_le _ _)
        _ ≤ _ := by rw [norm_sub_rev]; gcongr
    nlinarith [ht.trans (min_le_left _ _), ht.trans (min_le_right _ _), norm_nonneg (Q t - 1),
      norm_nonneg (Q' - 1)]
  have ht' : ‖Q t - 1‖ ≤ ε := ht.trans ((min_le_right _ _).trans (half_le_self hε.le))
  constructor
  · intro h
    have e1 : (Q t).comp (γ t₀) = γ t := ContinuousLinearMap.ext fun y => by
      show γ t (e₀.symm (e₀ y)) = γ t y
      rw [e₀.symm_apply_apply]
    exact e1 ▸ hmul _ _ ht' hQw h
  · intro h
    have e1 : Q'.comp (γ t) = γ t₀ := ContinuousLinearMap.ext fun y => by
      show γ t₀ (e.symm (e y)) = γ t₀ y
      rw [e.symm_apply_apply]
    exact e1 ▸ hmul _ _ hQ' hQ'w h

/-- A linear map that keeps wall, sides and orientation is such a germ. -/
theorem exists_isIsotopy_wall_of_det_pos {L : F × ℝ →L[ℝ] F × ℝ} (hL : 0 < L.det)
    (hw : ∀ v : F × ℝ, v.2 = 0 → (L v).2 = 0) (hside : 0 < (L (0, 1)).2) {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧
      ∀ᶠ x in 𝓝 0, φ 1 x = L x := by
  let inF : F × ℝ →L[ℝ] F × ℝ := (ContinuousLinearMap.inl ℝ F ℝ).comp
    (ContinuousLinearMap.fst ℝ F ℝ)
  let M : ℝ → F × ℝ →L[ℝ] F × ℝ := fun s => L.comp inF +
    (ContinuousLinearMap.snd ℝ F ℝ).smulRight ((1 - s) • L (0, 1) + s • ((0 : F), (1 : ℝ)))
  have hMv : ∀ s v, M s v = L (v.1, 0) + v.2 • ((1 - s) • L (0, 1) + s • ((0 : F), (1 : ℝ))) :=
    fun s v => rfl
  have hMw : ∀ s, ∀ v : F × ℝ, v.2 = 0 → (M s v).2 = 0 := fun s v hv => by
    simp [hMv, hv, hw (v.1, 0) rfl]
  have hMc : Continuous M := continuous_const.add
    (((ContinuousLinearMap.smulRightL ℝ (F × ℝ) (F × ℝ)) (ContinuousLinearMap.snd ℝ F ℝ)
      ).continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
  have hM0 : M 0 = L := ContinuousLinearMap.ext fun v => by
    rw [hMv]
    simp only [sub_zero, one_smul, zero_smul, add_zero, ← map_smul, ← map_add]
    simp
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, (M s).det ≠ 0 := fun s hs h0 => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := (M s).toLinearMap) h0).ne'
    have h := hMv s v
    rw [show M s v = 0 from hv] at h
    have h2 := congrArg Prod.snd h
    simp [hw (v.1, 0) rfl] at h2
    have hpos : 0 < (1 - s) * (L (0, 1)).2 + s := by
      rcases hs.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hside.le]
    have hv2 : v.2 = 0 := (mul_eq_zero.1 (show v.2 * ((1 - s) * (L (0, 1)).2 + s) = 0 by
      rw [mul_add]; exact h2.symm)).resolve_right hpos.ne'
    rw [hv2, zero_smul, add_zero] at h
    have h3 := (L.toContinuousLinearEquivOfDetNeZero hL.ne').injective
      (show L (v.1, 0) = L 0 by rw [← h, map_zero])
    exact hv0 (Prod.ext (congrArg Prod.fst h3 :) hv2)
  have hM1 : 0 < (M 1).det := by
    by_contra hle
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' zero_le_one
      (ContinuousLinearMap.continuous_det.comp hMc).continuousOn
      (show (0 : ℝ) ∈ Icc ((M 1).det) ((M 0).det) from ⟨not_lt.1 hle, hM0.symm ▸ hL.le⟩)
    exact hinj s hs e
  let L₀ : F →L[ℝ] F := ((ContinuousLinearMap.fst ℝ F ℝ).comp L).comp
    (ContinuousLinearMap.inl ℝ F ℝ)
  have hM1e : M 1 = L₀.prodMap (ContinuousLinearMap.id ℝ ℝ) := ContinuousLinearMap.ext fun v => by
    rw [hMv]
    ext <;> simp [L₀, hw (v.1, 0) rfl]
  have hdetM : ∀ A : F →L[ℝ] F, (A.prodMap (ContinuousLinearMap.id ℝ ℝ)).det = A.det := fun A => by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
    simp [ContinuousLinearMap.det]
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := L₀.exists_path_of_det_pos (by rwa [← hdetM, ← hM1e])
  let N : ℝ → F × ℝ →L[ℝ] F × ℝ := fun t => (γ t).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hN : Continuous N := (ContinuousLinearMap.prodMapL ℝ F F ℝ ℝ).continuous.comp
    (hγ.prodMk continuous_const)
  have hend : ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧
      ∀ᶠ x in 𝓝 0, φ 1 x = N 1 x := by
    obtain ⟨ε, hε, hstep⟩ := exists_isIsotopy_wall_step F
    obtain ⟨φ, hφ, hk, he⟩ := hstep r hr (fun _ => 0) contDiff_const rfl
      (fun x _ => by simp [hε.le]) fun _ _ _ => rfl
    exact ⟨φ, hφ, hk, he.mono fun x hx => by rw [hx]; simp [N, hγ1]⟩
  have hfirst := exists_isIsotopy_wall_linear hN (fun t _ => by rw [hdetM]; exact hγd t)
    (fun t _ v hv => by simp [N, hv]) hr hend
  rw [show N 0 = M 1 by rw [hM1e]; simp [N, hγ0]] at hfirst
  rw [← hM0]
  exact exists_isIsotopy_wall_linear hMc hinj (fun s _ => hMw s) hr hfirst

omit [FiniteDimensional ℝ F] in
/-- The differential at the origin of a map that keeps the wall keeps it. -/
theorem snd_fderiv_eq_zero {f : F × ℝ → F × ℝ} {L : F × ℝ →L[ℝ] F × ℝ} {O : Set (F × ℝ)}
    (hO : O ∈ 𝓝 0) (hfd : HasFDerivAt f L 0) (hw : ∀ x ∈ O, x.2 = 0 → (f x).2 = 0) :
    ∀ v : F × ℝ, v.2 = 0 → (L v).2 = 0 := fun v hv => by
  have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd := (ContinuousLinearMap.snd ℝ F ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hfd.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ v).symm)
  have hev : (fun s : ℝ => (f (s • v)).2) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [(hl.continuousAt.tendsto.eventually (by rw [zero_smul]; exact hO))] with s hs
    exact hw _ hs (by simp [hv])
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- **Germs at a wall.** -/
theorem exists_isIsotopy_wall_germ {f : F × ℝ → F × ℝ} {O : Set (F × ℝ)} (hO : IsOpen O)
    (h0 : (0 : F × ℝ) ∈ O) (hf : ContDiffOn ℝ ∞ f O) (hf0 : f 0 = 0)
    (hdet : 0 < (fderiv ℝ f 0).det) (hw : ∀ x ∈ O, x.2 = 0 → (f x).2 = 0)
    (hside : 0 < (fderiv ℝ f 0 (0, 1)).2) {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → F × ℝ → F × ℝ, IsIsotopy (closedBall 0 r) φ ∧ (∀ s, KeepsSides (φ s)) ∧
      ∀ᶠ x in 𝓝 0, φ 1 x = f x := by
  set L := fderiv ℝ f 0
  have hfd : HasFDerivAt f L 0 :=
    ((hf.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hLw : ∀ v : F × ℝ, v.2 = 0 → (L v).2 = 0 :=
    snd_fderiv_eq_zero (hO.mem_nhds h0) hfd hw
  let A := L.toContinuousLinearEquivOfDetNeZero hdet.ne'
  set O' := A.symm ⁻¹' O
  have hO' : IsOpen O' := hO.preimage A.symm.continuous
  have h0' : (0 : F × ℝ) ∈ O' := by simpa [O'] using h0
  obtain ⟨δ, hδ, hδO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO'.mem_nhds h0')
  let χ : ContDiffBump (0 : F × ℝ) := ⟨δ / 2, δ, by positivity, half_lt_self hδ⟩
  have hχts : tsupport χ ⊆ O' := χ.tsupport_eq.trans_subset hδO
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  set Ω : F × ℝ → F × ℝ := fun y => f (A.symm y) - y
  have hΩ : ContDiffOn ℝ ∞ Ω O' :=
    (hf.comp A.symm.contDiff.contDiffOn fun _ hy => hy).sub contDiffOn_id
  set h : F × ℝ → F × ℝ := fun y => χ y • Ω y
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hΩ.contDiffAt (hO'.mem_nhds (hχts hy)))
    · exact (contDiffAt_const (c := (0 : F × ℝ))).congr_of_eventuallyEq 
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem
        hy |>.mono fun z hz => by simp [h, image_eq_zero_of_notMem_tsupport hz])
  have hA0 : A.symm 0 = 0 := map_zero A.symm
  have hh0 : h 0 = 0 := by simp [h, Ω, hA0, hf0]
  have hΩd : HasFDerivAt Ω (0 : F × ℝ →L[ℝ] F × ℝ) 0 := by
    have e : L.comp (A.symm : F × ℝ →L[ℝ] F × ℝ) - ContinuousLinearMap.id ℝ (F × ℝ) = 0 :=
      ContinuousLinearMap.ext fun y => sub_eq_zero.2 (A.apply_symm_apply y)
    rw [← e]
    exact (((show HasFDerivAt f L (A.symm 0) by rwa [hA0]).comp 0
      A.symm.hasFDerivAt)).sub (hasFDerivAt_id 0)
  have hhd : fderiv ℝ h 0 = 0 := by
    have e : HasFDerivAt h _ 0 := (hχ.differentiable (by simp) 0).hasFDerivAt.smul hΩd
    simpa [Ω, hA0, hf0] using e.fderiv
  obtain ⟨ε, hε, hstep⟩ := exists_isIsotopy_wall_step F
  have hnear : ∀ᶠ y in 𝓝 (0 : F × ℝ), ‖fderiv ℝ h y‖ ≤ ε :=
    (hh.continuous_fderiv (by simp)).norm.continuousAt.eventually
      (Iic_mem_nhds (by simpa [hhd] using hε))
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  obtain ⟨φ, hφ, hφk, hφe⟩ := hstep (min ρ r) (lt_min hρ hr) h hh hh0
    (fun y hy => hball (closedBall_subset_closedBall (min_le_left _ _) hy)) fun y _ hy => by
      by_cases hy' : y ∈ tsupport χ
      · have hA : (A.symm y).2 = 0 := snd_eq_zero_of_apply hdet.ne' hLw
          (show (A (A.symm y)).2 = 0 by rw [A.apply_symm_apply]; exact hy)
        simp [h, Ω, hw _ (hχts hy') hA, hy]
      · simp [h, image_eq_zero_of_notMem_tsupport hy']
  obtain ⟨ψ, hψ, hψk, hψe⟩ := exists_isIsotopy_wall_of_det_pos hdet hLw hside hr
  refine ⟨fun s x => φ s (ψ s x), ((hφ.mono (isCompact_closedBall 0 r)
    (closedBall_subset_closedBall (min_le_right _ _))).comp hψ).mono (isCompact_closedBall 0 r)
      (union_subset subset_rfl subset_rfl), fun s => (hφk s).comp (hψk s), ?_⟩
  have ht : Tendsto (fun x => A x) (𝓝 0) (𝓝 0) := A.continuous.tendsto' 0 0 (map_zero A)
  filter_upwards [hψe, ht.eventually (hφe.and χ.eventuallyEq_one)] with x hx hx'
  rw [hx, show L x = A x from rfl, hx'.1]
  simp [h, Ω, hx'.2]

end Lasagna.GlTwo

end
