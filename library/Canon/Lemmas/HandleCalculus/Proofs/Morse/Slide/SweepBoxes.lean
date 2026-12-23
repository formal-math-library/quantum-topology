/-
Crossings inside boxes and the levels next to their centres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepLevels

/-!
# Levels next to the centre of a box

In a level close enough to the centre of a box the circles and their narrow neighbourhoods cross
inside the box, at points which all fields with this box share.

## Main results

* `HandleCalculus.Cerf.isFlowBox_of_eqOn`: the box of a field which agrees on it;
* `HandleCalculus.Cerf.exists_boxFlow_axis_eq_zero`, `exists_boxFlow_side_eq_zero`;
* `HandleCalculus.Cerf.IsSweepData.exists_levels`: levels just below and just above a centre.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M} {h : M → ℝ}
  {d : ℂ × ℂ → M}

/-- The point of a box reached in the box at the cut is the crossing. -/
theorem crossPoint_eq_of_box (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) (hd : IsFlowBox φ d)
    {q : ℂ × ℂ} (hq : q ∈ boxDomain) {s : ℝ} (hs : boxFlow s q ∈ boxDomain)
    (h0 : h (d (boxFlow s q)) = 0) :
    d q ∈ IsFlowCut.crossed φ h ∧ crossPoint φ h (d q) = d (boxFlow s q) :=
  crossPoint_eq_of_flow_eq hh hφ (hd.flow_eq q hq s hs) h0

/-- A field which agrees with another on a box of it has this box. -/
theorem isFlowBox_of_eqOn [T2Space M] (hd : IsFlowBox φ d) (hφ : IsFlowOf φ X)
    (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hXY : EqOn Y X (d '' boxDomain)) : IsFlowBox ψ d where
  isLocalDiffeomorphAt := hd.isLocalDiffeomorphAt
  injOn := hd.injOn
  flow_eq p hp t ht := by
    rw [← hd.flow_eq p hp t ht]
    refine flow_eq_of_segment hφ hψ hY fun u hu => hXY ?_
    have hmem := boxFlow_mem_boxDomain hp ht hu
    exact ⟨_, hmem, (hd.flow_eq p hp u hmem).symm⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Above the centre and not above the point of the second circle the segment between meets the
cut. -/
theorem exists_boxFlow_axis_eq_zero (hd : IsFlowBox φ d) (hc : Continuous h) (h0 : h (d 0) < 0)
    {e : ℂ} (he : ‖e‖ = 1) (h1 : 0 ≤ h (d (0, e))) :
    ∃ s : ℝ, boxFlow s ((0 : ℂ), e) ∈ boxDomain ∧ h (d (boxFlow s ((0 : ℂ), e))) = 0 := by
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, ((0 : ℂ), r • e) ∈ boxDomain := fun r hr => by
    refine ⟨by simp, ?_⟩
    simp only [norm_smul, Real.norm_of_nonneg hr.1, he, mul_one]
    exact hr.2.trans_lt one_lt_two
  have hf : ContinuousOn (fun r : ℝ => h (d (0, r • e))) (Icc 0 1) := fun r hr =>
    (hc.continuousAt.comp (ContinuousAt.comp (g := d) (f := fun r : ℝ => ((0 : ℂ), r • e))
      (hd.isLocalDiffeomorphAt _ (hm r hr)).contMDiffAt.continuousAt
      (by fun_prop))).continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc zero_le_one hf
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa [Prod.mk_zero_zero] using h0.le, by simpa using h1⟩)
  have hrp : 0 < r := hr.1.lt_of_ne fun e' => by
    subst e'
    simp [Prod.mk_zero_zero] at hr0
    exact h0.ne hr0
  have e' : boxFlow (Real.log r) ((0 : ℂ), e) = (0, r • e) := by
    rw [boxFlow_apply, Real.exp_log hrp, smul_zero]
  exact ⟨Real.log r, by rw [e']; exact hm r hr, by rw [e']; exact hr0⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Below the centre and above the first circle the segments from the narrow side meet the cut. -/
theorem exists_boxFlow_side_eq_zero (hd : IsFlowBox φ d) (hc : Continuous h) (h0 : 0 < h (d 0))
    (h1 : ∀ e : ℂ, ‖e‖ = 1 → h (d (e, 0)) < 0) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ →
      ∃ s : ℝ, boxFlow s q ∈ boxDomain ∧ h (d (boxFlow s q)) = 0 := by
  have hz : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hcd : ∀ q ∈ boxDomain, ContinuousAt (fun q => h (d q)) q := fun q hq =>
    hc.continuousAt.comp (hd.isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt
  obtain ⟨σ, hσ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcd 0 hz).eventually (eventually_gt_nhds h0))
  set ρ := min (σ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hσ) (by norm_num)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hev : ∀ᶠ y : ℂ in 𝓝 0, ∀ e ∈ sphere (0 : ℂ) 1, h (d (e, y)) < 0 :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually (P := fun y e => h (d (e, y)) < 0)
      fun e he => by
        rw [mem_sphere_zero_iff_norm] at he
        exact (ContinuousAt.comp (x := ((0 : ℂ), e)) (g := fun q => h (d q))
          (f := fun z : ℂ × ℂ => (z.2, z.1))
          (hcd (e, 0) ⟨he.trans_lt one_lt_two, by simp⟩) (by fun_prop)).eventually
            (eventually_lt_nhds (h1 e he))
  obtain ⟨τ, hτ, hneg⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min τ (ρ * ρ), lt_min hτ (mul_pos hρ hρ),
    (min_le_right _ _).trans (mul_le_one₀ hρ1 hρ.le hρ1), fun q hq1 hq2 => ?_⟩
  have hm : ∀ r ∈ Icc ρ 1, (r • q.1, r⁻¹ • q.2) ∈ boxDomain := fun r hr => by
    have hr0 : 0 < r := hρ.trans_le hr.1
    refine ⟨?_, ?_⟩
    · simp only [norm_smul, Real.norm_of_nonneg hr0.le, hq1, mul_one]
      exact hr.2.trans_lt one_lt_two
    · simp only [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
      rw [inv_mul_lt_iff₀ hr0]
      nlinarith [hr.1, hq2.trans_le (min_le_right τ (ρ * ρ))]
  have hf : ContinuousOn (fun r : ℝ => h (d (r • q.1, r⁻¹ • q.2))) (Icc ρ 1) := fun r hr => by
    have hr0 : r ≠ 0 := (hρ.trans_le hr.1).ne'
    exact (ContinuousAt.comp (g := fun p => h (d p)) (f := fun r : ℝ => (r • q.1, r⁻¹ • q.2))
      (hcd _ (hm r hr)) (by fun_prop (disch := assumption))).continuousWithinAt
  have hlo : 0 < h (d (ρ • q.1, ρ⁻¹ • q.2)) := by
    refine hball _ ?_
    have h2 : ‖ρ⁻¹ • q.2‖ < σ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ]
      nlinarith [hq2.trans_le (min_le_right τ (ρ * ρ)), min_le_left (σ / 2) (1 / 2 : ℝ)]
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    refine ⟨?_, h2⟩
    rw [norm_smul, Real.norm_of_nonneg hρ.le, hq1]
    linarith [min_le_left (σ / 2) (1 / 2 : ℝ)]
  have hhi : h (d ((1 : ℝ) • q.1, (1 : ℝ)⁻¹ • q.2)) < 0 := by
    simp only [inv_one, one_smul]
    exact hneg q.2 (mem_ball_zero_iff.2 (hq2.trans_le (min_le_left _ _))) q.1
      (mem_sphere_zero_iff_norm.2 hq1)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hρ1 hf
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hhi.le, hlo.le⟩)
  have hrp : 0 < r := hρ.trans_le hr.1
  have e' : boxFlow (-Real.log r) q = (r • q.1, r⁻¹ • q.2) := by
    rw [boxFlow_apply, neg_neg, Real.exp_neg, Real.exp_log hrp]
  exact ⟨-Real.log r, by rw [e']; exact hm r hr, by rw [e']; exact hr0⟩

variable [T2Space M] {g : M → ℝ} {a b : ℝ} {m : ℕ} {c : Fin m → ℂ × ℂ → M}

/-- Levels just below and just above a centre, the one above the first circle of the box and the
other not above the second. -/
theorem IsSweepData.exists_levels (D : IsSweepData g a X φ c) (hb : ∀ i, g (c i 0) < b)
    (hcentre : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∈ Ioo a b → ∃ j, c j 0 = p) (i : Fin m) :
    ∃ lo hi, IsSweepLevel g a c lo i ∧ IsSweepLevel g a c hi ((i : ℕ) + 1) ∧
      (∀ e : ℂ, ‖e‖ = 1 → g (c i (e, 0)) < lo) ∧
      ∀ e : ℂ, ‖e‖ = 1 → hi ≤ g (c i (0, e)) := by
  have hfin := D.finite
  have hφ := D.isFlow
  have hz : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hfix : ∀ q ∈ boxDomain, IsCriticalPoint (𝓡 4) g (c i q) →
      ∀ {l : Filter ℝ} [l.NeBot], Tendsto (fun t => φ t (c i q)) l (𝓝 (c i 0)) → q = 0 := by
    intro q hq hc l _ hl
    exact (D.isFlowBox i).injOn hq hz (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => (D.pseudo.flow_eq_self hφ hc t).symm) hl)
  set γ := g (c i 0)
  have hside : ∀ e : ℂ, ‖e‖ = 1 → g (c i (e, 0)) < γ := fun e he => by
    have hlim := (D.isFlowBox i).tendsto_fst (he.trans_lt one_lt_two)
    refine lt_of_tendsto_atTop D.contMDiff D.pseudo hφ (fun hc => ?_) hlim
    have := congrArg Prod.fst (hfix (e, 0) ⟨he.trans_lt one_lt_two, by simp⟩ hc hlim)
    simp only [Prod.fst_zero] at this
    simp [this] at he
  have haxis : ∀ e : ℂ, ‖e‖ = 1 → γ < g (c i (0, e)) := fun e he => by
    have hlim := (D.isFlowBox i).tendsto_snd (he.trans_lt one_lt_two)
    refine lt_of_tendsto_atBot D.contMDiff D.pseudo hφ (fun hc => ?_) hlim
    have := congrArg Prod.snd (hfix (0, e) ⟨by simp, he.trans_lt one_lt_two⟩ hc hlim)
    simp only [Prod.snd_zero] at this
    simp [this] at he
  have hcont : ∀ q ∈ boxDomain, ContinuousAt (fun q => g (c i q)) q := fun q hq =>
    D.contMDiff.continuous.continuousAt.comp
      ((D.isFlowBox i).isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt
  have hev₁ : ∀ᶠ ε : ℝ in 𝓝 0, ∀ e ∈ sphere (0 : ℂ) 1, g (c i (e, 0)) < γ - ε :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := fun ε e => g (c i (e, 0)) < γ - ε) fun e he => by
        rw [mem_sphere_zero_iff_norm] at he
        have h2 : ContinuousAt (fun z : ℝ × ℂ => g (c i (z.2, 0))) ((0 : ℝ), e) :=
          ContinuousAt.comp (g := fun q => g (c i q)) (f := fun z : ℝ × ℂ => (z.2, (0 : ℂ)))
            (hcont (e, 0) ⟨he.trans_lt one_lt_two, by simp⟩) (by fun_prop)
        exact ((continuousAt_const.sub continuousAt_fst).sub h2).eventually
          (eventually_gt_nhds (b := (0 : ℝ)) (by simpa using hside e he)) |>.mono
            fun z hz => by simp only [Pi.sub_apply] at hz; linarith
  have hev₂ : ∀ᶠ ε : ℝ in 𝓝 0, ∀ e ∈ sphere (0 : ℂ) 1, γ + ε < g (c i (0, e)) :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := fun ε e => γ + ε < g (c i (0, e))) fun e he => by
        rw [mem_sphere_zero_iff_norm] at he
        have h2 : ContinuousAt (fun z : ℝ × ℂ => g (c i (0, z.2))) ((0 : ℝ), e) :=
          ContinuousAt.comp (g := fun q => g (c i q)) (f := fun z : ℝ × ℂ => ((0 : ℂ), z.2))
            (hcont (0, e) ⟨by simp, he.trans_lt one_lt_two⟩) (by fun_prop)
        exact (h2.sub (continuousAt_const.add continuousAt_fst)).eventually
          (eventually_gt_nhds (b := (0 : ℝ)) (by simpa using haxis e he)) |>.mono
            fun z hz => by simp only [Pi.sub_apply, Pi.add_apply] at hz; linarith
  have hev₃ : ∀ᶠ ε : ℝ in 𝓝 0, ∀ p ∈ {p | IsCriticalPoint (𝓡 4) g p},
      (g p < γ → g p < γ - ε) ∧ (γ < g p → γ + ε < g p) := by
    refine (eventually_all_finite hfin).2 fun p _ => Eventually.and ?_ ?_
    · by_cases h : g p < γ
      · filter_upwards [eventually_lt_nhds (sub_pos.2 h)] with ε hε _
        linarith
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : γ < g p
      · filter_upwards [eventually_lt_nhds (sub_pos.2 h)] with ε hε _
        linarith
      · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hε⟩⟩ := ((((hev₁.and (hev₂.and (hev₃.and
    ((eventually_lt_nhds (sub_pos.2 (D.lt i))).and (eventually_lt_nhds (sub_pos.2 (hb i))))))))
      |>.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  have hε : 0 < ε := hε
  have hlt : ∀ j : Fin m, g (c j 0) < γ ↔ (j : ℕ) < i := fun j =>
    D.strictMono.lt_iff_lt (a := j) (b := i)
  refine ⟨γ - ε, γ + ε, ⟨by linarith, fun p hp e => ?_, fun j => ⟨fun h => (hlt j).1 (by linarith),
      fun h => (h₃ _ (D.critical j)).1 ((hlt j).2 h)⟩,
      fun p hp hI => hcentre p hp ⟨hI.1, hI.2.trans (by linarith)⟩⟩,
    ⟨by linarith [D.lt i], fun p hp e => ?_, fun j => ⟨fun h => ?_, fun h => ?_⟩,
      fun p hp hI => hcentre p hp ⟨hI.1, hI.2.trans (by linarith)⟩⟩,
    fun e he => h₁ e (mem_sphere_zero_iff_norm.2 he),
    fun e he => (h₂ e (mem_sphere_zero_iff_norm.2 he)).le⟩
  · linarith [(h₃ p hp).1 (by linarith)]
  · linarith [(h₃ p hp).2 (by linarith)]
  · by_contra! hne
    have := (h₃ _ (D.critical j)).2 (D.strictMono (show i < j from hne))
    linarith
  · rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
    · linarith [(hlt j).2 h']
    · rw [Fin.ext h' (b := i)]
      linarith

end HandleCalculus.Cerf

end
