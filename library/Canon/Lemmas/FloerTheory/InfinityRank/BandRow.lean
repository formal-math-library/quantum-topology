/-
The turns of lifts along a row of a band with the base point between it and the circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.NotConstantClass
import Canon.Lemmas.FloerAnalysis.SpinClass.PointTurning
import Canon.Lemmas.FloerAnalysis.SpinClass.TurnLog

/-!
# Rows of a band beside the base point

Flowed far backwards, a row of a band with the base point between it and the circle becomes a
loop about the source below the level.  So a lift of the field which leaves out the trajectory of
the base point turns along the row with the orientation of the band, while lifts on a part of the
band keep their turns from row to row.

## Main results

* `FloerTheory.InfinityRank.exists_winds_spinorFactor`: the factor of two lifts along a loop.
* `FloerTheory.InfinityRank.winds_row_of_annulus`: rows of an annulus.
* `FloerTheory.InfinityRank.exists_row_winds`: the turns along the row.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect ComplexConjugate
open FloerAnalysis FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerTheory.InfinityRank

/-- The factor between two lifts of one vector along a loop turns half the difference of the
turns of their normal coordinates. -/
theorem exists_winds_spinorFactor {n V : ℝ → ℝ × ℂ} {s t : ℝ → ℂ × ℂ} (hn : ∀ θ, n θ ≠ 0)
    (hs : Continuous s) (ht : Continuous t) (hsP : Periodic s (2 * π)) (htP : Periodic t (2 * π))
    (hS : ∀ θ, IsSpinor (n θ) (s θ) ∧ s θ ≠ 0) (hT : ∀ θ, IsSpinor (n θ) (t θ) ∧ t θ ≠ 0)
    {a b : ℤ} (ha : Winds (fun θ => normal (s θ) (V θ)) a)
    (hb : Winds (fun θ => normal (t θ) (V θ)) b) :
    ∃ k : ℤ, k + k + a = b ∧ Winds (fun θ => spinorFactor (s θ) (t θ)) k := by
  set μ : ℝ → ℂ := fun θ => spinorFactor (s θ) (t θ)
  have he : ∀ θ, t θ = (μ θ * (s θ).1, μ θ * (s θ).2) := fun θ =>
    eq_spinorFactor (hn θ) (hS θ).1 (hS θ).2 (hT θ).1
  have hμc : Continuous μ := continuousOn_univ.1
    (continuousOn_spinorFactor hs.continuousOn ht.continuousOn fun θ _ => (hS θ).2)
  obtain ⟨k, hk⟩ := exists_winds hμc (fun θ e => (hT θ).2 (by rw [he θ, e]; simp))
    fun θ => by simp only [μ, hsP θ, htP θ]
  refine ⟨k, Winds.unique ((hk.mul hk).mul ha) ?_, hk⟩
  convert hb using 1
  funext θ
  rw [he θ, normal_mul, sq]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [T2Space M] [CompactSpace M] in
/-- The flow of a lower flow as a flow. -/
theorem isFlow (F : LowerFlow w g) : IsFlow w F.Θ :=
  ⟨F.field_smooth, F.contMDiff, F.flow_zero, F.integral, F.flow_add⟩

omit [CompactSpace M] in
/-- A compact set of points which come from the source flows back below the level. -/
theorem exists_time_below {P : Set M} (hP : IsCompact P)
    (hlim : ∀ q ∈ P, Tendsto (fun t => F.Θ t q) atBot (𝓝 F.a₀)) (T₀ : ℝ) :
    ∃ T, T₀ ≤ T ∧ ∀ q ∈ P, F.Θ (-T) q ∈ F.below := by
  have hopen : ∀ n : ℕ, IsOpen {q | F.f (F.Θ (-(T₀ + n)) q) < F.c} := fun n =>
    isOpen_lt (F.f_smooth.continuous.comp (F.continuous_flow_at _)) continuous_const
  obtain ⟨n, hn⟩ := hP.elim_directed_cover (fun n : ℕ => {q | F.f (F.Θ (-(T₀ + n)) q) < F.c})
    hopen (fun q hq => by
      have h1 : Tendsto (fun n : ℕ => -(T₀ + (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ T₀ tendsto_natCast_atTop_atTop)
      obtain ⟨n, hn⟩ := (((F.f_smooth.continuous.tendsto _).comp ((hlim q hq).comp h1)).eventually
        (gt_mem_nhds F.a₀_lt)).exists
      exact mem_iUnion.2 ⟨n, hn⟩)
    (Monotone.directed_le fun m n hmn q hq => by
      show F.f _ < F.c
      refine lt_of_le_of_lt ?_ hq
      by_cases h0 : w q = 0
      · rw [F.flow_of_zero h0, F.flow_of_zero h0]
      · exact (F.strictMono_flow h0).monotone (by
          have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
          linarith))
  exact ⟨T₀ + n, le_add_of_nonneg_right n.cast_nonneg, fun q hq => (show F.f (F.Θ (-(T₀ + n)) q) < F.c from hn hq).le⟩

/-- **The end at the source, below the level.** -/
theorem exists_cap_winds_below {ψ : ℝ × ℝ → M} {R : Set M} {z : M}
    (hS : IsSided w F.Θ ψ R F.a₀ z) (hLi : ∀ q, Injective (L q))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hinjd : ∀ t θ, Injective (velocity F.Θ ψ (t, θ, 0))) {ν : ℤ} (hν : ν = 1 ∨ ν = -1)
    (hdet : ∀ t θ, 0 < (ν : ℝ) * triple (L _ (w (moved F.Θ ψ (t, θ, 0))))
      (L _ (velocity F.Θ ψ (t, θ, 0) (0, 1, 0))) (L _ (velocity F.Θ ψ (t, θ, 0) (0, 0, 1)))) :
    ∃ (P : Set M) (T : ℝ), 0 ≤ T ∧ IsCompact P ∧
      (∀ q ∈ P, q ∈ F.below ∧ w q ≠ 0 ∧ Tendsto (fun t => F.Θ t q) atBot (𝓝 F.a₀) ∧
        ∀ t, F.Θ t z ≠ q) ∧
      (∀ θ, moved F.Θ ψ (-T, θ, 0) ∈ P) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s P → (∀ q ∈ P, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
        Winds (fun θ => normal (s (moved F.Θ ψ (-T, θ, 0)))
          (L _ (velocity F.Θ ψ (-T, θ, 0) (0, 1, 0)))) (-ν) := by
  have hflow := isFlow F
  obtain ⟨P, T, hP, hPs, hloop, hW⟩ :=
    exists_cap_winds hflow hS hLi hLc F.linear₀ F.mem_e₀ F.e₀_a₀ F.field_a₀ hν hdet
  obtain ⟨T₁, hT₁, hbelow⟩ := exists_time_below hP (fun q hq => (hPs q hq).2.1) (-T)
  have hne : ∀ q ∈ P, ∀ t, w (F.Θ t q) ≠ 0 := fun q hq t h0 => (hPs q hq).1 (by
    have := F.flow_of_zero h0 (-t)
    rw [F.flow_neg] at this
    exact this ▸ h0)
  refine ⟨F.Θ (-T₁) '' P, T + T₁, by linarith, hP.image (F.continuous_flow_at _), ?_, fun θ => ?_,
    fun s hs hsp => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hbelow q hq, hne q hq _, ?_, fun t h => (hPs q hq).2.2 (T₁ + t) ?_⟩
    · exact ((hPs q hq).2.1.comp (tendsto_atBot_add_const_right atBot (-T₁) tendsto_id)).congr
        fun t => F.flow_add t (-T₁) q
    · rw [F.flow_add, h, ← F.flow_add, add_neg_cancel, F.flow_zero]
  · refine ⟨_, hloop θ, ?_⟩
    show F.Θ (-T₁) (F.Θ (-T) _) = F.Θ (-(T + T₁)) _
    rw [← F.flow_add]
    ring_nf
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  set W : M → ℝ × ℂ := fun q => L q (w q) with hWdef
  have hwc : Continuous W := hLc.comp F.field_smooth.continuous
  have hW0 : ∀ q ∈ P, ∀ t, W (F.Θ t q) ≠ 0 := fun q hq t e =>
    hne q hq t (hLi _ (e.trans (map_zero _).symm))
  have hsW : ∀ q ∈ P, IsSpinor (W (F.Θ (-T₁) q)) (s (F.Θ (-T₁) q)) ∧ s (F.Θ (-T₁) q) ≠ 0 :=
    fun q hq => hsp _ (mem_image_of_mem _ hq)
  clear_value W
  obtain ⟨S, hSc, hSp, hrel⟩ := exists_lift_rel (isCompact_Icc.prod hP)
    (f := fun p : ℝ × ℝ × M => W (F.Θ (-((p.2.1 + p.1 * (1 - p.2.1)) * T₁)) p.2.2))
    (hwc.comp (F.continuous_flow.comp
      (f := fun p : ℝ × ℝ × M => (-((p.2.1 + p.1 * (1 - p.2.1)) * T₁), p.2.2))
      (by fun_prop))).continuousOn
    (fun p hp => hW0 p.2.2 hp.2.2 _)
    (s₁ := fun p : ℝ × M => s (F.Θ (-T₁) p.2))
    (hs.comp ((F.continuous_flow_at _).comp continuous_snd).continuousOn
      fun p hp => mem_image_of_mem _ hp.2)
    fun p hp => by simpa using hsW _ hp.2
  -- the spinors on the cap and their transport
  set V : ℝ → ℝ → ℝ × ℂ := fun t θ => L _ (velocity F.Θ ψ (t, θ, 0) (0, 1, 0)) with hV
  set m : ℝ → M := fun θ => moved F.Θ ψ (-T, θ, 0) with hm
  have hmc : Continuous m := (contMDiff_moved hflow.smooth hS.smooth).continuous.comp
    (f := fun θ : ℝ => (-T, θ, (0 : ℝ))) (by fun_prop)
  have hmτ : ∀ τ θ, moved F.Θ ψ (-(T + τ * T₁), θ, 0) = F.Θ (-(τ * T₁)) (m θ) := fun τ θ => by
    show F.Θ _ _ = F.Θ _ (F.Θ _ _)
    rw [← F.flow_add]
    ring_nf
  have hcap : Winds (fun θ => normal (S (0, m θ)) (V (-T) θ)) (-ν) :=
    hW (fun q => S (0, q))
      (hSc.comp (by fun_prop) fun q hq => ⟨left_mem_Icc.2 zero_le_one, hq⟩)
      fun q hq => by
        have h := hSp (0, q) ⟨left_mem_Icc.2 zero_le_one, hq⟩
        simp only [zero_mul, add_zero, neg_zero, F.flow_zero] at h
        simpa only [hWdef] using h
  have hhom := winds_of_homotopy
    (G := fun τ θ => normal (S (τ, m θ)) (V (-(T + τ * T₁)) θ)) (n := -ν) ?_ ?_ ?_
    (by simpa only [zero_mul, add_zero] using hcap)
  · have h1 : ∀ θ, S (1, m θ) = s (F.Θ (-T₁) (m θ)) := fun θ =>
      hrel (1, m θ) ⟨right_mem_Icc.2 zero_le_one, hloop θ⟩ fun t _ => by simp
    convert hhom using 2 with θ
    show normal (s (moved F.Θ ψ (-(T + T₁), θ, 0))) (V (-(T + T₁)) θ) = _
    rw [one_mul, h1 θ, show moved F.Θ ψ (-(T + T₁), θ, 0) = F.Θ (-T₁) (m θ) by
      simpa only [one_mul] using hmτ 1 θ]
  · exact continuous_normal.comp_continuousOn
      (f := fun p : ℝ × ℝ => (S (p.1, m p.2), V (-(T + p.1 * T₁)) p.2))
      ((hSc.comp (continuous_fst.prodMk (hmc.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hloop p.2⟩).prodMk ((continuous_apply_velocity hflow hS.smooth hLc
          (0, 1, 0)).comp (f := fun p : ℝ × ℝ => (-(T + p.1 * T₁), p.2)) (by fun_prop)).continuousOn)
  · intro τ hτ θ
    obtain ⟨hsp1, hsp2⟩ := hSp (τ, m θ) ⟨hτ, hloop θ⟩
    simp only [zero_mul, add_zero] at hsp1
    rw [← hmτ, hWdef] at hsp1
    simp only at hsp1
    set a : ℝ × ℝ × ℝ := (-(T + τ * T₁), θ, 0)
    set D := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (moved F.Θ ψ) a
    refine normal_ne_zero (fun h => ?_) hsp1 hsp2 fun ρ e => ?_
    · rw [← velocity_fst hflow hS.smooth] at h
      have e := hinjd _ θ (a₁ := (1, 0, 0)) (a₂ := 0)
        ((hLi _ (h.trans (map_zero _).symm)).trans (map_zero D).symm)
      simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
    · rw [← velocity_fst hflow hS.smooth, ← map_smul] at e
      have e' := hinjd _ θ (a₁ := (0, 1, 0)) (a₂ := ρ • (1, 0, 0))
        ((hLi _ e).trans (map_smul D ρ _).symm)
      have e'' : ((0, 1, 0) : ℝ × ℝ × ℝ) = ρ • ((1, 0, 0) : ℝ × ℝ × ℝ) := e'
      simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e''
  · intro τ _ θ
    have hp := periodic_velocity hflow hS.smooth hS.periodic
    have hpm : m (θ + 2 * π) = m θ := congrArg (F.Θ (-T)) (hS.periodic θ)
    have hpv := congrArg (fun p : TangentBundle (𝓡 3) M => L p.1 p.2) (hp (-(T + τ * T₁)) θ)
    simp only at hpv
    simp only [V, hpm]
    rw [hpv]

variable (B : LowerFlow.Bands F L) (i : Fin g)

omit [CompactSpace M] in
/-- The carried angle vector of a band is no multiple of the field. -/
theorem normal_side_ne_zero (hLi : ∀ q, Injective (L q)) {δ θ : ℝ} (hδ : |δ| ≤ B.ε i)
    {s : ℂ × ℂ} (hs : IsSpinor (L (B.param i (δ, θ)) (w (B.param i (δ, θ)))) s) (hs0 : s ≠ 0) :
    normal s (F.levelVector i L (sideLoop (B.R i) δ θ) (sideVel (B.R i) θ)) ≠ 0 := by
  have hp : (δ, θ) ∈ B.strip i := ⟨abs_le.1 hδ, mem_univ _⟩
  have hm := B.sideLoop_mem i hp
  have hne := fun r => F.levelVector_ne_smul F i L rfl rfl hLi hm.1 hm.2
    (U := sideVel (B.R i) θ)
    (ne_smul_saddleField (cross_sideVel (B.isRadius i).1 δ θ).ne') zero_le_one le_rfl
    (add_zero (1 : ℝ)) (r := r)
  simp only [one_smul, zero_smul, add_zero] at hne
  refine normal_ne_zero (fun e => F.ne_zero_of_level
    (F.exit_mem_level (B.crossing i δ θ hδ) : B.param i (δ, θ) ∈ F.level)
    (hLi _ (e.trans (map_zero _).symm))) hs hs0 fun r e => hne r ?_
  rw [e, F.exitMap_sideLoop]
  rfl

omit [CompactSpace M] in
/-- **Rows of an annulus** in a band on which a lift is given turn alike. -/
theorem winds_row_of_annulus (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {a b : ℝ} (hab : a ≤ b) (ha : -B.ε i ≤ a) (hb : b ≤ B.ε i)
    {s : M → ℂ × ℂ} (hs : ContinuousOn s (B.param i '' (Icc a b ×ˢ univ)))
    (hsp : ∀ q ∈ B.param i '' (Icc a b ×ˢ univ), IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) {n : ℤ}
    (h : Winds (fun θ => normal (s (B.param i (a, θ)))
      (F.levelVector i L (sideLoop (B.R i) a θ) (sideVel (B.R i) θ))) n) :
    Winds (fun θ => normal (s (B.param i (b, θ)))
      (F.levelVector i L (sideLoop (B.R i) b θ) (sideVel (B.R i) θ))) n := by
  set δ : ℝ → ℝ := fun τ => a + τ * (b - a) with hδ
  have hI : ∀ τ ∈ Icc (0 : ℝ) 1, δ τ ∈ Icc a b := fun τ hτ =>
    ⟨by simp only [δ]; nlinarith [hτ.1, hτ.2], by simp only [δ]; nlinarith [hτ.1, hτ.2]⟩
  have hδε : ∀ τ ∈ Icc (0 : ℝ) 1, |δ τ| ≤ B.ε i := fun τ hτ =>
    abs_le.2 ⟨ha.trans (hI τ hτ).1, (hI τ hτ).2.trans hb⟩
  have := winds_of_homotopy (G := fun τ θ => normal (s (B.param i (δ τ, θ)))
    (F.levelVector i L (sideLoop (B.R i) (δ τ) θ) (sideVel (B.R i) θ))) (n := n) ?_ ?_ ?_
    (by simpa [δ] using h)
  · simpa [δ] using this
  · refine continuous_normal.comp_continuousOn
      (f := fun p : ℝ × ℝ => (s (B.param i (δ p.1, p.2)),
        F.levelVector i L (sideLoop (B.R i) (δ p.1) p.2) (sideVel (B.R i) p.2))) ?_
    refine ((hs.comp ((B.continuousOn_param i).comp (by fun_prop)
      fun p hp => ⟨abs_le.1 (hδε p.1 hp.1), mem_univ _⟩)
        fun p hp => mem_image_of_mem _ (show (δ p.1, p.2) ∈ Icc a b ×ˢ univ from
          ⟨hI p.1 hp.1, mem_univ _⟩)).prodMk ?_)
    exact F.continuousOn_levelVector i L hLc
      ((continuous_sideLoop (B.R i)).comp (f := fun p : ℝ × ℝ => (δ p.1, p.2))
        (by fun_prop)).continuousOn ((continuous_sideVel (B.R i)).comp continuous_snd).continuousOn
      fun p hp => B.sideLoop_mem i (p := (δ p.1, p.2)) ⟨abs_le.1 (hδε p.1 hp.1), mem_univ _⟩
  · intro τ hτ θ
    obtain ⟨h1, h2⟩ := hsp _ (mem_image_of_mem _ (show (δ τ, θ) ∈ Icc a b ×ˢ univ from
      ⟨hI τ hτ, mem_univ _⟩))
    exact normal_side_ne_zero B i hLi (hδε τ hτ) h1 h2
  · intro τ _ θ
    have h1 : B.param i (δ τ, θ + 2 * π) = B.param i (δ τ, θ) := by
      simpa using B.param_add_int i (δ τ) θ 1
    simp only [h1, show F.levelVector i L (sideLoop (B.R i) (δ τ) (θ + 2 * π))
      (sideVel (B.R i) (θ + 2 * π)) = _ from B.periodic_levelVector_side i (δ τ) θ]

/-- A surface through a row of a band, moving across the rows at the rate `k`. -/
def rowMap (R m k : ℝ) (x : ℝ × ℝ) : M :=
  F.exitMap i (axes (sideLoop R (m + k * Real.sin x.2) x.1))

omit [CompactSpace M] in
/-- The surface through a row, its value and its derivative along the row. -/
theorem rowMap_spec {m k : ℝ} (hk : |m| + |k| ≤ B.ε i) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (rowMap (F := F) i (B.R i) m k) ∧
    (∀ x, F.f (rowMap (F := F) i (B.R i) m k x) = F.c) ∧
    (∀ θ, rowMap (F := F) i (B.R i) m k (θ, 0) = B.param i (m, θ)) ∧
    ∀ θ (v : ℝ × ℝ),
      L _ (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (rowMap (F := F) i (B.R i) m k) (θ, 0) v) =
        F.levelVector i L (sideLoop (B.R i) m θ) (v.1 • sideVel (B.R i) θ + (v.2 * k, 0)) := by
  have hδ : ∀ l, |m + k * Real.sin l| ≤ B.ε i := fun l => by
    refine ((abs_add_le _ _).trans (add_le_add le_rfl ?_)).trans hk
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one l)
  have hmem : ∀ x : ℝ × ℝ, axes (sideLoop (B.R i) (m + k * Real.sin x.2) x.1) ∈ (F.e i).target ∧
      F.point i (sideLoop (B.R i) (m + k * Real.sin x.2) x.1) ∈ F.crossing := fun x =>
    B.sideLoop_mem i (p := (m + k * Real.sin x.2, x.1)) ⟨abs_le.1 (hδ x.2), mem_univ _⟩
  set Λ : ℝ × ℝ → ℝ × ℂ := fun x => sideLoop (B.R i) (m + k * Real.sin x.2) x.1 with hΛ
  have hΛc : ContDiff ℝ ∞ Λ := by
    refine ((contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)))).prodMk
      (contDiff_const.mul ?_)
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hg : ∀ x, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun Y => F.exitMap i (axes Y)) (Λ x) := fun x =>
    (F.contMDiffAt_exitMap i (hmem x).1 (hmem x).2).comp (Λ x)
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (rowMap (F := F) i (B.R i) m k) := fun x =>
    (hg x).comp x hΛc.contMDiff.contMDiffAt
  refine ⟨hsm, fun x => F.exit_mem_level (hmem x).2, fun θ => ?_, fun θ v => ?_⟩
  · show F.exitMap i (axes (sideLoop (B.R i) (m + k * Real.sin 0) θ)) = _
    rw [F.exitMap_sideLoop, Real.sin_zero, mul_zero, add_zero]
    rfl
  have hΛ0 : Λ (θ, 0) = sideLoop (B.R i) m θ := by simp [Λ]
  have hA : HasFDerivAt Λ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sideVel (B.R i) θ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((k, 0) : ℝ × ℂ)) (θ, 0) := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => sideLoop (B.R i) m x.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sideVel (B.R i) θ)) (θ, 0) :=
      (HasFDerivAt.comp (f := Prod.fst) (θ, (0 : ℝ))
        (hasDerivAt_sideLoop (B.R i) m θ).hasFDerivAt hasFDerivAt_fst).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => ((k * Real.sin x.2, 0) : ℝ × ℂ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((k, 0) : ℝ × ℂ)) (θ, 0) := by
      have hd : HasDerivAt (fun l => ((k * Real.sin l, 0) : ℝ × ℂ)) (k, 0) 0 := by
        simpa using ((Real.hasDerivAt_sin 0).const_mul k).prodMk (hasDerivAt_const 0 (0 : ℂ))
      exact (HasFDerivAt.comp (f := Prod.snd) (θ, (0 : ℝ)) hd.hasFDerivAt hasFDerivAt_snd).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [Λ, sideLoop]
  have hd := (((hg (θ, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (θ, 0)
    hA.hasMFDerivAt).mfderiv
  rw [F.levelVector_eq i L (by rw [← hΛ0]; exact (hmem (θ, 0)).1)
    (by rw [← hΛ0]; exact (hmem (θ, 0)).2)]
  have key : ∀ Y, Λ (θ, 0) = Y → ∀ V : ℝ × ℂ,
      L (F.exitMap i (axes (Λ (θ, 0))))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y)) (Λ (θ, 0)) V) =
      L (F.exitMap i (axes Y)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y)) Y V) := by
    rintro _ rfl V
    rfl
  refine Eq.trans ?_ (key _ hΛ0 _)
  have hv : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sideVel (B.R i) θ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((k, 0) : ℝ × ℂ)) v =
      v.1 • sideVel (B.R i) θ + (v.2 * k, 0) := by simp
  refine congrArg (L _) ((congrArg (fun A => A v) hd).trans ?_)
  rw [← hv]
  rfl

/-- **The turns along a row with the base point before it.** -/
theorem exists_row_winds (hC : ∀ j, IsCompact (F.circle j)) (hne : ∀ j, (F.circle j).Nonempty)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {m d θ₀ : ℝ} (hd : 0 < d) (hdm : d < m) (hm : m < B.ε i) :
    ∃ P : Set M, IsCompact P ∧
      (∀ q ∈ P, q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing →
        F.exit q ≠ B.param i (d, θ₀) ∧ ∀ j, F.exit q ∉ F.circle j)) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s P → (∀ q ∈ P, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
        Winds (fun θ => normal (s (B.param i (m, θ)))
          (F.levelVector i L (sideLoop (B.R i) m θ) (sideVel (B.R i) θ))) (B.o i) := by
  set k : ℝ := -(min m (B.ε i - m) / 2) with hkdef
  have hm0 : 0 < m := hd.trans hdm
  have hk0 : k < 0 := neg_lt_zero.2 (half_pos (lt_min hm0 (sub_pos.2 hm)))
  have hk : |m| + |k| ≤ B.ε i := by
    rw [abs_of_pos hm0, abs_of_neg hk0]
    simp only [k, neg_neg]
    linarith [min_le_right m (B.ε i - m), lt_min hm0 (sub_pos.2 hm)]
  obtain ⟨hψ, hψf, hψ0, hψd⟩ := rowMap_spec B i hk
  set ψ : ℝ × ℝ → M := rowMap (F := F) i (B.R i) m k with hψdef
  have hs0 : ∀ δ θ, |δ| ≤ B.ε i → B.param i (δ, θ) ∈ F.level := fun δ θ h =>
    F.exit_mem_level (B.crossing i δ θ h)
  have hoffc : ∀ δ θ, |δ| ≤ B.ε i → δ ≠ 0 → ∀ j, B.param i (δ, θ) ∉ F.circle j := by
    intro δ θ hδ h0 j hj
    obtain ⟨θ', e⟩ := (B.mem_circle_iff_param hC hne).1 hj
    rcases eq_or_ne j i with rfl | hji
    · exact h0 (B.eq_of_param j ⟨abs_le.1 hδ, mem_univ _⟩
        ⟨⟨by linarith [B.ε_pos j], (B.ε_pos j).le⟩, mem_univ _⟩ e.symm).1
    · exact disjoint_left.1 (B.disjoint hji)
        (mem_image_of_mem _ ⟨⟨by linarith [B.ε_pos j], (B.ε_pos j).le⟩, mem_univ θ'⟩)
        (show B.param j (0, θ') ∈ B.band i from e ▸ mem_image_of_mem _ ⟨abs_le.1 hδ, mem_univ _⟩)
  set Z : Set M := B.param i '' (Ioo 0 m ×ˢ univ)
  have hmε : |m| ≤ B.ε i := by rw [abs_of_pos hm0]; exact hm.le
  have hZs : ∀ q ∈ Z ∪ range (fun θ => ψ (θ, 0)), ∃ δ θ, |δ| ≤ B.ε i ∧ δ ≠ 0 ∧
      B.param i (δ, θ) = q := by
    rintro q (⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩ | ⟨θ, rfl⟩)
    · exact ⟨δ, θ, abs_le.2 ⟨by linarith [hδ.1, B.ε_pos i], by linarith [hδ.2]⟩, hδ.1.ne', rfl⟩
    · exact ⟨m, θ, hmε, hm0.ne', (hψ0 θ).symm⟩
  have hside : IsSided w F.Θ ψ Z F.a₀ (B.param i (d, θ₀)) := by
    refine ⟨hψ, fun θ => ?_, fun θ hθ θ' hθ' e => ?_, ?_, mem_image_of_mem _ ⟨⟨hd, hdm⟩, mem_univ _⟩,
      fun θ hθ => ?_, fun θ => ?_, fun q hq => ?_, fun q hq q' hq' t e => ?_⟩
    · rw [hψ0, hψ0]
      simpa using B.param_add_int i m θ 1
    · simp only [hψ0] at e
      obtain ⟨-, n, hn⟩ := B.eq_of_param i ⟨abs_le.1 hmε, mem_univ θ⟩
        ⟨abs_le.1 hmε, mem_univ θ'⟩ e
      simp only at hn
      have h1 : (n : ℝ) < 1 := by nlinarith [hθ.1, hθ'.2, Real.two_pi_pos]
      have h2 : (-1 : ℝ) < n := by nlinarith [hθ.2, hθ'.1, Real.two_pi_pos]
      have h3 : n = 0 := by
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [h3] at hn
      simpa using hn.symm
    · exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
        ((B.continuousOn_param i).mono fun p hp =>
          ⟨⟨by linarith [hp.1.1, B.ε_pos i], by linarith [hp.1.2]⟩, mem_univ _⟩)
    · obtain ⟨⟨δ, θ'⟩, ⟨hδ, -⟩, e⟩ := hθ
      rw [hψ0] at e
      exact hδ.2.ne (B.eq_of_param i
        ⟨⟨by linarith [hδ.1, B.ε_pos i], by linarith [hδ.2]⟩, mem_univ _⟩
        ⟨abs_le.1 hmε, mem_univ _⟩ e).1
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with l hl
      have h1 := Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2
      have h2 := Real.sin_le_one l
      have h3 : -m < k := neg_lt_neg (by linarith [min_le_left m (B.ε i - m)])
      refine ⟨(m + k * Real.sin l, θ), ⟨⟨?_, by nlinarith⟩, mem_univ _⟩,
        (F.exitMap_sideLoop i (B.R i) _ θ).symm⟩
      nlinarith
    · obtain ⟨δ, θ, hδ, h0, rfl⟩ := hZs q hq
      exact ⟨F.ne_zero_of_level (hs0 δ θ hδ),
        (F.tendsto_atBot_of_level (hs0 δ θ hδ)).resolve_right
          fun ⟨j, hj⟩ => hoffc δ θ hδ h0 j hj⟩
    · obtain ⟨δ, θ, hδ, -, rfl⟩ := hZs q hq
      obtain ⟨δ', θ', hδ', -, rfl⟩ := hZs q' hq'
      have h1 := F.exit_flow (F.mem_crossing_of_level (hs0 δ θ hδ)) t
      rw [e, F.exit_level (hs0 δ' θ' hδ'), F.exit_level (hs0 δ θ hδ)] at h1
      exact h1.symm
  have hflow := isFlow F
  have hinjd : ∀ t θ, Injective (velocity F.Θ ψ (t, θ, 0)) := fun t θ => by
    refine injective_velocity hflow hψ F.f_smooth hψf
      (F.increasing _ (F.ne_zero_of_level (hψf (θ, 0)))) ?_ t
    refine (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (θ, 0))).2 fun v hv => ?_
    have h := (hψd θ v).symm.trans ((congrArg (L _) hv).trans (map_zero _))
    have hmem := B.sideLoop_mem i (p := (m, θ)) ⟨abs_le.1 hmε, mem_univ _⟩
    set A : ℝ × ℂ := v.1 • sideVel (B.R i) θ + (v.2 * k, 0) with hA
    obtain ⟨r, hr⟩ : ∃ r : ℝ, A = r • saddleField (sideLoop (B.R i) m θ) := by
      by_contra hn
      push Not at hn
      exact F.mfderiv_exitMap_ne_zero i hmem.1 hmem.2 hn (hLi _ (h.trans (map_zero _).symm))
    have hR0 : ((B.R i : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (B.isRadius i).1.ne') (Complex.exp_ne_zero _)
    have h2 := congrArg Prod.snd hr
    have h1 := congrArg Prod.fst hr
    simp [A, sideVel, sideLoop, saddleField] at h1 h2
    have h3 : (v.1 : ℂ) * Complex.I = (r : ℂ) := mul_left_cancel₀ hR0 (by
      linear_combination h2)
    have hr0 : r = 0 := by simpa using (congrArg Complex.re h3).symm
    have hv1 : v.1 = 0 := by simpa [hr0] using congrArg Complex.im h3
    exact Prod.ext hv1 (by
      rw [hr0, zero_mul, neg_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hk0.ne)
  have h0v : ∀ θ (v : ℝ × ℝ),
      L _ (velocity F.Θ ψ (0, θ, 0) (0, v)) =
        F.levelVector i L (sideLoop (B.R i) m θ) (v.1 • sideVel (B.R i) θ + (v.2 * k, 0)) := by
    intro θ v
    rw [← hψd θ v]
    have hinr : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y : ℝ × ℝ => ((0 : ℝ), y)) (θ, 0)
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
      ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_id _)).hasMFDerivAt
    have hc := (((contMDiff_moved hflow.smooth hψ).mdifferentiableAt (by simp)
      (x := (0, θ, 0))).hasMFDerivAt.comp (θ, (0 : ℝ)) hinr).mfderiv
    have key : ∀ f : ℝ × ℝ → M, moved F.Θ ψ ∘ (fun y => ((0 : ℝ), y)) = f →
        L ((moved F.Θ ψ ∘ fun y => ((0 : ℝ), y)) (θ, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (moved F.Θ ψ ∘ fun y => ((0 : ℝ), y)) (θ, 0) v) =
        L (f (θ, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (θ, 0) v) := by
      rintro _ rfl
      rfl
    exact (congrArg (fun A => L _ (A v)) hc).symm.trans
      (key ψ (funext fun y => F.flow_zero _))
  obtain ⟨ν, hν, hνD⟩ := exists_sign hflow hψ hLi hLc hinjd
  have hνo : ν = -B.o i := by
    have hmem := B.sideLoop_mem i (p := (m, 0)) ⟨abs_le.1 hmε, mem_univ _⟩
    obtain ⟨D, hD, hDt⟩ := F.exists_triple_levelVector i L hLc hLi hmem.1 hmem.2
      (B.det_pos i (sideLoop (B.R i) m 0) hmε
        (by simp [sideLoop, abs_of_pos (B.isRadius i).1]))
    have h := hνD 0 0
    have hpt : moved F.Θ ψ (0, 0, 0) = F.exitMap i (axes (sideLoop (B.R i) m 0)) :=
      (F.flow_zero _).trans ((hψ0 0).trans (F.exitMap_sideLoop i _ _ _).symm)
    rw [h0v 0 (1, 0), h0v 0 (0, 1)] at h
    have hN : ∀ q, q = F.exitMap i (axes (sideLoop (B.R i) m 0)) → L q (w q) =
        L (F.exitMap i (axes (sideLoop (B.R i) m 0)))
          (w (F.exitMap i (axes (sideLoop (B.R i) m 0)))) := by
      rintro _ rfl
      rfl
    rw [hN _ hpt, hDt] at h
    simp [triple, sideVel, sideLoop, saddleField] at h
    rcases hν with rfl | rfl <;> rcases B.o_eq i with e | e <;> rw [e] at hD <;>
      simp at h hD ⊢ <;> simp [e] <;>
      nlinarith [mul_pos (neg_pos.2 hk0) (mul_pos (B.isRadius i).1 (B.isRadius i).1)]
  obtain ⟨P, T, hT, hP, hPs, hloop, hW⟩ :=
    exists_cap_winds_below hside hLi hLc hinjd hν hνD
  set Cyl : Set M := (fun q : ℝ × ℝ => moved F.Θ ψ (q.1, q.2, 0)) '' (Icc (-T) 0 ×ˢ Icc 0 (2 * π))
  have hcyl : ∀ t ∈ uIcc (-T) 0, ∀ θ, moved F.Θ ψ (t, θ, 0) ∈ Cyl := fun t ht θ => by
    rw [uIcc_of_le (neg_nonpos.2 hT)] at ht
    have hp : Periodic (fun θ => moved F.Θ ψ (t, θ, 0)) (2 * π) := fun θ =>
      congrArg (F.Θ t) (hside.periodic θ)
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ (by positivity) θ
    exact ⟨(t, y), ⟨ht, Ico_subset_Icc_self hy⟩, e.symm⟩
  refine ⟨P ∪ Cyl, hP.union ((isCompact_Icc.prod isCompact_Icc).image
    ((contMDiff_moved hflow.smooth hψ).continuous.comp (by fun_prop))), ?_, fun s hs hsp => ?_⟩
  · rintro q (hq | ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩)
    · obtain ⟨hb, hw0, hlim, hz⟩ := hPs q hq
      refine ⟨hb, hw0, fun hc => ⟨fun e => hz (-F.time q) ?_, fun j hj => ?_⟩⟩
      · rw [← e]
        exact F.flow_neg _ q
      · refine F.a₀_ne j (tendsto_nhds_unique hj.2 ?_)
        exact (hlim.comp (tendsto_atBot_add_const_right atBot (F.time q) tendsto_id)).congr
          fun t => F.flow_add t (F.time q) q
    · have hl : ψ (θ, 0) ∈ F.level := hψf (θ, 0)
      refine ⟨F.flow_mem_below (F.mem_below_of_level hl) ht.2,
        F.ne_zero_of_crossing (F.flow_mem_crossing (F.mem_crossing_of_level hl) t), fun _ => ?_⟩
      show F.exit (F.Θ t (ψ (θ, 0))) ≠ _ ∧ ∀ j, F.exit (F.Θ t (ψ (θ, 0))) ∉ _
      rw [F.exit_flow (F.mem_crossing_of_level hl), F.exit_level hl, hψ0]
      exact ⟨fun e => hdm.ne' (B.eq_of_param i ⟨abs_le.1 hmε, mem_univ _⟩
        ⟨⟨by linarith [B.ε_pos i], by linarith⟩, mem_univ _⟩ e).1, hoffc m θ hmε hm0.ne'⟩
  · have hv0 : ∀ θ, normal (s (moved F.Θ ψ (0, θ, 0))) (L _ (velocity F.Θ ψ (0, θ, 0) (0, 1, 0))) =
        normal (s (B.param i (m, θ)))
          (F.levelVector i L (sideLoop (B.R i) m θ) (sideVel (B.R i) θ)) := fun θ => by
      rw [show L _ (velocity F.Θ ψ (0, θ, 0) (0, 1, 0)) = _ from h0v θ (1, 0),
        show moved F.Θ ψ (0, θ, 0) = B.param i (m, θ) from (F.flow_zero _).trans (hψ0 θ)]
      simp [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl]
    have hmem0 : ∀ θ, B.param i (m, θ) ∈ Cyl := fun θ => by
      have := hcyl 0 right_mem_uIcc θ
      rwa [show moved F.Θ ψ (0, θ, 0) = B.param i (m, θ) from (F.flow_zero _).trans (hψ0 θ)] at this
    have hrow : Continuous fun θ => B.param i (m, θ) := (B.continuousOn_param i).comp_continuous
      (by fun_prop) fun θ => ⟨abs_le.1 hmε, mem_univ _⟩
    obtain ⟨n, hn⟩ := exists_winds (g := fun θ => normal (s (B.param i (m, θ)))
      (F.levelVector i L (sideLoop (B.R i) m θ) (sideVel (B.R i) θ)))
      (continuous_normal.comp (f := fun θ => (s (B.param i (m, θ)),
        F.levelVector i L (sideLoop (B.R i) m θ) (sideVel (B.R i) θ)))
        ((hs.comp_continuous hrow fun θ => Or.inr (hmem0 θ)).prodMk
          (F.continuous_levelVector i L hLc
            ((continuous_sideLoop (B.R i)).comp (continuous_const.prodMk continuous_id))
            (continuous_sideVel _) fun θ => B.sideLoop_mem i (p := (m, θ))
              ⟨abs_le.1 hmε, mem_univ _⟩)))
      (fun θ => normal_side_ne_zero B i hLi hmε (hsp _ (Or.inr (hmem0 θ))).1
        (hsp _ (Or.inr (hmem0 θ))).2)
      fun θ => by
        simp only [show B.param i (m, θ + 2 * π) = B.param i (m, θ) by
          simpa using B.param_add_int i m θ 1, show F.levelVector i L (sideLoop (B.R i) m (θ + 2 * π))
          (sideVel (B.R i) (θ + 2 * π)) = _ from B.periodic_levelVector_side i m θ]
    have := winds_eq_of_cylinder hflow hψ hside.periodic hLi hLc hinjd (hs.mono subset_union_right)
      (fun q hq => hsp q (Or.inr hq)) hcyl
      (hW s (hs.mono subset_union_left) fun q hq => hsp q (Or.inl hq))
      (show Winds _ n by simpa only [hv0] using hn)
    rw [hνo, neg_neg] at this
    exact this ▸ hn

end FloerTheory.InfinityRank
