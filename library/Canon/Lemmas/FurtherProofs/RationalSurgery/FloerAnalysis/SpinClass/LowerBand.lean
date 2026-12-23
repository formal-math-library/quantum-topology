/-
Discs across the stable lines and their flow lines to the level.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerAnnulus
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LoopTurning

/-!
# Discs across the stable lines

A loop near a saddle on one side of the unstable plane bounds a disc across the stable line.  The
disc and the flow lines of the loop to the level form a compact set below the level without zeros;
its points which reach the level do so beside the circle, never on it.  In a lift of the field on
this set the vector carried to the level turns as the loop does, with the sign of the side and of
the orientation.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.capSet`: the disc with the flow lines.
* `FloerAnalysis.SpinClass.LowerFlow.capSet_spec`: its properties.
* `FloerAnalysis.SpinClass.LowerFlow.winds_cap`: the turns.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- The cylinder in the coordinates of the axes. -/
theorem cylPoint_eq (R δ θ : ℝ) :
    cylPoint R δ θ = axes (δ, (R : ℂ) * Complex.exp (θ * Complex.I)) := by
  ext k
  fin_cases k <;> simp [cylPoint, axes, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The size of a point given by the axes. -/
theorem norm_axes_le (Y : ℝ × ℂ) : ‖axes Y‖ ≤ |Y.1| + ‖Y.2‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have h := Complex.sq_norm Y.2
  rw [Complex.normSq_apply] at h
  simp [axes, Fin.sum_univ_three]
  nlinarith [mul_nonneg (abs_nonneg Y.1) (norm_nonneg Y.2), sq_abs Y.1]

namespace LowerFlow

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)
  (i : Fin g)

/-- The disc under a loop near the saddle, with the flow lines of the loop to the level. -/
def capSet (R : ℝ) (z : ℝ → ℝ × ℂ) : Set M :=
  F.point i '' (range (fun θ => (z θ).1) ×ˢ closedBall (0 : ℂ) R) ∪
    (fun q : ℝ × ℝ => F.Θ (q.1 * F.time (F.point i (z q.2))) (F.point i (z q.2))) ''
      (Icc 0 1 ×ˢ univ)

variable {F} {i} {R ε : ℝ} (hR : F.IsRadius i R) (hε : ε ≤ R / 2)
  (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing)

include hR

omit [T2Space M] in
/-- The coordinates of the discs are in the chart and below. -/
theorem mem_target_of_small {Y : ℝ × ℂ} (h1 : |Y.1| ≤ R / 2) (h2 : ‖Y.2‖ ≤ R) :
    axes Y ∈ ball (0 : R3) (3 * R) ∧ axes Y ∈ (F.e i).target ∧ F.f (F.point i Y) < F.c := by
  have hb : axes Y ∈ ball (0 : R3) (3 * R) :=
    mem_ball_zero_iff.2 ((norm_axes_le Y).trans_lt (by linarith [hR.1]))
  exact ⟨hb, (hR.2 _ hb).1, (hR.2 _ hb).2⟩

/-- A point of the stable line does not reach the level. -/
theorem notMem_crossing_axis {δ : ℝ} (hδ : |δ| ≤ R / 2) : F.point i (δ, 0) ∉ F.crossing := by
  intro h
  have he : ∀ s, expDiag ![-1, 1, 1] s (axes (δ, 0)) = Real.exp (-s) • axes (δ, 0) := fun s => by
    simpa using expDiag_eq_smul (c := -1) (y := axes (δ, 0))
      (fun k => by fin_cases k <;> simp [axes]) s
  have hflow : ∀ t, 0 ≤ t →
      F.Θ t (F.point i (δ, 0)) = (F.e i).symm (Real.exp (-t) • axes (δ, 0)) := fun t ht => by
    have := (F.linear i).eq_symm F.field_smooth (F.integral (F.point i (δ, 0))) (u := axes (δ, 0))
      (a := -Real.log 2) (b := t + 1) (t₀ := 0) ⟨by linarith [Real.log_pos one_lt_two], by linarith⟩
      (F.flow_zero _) (fun s hs => ?_) t ⟨by linarith [Real.log_pos one_lt_two], by linarith⟩
    · rwa [sub_zero, he] at this
    · rw [sub_zero, he]
      refine (hR.2 _ (mem_ball_zero_iff.2 ?_)).1
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 : Real.exp (-s) ≤ 2 := by
        rw [← Real.exp_log two_pos]
        exact Real.exp_le_exp.2 (by linarith [hs.1])
      have h3 := norm_axes_le ((δ, 0) : ℝ × ℂ)
      simp only [norm_zero, add_zero] at h3
      calc Real.exp (-s) * ‖axes (δ, 0)‖ ≤ 2 * (R / 2) :=
            mul_le_mul h2 (h3.trans hδ) (norm_nonneg _) two_pos.le
        _ < 3 * R := by linarith [hR.1]
  have hlim : Tendsto (fun t => F.f (F.Θ t (F.point i (δ, 0)))) atTop (𝓝 (F.f (F.a i))) := by
    refine (F.f_smooth.continuous.tendsto _).comp ?_
    have h2 : Tendsto (fun t => Real.exp (-t) • axes (δ, 0)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const (axes (δ, 0))
    have h3 := ((F.e i).continuousAt_symm
      (hR.2 0 (mem_ball_self (by linarith [hR.1]))).1).tendsto.comp h2
    rw [← F.e_a i, (F.e i).left_inv (F.mem_e i)] at h3
    exact h3.congr' ((eventually_ge_atTop 0).mono fun t ht => (hflow t ht).symm)
  have hmono := (F.strictMono_flow (F.ne_zero_of_crossing h)).monotone.ge_of_tendsto hlim
    (F.time (F.point i (δ, 0)))
  exact absurd (F.a_lt i) (not_lt.2 ((le_of_eq (F.exit_mem_level h).symm).trans hmono))

include hε hcr

/-- A point of a disc off the stable line exits as a point of the cylinder nearer the plane. -/
theorem exists_cylinder {Y : ℝ × ℂ} (h1 : |Y.1| ≤ ε) (h2 : ‖Y.2‖ ≤ R) (h0 : Y.2 ≠ 0) :
    F.point i Y ∈ F.crossing ∧ |Y.1 * ‖Y.2‖ / R| ≤ |Y.1| ∧
      ∃ θ, F.exit (F.point i Y) = F.annulus i R (Y.1 * ‖Y.2‖ / R, θ) := by
  have hb : 0 < ‖Y.2‖ := norm_pos_iff.2 h0
  have hRp := hR.1
  set t := Real.log (R / ‖Y.2‖) with ht
  have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hb).2 h2)
  have hexp : Real.exp t = R / ‖Y.2‖ := Real.exp_log (div_pos hRp hb)
  have hle : |Y.1 * ‖Y.2‖ / R| ≤ |Y.1| := by
    rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos hRp, div_le_iff₀ hRp]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hform : ∀ s, expDiag ![-1, 1, 1] s (axes Y) =
      axes (Real.exp (-s) * Y.1, (Real.exp s : ℂ) * Y.2) := fun s => by
    ext k
    fin_cases k <;>
      simp [expDiag, axes, Complex.mul_re, Complex.mul_im, -Complex.ofReal_exp]
  have hflow := (F.linear i).eq_symm F.field_smooth (F.integral (F.point i Y)) (u := axes Y)
    (a := -Real.log (3 / 2)) (b := t + Real.log (3 / 2)) (t₀ := 0)
    ⟨by linarith [Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)],
      by linarith [Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)]⟩ (F.flow_zero _)
    (fun s hs => ?_) t ⟨by linarith [Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)],
      by linarith [Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)]⟩
  swap
  · rw [sub_zero, hform]
    refine (hR.2 _ (mem_ball_zero_iff.2 ((norm_axes_le _).trans_lt ?_))).1
    have e1 : Real.exp (-s) ≤ 3 / 2 := by
      rw [← Real.exp_log (show (0 : ℝ) < 3 / 2 by norm_num)]
      exact Real.exp_le_exp.2 (by linarith [hs.1])
    have e2 : Real.exp s * ‖Y.2‖ ≤ 3 / 2 * R := by
      have h3 : Real.exp s ≤ 3 / 2 * (R / ‖Y.2‖) := by
        rw [← hexp, ← Real.exp_log (show (0 : ℝ) < 3 / 2 by norm_num), ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hs.2])
      calc Real.exp s * ‖Y.2‖ ≤ 3 / 2 * (R / ‖Y.2‖) * ‖Y.2‖ :=
            mul_le_mul_of_nonneg_right h3 hb.le
        _ = 3 / 2 * R := by field_simp
    simp only [abs_mul, Real.abs_exp, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos s).le]
    nlinarith [mul_le_mul e1 h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  rw [sub_zero, hform] at hflow
  have hcyl : F.Θ t (F.point i Y) = F.cyl i R (Y.1 * ‖Y.2‖ / R, Complex.arg Y.2) := by
    rw [hflow, cyl, cylPoint_eq]
    congr 3
    · rw [Real.exp_neg, hexp]
      field_simp
    · rw [hexp]
      conv_rhs => rw [show (R : ℂ) = ((R / ‖Y.2‖ : ℝ) : ℂ) * (‖Y.2‖ : ℂ) by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hb.ne'], mul_assoc,
        Complex.norm_mul_exp_arg_mul_I]
  have hc : F.point i Y ∈ F.crossing := by
    have h := F.flow_mem_crossing (hcr (Y.1 * ‖Y.2‖ / R) (Complex.arg Y.2) (hle.trans h1)) (-t)
    rwa [← hcyl, F.flow_neg] at h
  exact ⟨hc, hle, Complex.arg Y.2, by rw [annulus, ← hcyl, F.exit_flow hc]⟩

/-- **The cap.**  It is compact, below the level, without zeros, and exits only beside the
circle, in any set holding the band. -/
theorem capSet_spec {z : ℝ → ℝ × ℂ} (hz : Continuous z) (hzp : Periodic z (2 * π))
    (hside : ∀ θ, (z θ).1 ≠ 0) (h1 : ∀ θ, |(z θ).1| ≤ ε) (h2 : ∀ θ, ‖(z θ).2‖ ≤ R)
    (h3 : ∀ θ, (z θ).2 ≠ 0)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty)
    {V : Set M} (hV : ∀ δ θ, |δ| ≤ ε → F.annulus i R (δ, θ) ∈ V) :
    IsCompact (F.capSet i R z) ∧ ∀ q ∈ F.capSet i R z,
      q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ∈ V \ F.circle i) := by
  have hband : ∀ δ θ, |δ| ≤ ε → δ ≠ 0 → F.annulus i R (δ, θ) ∈ V \ F.circle i :=
    fun δ θ hδ h0 => ⟨hV δ θ hδ, fun h => by
      obtain ⟨θ', e⟩ := (mem_circle_iff hR hC hne).1 h
      have := hinj 0 θ' δ θ (by simpa using (abs_nonneg δ).trans hδ) hδ e
      exact h0 (congrArg (fun v : R3 => v 0) this).symm⟩
  have hexit : ∀ Y : ℝ × ℂ, |Y.1| ≤ ε → ‖Y.2‖ ≤ R → Y.2 ≠ 0 → Y.1 ≠ 0 →
      F.exit (F.point i Y) ∈ V \ F.circle i := fun Y a b c d => by
    obtain ⟨-, hle, θ, e⟩ := exists_cylinder hR hε hcr a b c
    exact e ▸ hband _ θ (hle.trans a)
      (div_ne_zero (mul_ne_zero d (norm_ne_zero_iff.2 c)) hR.1.ne')
  have hcz : ∀ θ, F.point i (z θ) ∈ F.crossing := fun θ =>
    (exists_cylinder hR hε hcr (h1 θ) (h2 θ) (h3 θ)).1
  have hzc : Continuous fun θ => F.point i (z θ) := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (g := (F.e i).symm) (f := fun θ => axes (z θ))
      ((F.e i).continuousAt_symm (mem_target_of_small hR ((h1 θ).trans hε) (h2 θ)).2.1)
      (axes.continuous.comp hz).continuousAt
  have hr : IsCompact (range fun θ => (z θ).1) :=
    Periodic.compact_of_continuous (fun θ => congrArg Prod.fst (hzp θ)) Real.two_pi_pos.ne'
      (continuous_fst.comp hz)
  refine ⟨(((hr.prod (isCompact_closedBall _ _)).image_of_continuousOn fun Y hY => ?_).union ?_),
    ?_⟩
  · obtain ⟨θ, e⟩ := hY.1
    exact (ContinuousAt.comp (g := (F.e i).symm) (f := axes)
      ((F.e i).continuousAt_symm (mem_target_of_small hR (Y := Y)
        (e ▸ (h1 θ).trans hε) (mem_closedBall_zero_iff.1 hY.2)).2.1)
      axes.continuous.continuousAt).continuousWithinAt
  · have ht : Continuous fun θ => F.time (F.point i (z θ)) :=
      F.continuousOn_time.comp_continuous hzc hcz
    have hg : Continuous fun q : ℝ × ℝ =>
        F.Θ (q.1 * F.time (F.point i (z q.2))) (F.point i (z q.2)) :=
      F.continuous_flow.comp
        ((continuous_fst.mul (ht.comp continuous_snd)).prodMk (hzc.comp continuous_snd))
    have hcopy : (fun q : ℝ × ℝ => F.Θ (q.1 * F.time (F.point i (z q.2))) (F.point i (z q.2))) ''
        (Icc 0 1 ×ˢ univ) =
        (fun q : ℝ × ℝ => F.Θ (q.1 * F.time (F.point i (z q.2))) (F.point i (z q.2))) ''
          (Icc 0 1 ×ˢ Icc 0 (2 * π)) := by
      refine (image_subset_iff.2 fun q hq => ?_).antisymm
        (image_mono (prod_mono le_rfl (subset_univ _)))
      obtain ⟨θ', hθ', e⟩ := hzp.exists_mem_Ico₀ Real.two_pi_pos q.2
      exact ⟨(q.1, θ'), ⟨hq.1, hθ'.1, hθ'.2.le⟩, by simp only [← e]⟩
    rw [hcopy]
    exact (isCompact_Icc.prod isCompact_Icc).image hg
  · rintro q (⟨Y, ⟨⟨θ, e⟩, hY⟩, rfl⟩ | ⟨⟨τ, θ⟩, ⟨hτ, -⟩, rfl⟩)
    · have a : |Y.1| ≤ ε := e ▸ h1 θ
      have b : ‖Y.2‖ ≤ R := mem_closedBall_zero_iff.1 hY
      have d : Y.1 ≠ 0 := e ▸ hside θ
      obtain ⟨hb, -, hlt⟩ := mem_target_of_small hR (a.trans hε) b
      refine ⟨hlt.le, ne_zero_of_ball hR hb fun h => d ?_, fun hc => ?_⟩
      · have := congrArg (fun v : R3 => v 0) h
        simpa [axes] using this
      · by_cases h0 : Y.2 = 0
        · exact absurd hc (by
            rw [show Y = (Y.1, 0) from Prod.ext rfl h0]
            exact notMem_crossing_axis hR (a.trans hε))
        · exact hexit Y a b h0 d
    · have hq := F.flow_mem_crossing (hcz θ) (τ * F.time (F.point i (z θ)))
      refine ⟨?_, F.ne_zero_of_crossing hq, fun _ => ?_⟩
      · have ht0 := F.time_nonneg
          (mem_target_of_small hR ((h1 θ).trans hε) (h2 θ)).2.2.le (hcz θ)
        exact le_trans ((F.strictMono_flow (F.ne_zero_of_crossing (hcz θ))).monotone
          (mul_le_of_le_one_left ht0 hτ.2)) (le_of_eq (F.exit_mem_level (hcz θ)))
      · rw [F.exit_flow (hcz θ)]
        exact hexit _ (h1 θ) (h2 θ) (h3 θ) (hside θ)

/-- **The turns of the cap.** -/
theorem winds_cap (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {o σ : ℤ} (ho : o = 1 ∨ o = -1) (hσ : σ = 1 ∨ σ = -1)
    (hdet : ∀ Y : ℝ × ℂ, |Y.1| ≤ ε → ‖Y.2‖ ≤ R →
      0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap)
    {z U : ℝ → ℝ × ℂ} (hz : Continuous z) (hU : Continuous U) (hzp : Periodic z (2 * π))
    (hUp : Periodic U (2 * π)) (hside : ∀ θ, 0 < (σ : ℝ) * (z θ).1)
    (h1 : ∀ θ, |(z θ).1| ≤ ε) (h2 : ∀ θ, ‖(z θ).2‖ ≤ R) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hcross : ∀ θ, 0 < ρ * (conj (z θ).2 * (U θ).2).im) {k : ℤ}
    (hk : Winds (fun θ => (z θ).2) k) {s : M → ℂ × ℂ} (hs : ContinuousOn s (F.capSet i R z))
    (hsp : ∀ q ∈ F.capSet i R z, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) :
    Winds (fun θ => normal (s (F.exitMap i (axes (z θ)))) (F.levelVector i L (z θ) (U θ)))
      (-(σ * o) * k) := by
  set C : Set (ℝ × ℂ) := range (fun θ => (z θ).1) ×ˢ closedBall (0 : ℂ) R with hCdef
  have hsmall : ∀ Y ∈ C, |Y.1| ≤ ε ∧ ‖Y.2‖ ≤ R := fun Y hY => by
    obtain ⟨θ, e⟩ := hY.1
    exact ⟨e ▸ h1 θ, mem_closedBall_zero_iff.1 hY.2⟩
  have ht : ∀ Y ∈ C, axes Y ∈ (F.e i).target := fun Y hY =>
    (mem_target_of_small hR ((hsmall Y hY).1.trans hε) (hsmall Y hY).2).2.1
  have hCc : Convex ℝ C :=
    (isPreconnected_range (continuous_fst.comp hz)).ordConnected.convex.prod (convex_closedBall 0 R)
  have hmem : ∀ Y ∈ C, F.point i Y ∈ F.capSet i R z := fun Y hY => Or.inl ⟨Y, hY, rfl⟩
  have hzC : ∀ θ, z θ ∈ C := fun θ => ⟨⟨θ, rfl⟩, mem_closedBall_zero_iff.2 (h2 θ)⟩
  have h3 : ∀ θ, (z θ).2 ≠ 0 := fun θ e => by simpa [e] using hcross θ
  have hsC : ContinuousOn (fun Y => s (F.point i Y)) C := hs.comp
    (fun Y hY => (ContinuousAt.comp (g := (F.e i).symm) (f := axes)
      ((F.e i).continuousAt_symm (ht Y hY)) axes.continuous.continuousAt).continuousWithinAt) hmem
  have h := winds_normal_saddle hCc ((F.continuousOn_reading i L hLc).mono ht)
    (fun Y hY => F.reading_injective i L hLi (ht Y hY)) ho hσ
    (fun Y hY => hdet Y (hsmall Y hY).1 (hsmall Y hY).2) hsC
    (fun Y hY => by
      rw [F.reading_saddleField i L (ht Y hY)]
      exact hsp _ (hmem Y hY))
    hz hU hzp hUp
    (fun θ τ hτ => ⟨⟨θ, rfl⟩, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (h2 θ))⟩)
    hside hρ hcross hk
  exact F.winds_level i L hLc hLi hz hU hzp hUp (fun θ => ht _ (hzC θ))
    (fun θ => (exists_cylinder hR hε hcr (h1 θ) (h2 θ) (h3 θ)).1)
    (fun θ r => ne_smul_saddleField (fun e => by simpa [e] using hcross θ) r)
    (fun θ τ hτ => Or.inr ⟨(τ, θ), ⟨hτ, mem_univ _⟩, rfl⟩) hs hsp h

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
