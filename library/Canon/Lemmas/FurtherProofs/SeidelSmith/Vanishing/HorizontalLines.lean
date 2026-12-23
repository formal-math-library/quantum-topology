/-
Horizontal lines into the critical set of a fold for a Kähler metric.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.Analysis.ConfinedFlow
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.GradientLines

/-!
# Horizontal lines into the critical set of a fold

In the fibres of a fold the horizontal lifts of the motion of the time for a Kähler form follow its
gradient field.  Those that converge to a point of the critical set approach it at a bounded speed,
and extend to a common earlier time.

## Main definitions and results

* `FurtherProofs.SeidelSmith.exists_extension_of_confined`
* `FurtherProofs.SeidelSmith.IsHorizontalLine`
* `FurtherProofs.SeidelSmith.IsFoldGradient.isHorizontalLine_of_isGradientLine`
* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_lineBound`
-/

open EmbeddedKahler Filter Function Metric Set SeidelSmith.Transport Topology
open FurtherTheory.SymplecticKhovanov (fderiv_apply_eq_of_eqOn)
open scoped ContDiff InnerProductSpace NNReal

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- **Solutions extend to earlier times** while a bound for the speed keeps them, and a quantity
that they preserve, in a compact set. -/
theorem exists_extension_of_confined {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : ℝ × E → E}
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω) {Q : ℝ × E → F}
    (hQd : ∀ p ∈ Ω, DifferentiableAt ℝ Q p) (hQ : ∀ p ∈ Ω, fderiv ℝ Q p (1, V p) = 0) {k : E}
    {M s₀ s₁ b : ℝ} (hM : 0 < M) (hs : s₀ ≤ s₁) (hb : s₁ < b)
    (hC : IsCompact {p : ℝ × E | p.1 ∈ Icc s₀ s₁ ∧ Q p = 0 ∧ ‖p.2 - k‖ ≤ M * (b - p.1)})
    (hCΩ : ∀ p : ℝ × E, p.1 ∈ Icc s₀ s₁ → Q p = 0 → ‖p.2 - k‖ ≤ M * (b - p.1) →
      p ∈ Ω ∧ ‖V p‖ < M) {y : E} (hy : Q (s₁, y) = 0) (hyk : ‖y - k‖ ≤ M * (b - s₁)) :
    ∃ u : ℝ → E, u s₁ = y ∧ ∀ s ∈ Icc s₀ s₁, Q (s, u s) = 0 ∧ ‖u s - k‖ ≤ M * (b - s) ∧
      HasDerivAt u (V (s, u s)) s := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let ι : ℝ × E → ℝ × E := fun p => (-p.1, p.2)
  have hι : ContDiff ℝ 1 ι := contDiff_fst.neg.prodMk contDiff_snd
  have hιι : ∀ p, ι (ι p) = p := fun p => Prod.ext (neg_neg p.1) rfl
  have hιd : ∀ p, HasFDerivAt ι ((-ContinuousLinearMap.fst ℝ ℝ E).prod (.snd ℝ ℝ E)) p := fun p =>
    hasFDerivAt_fst.neg.prodMk hasFDerivAt_snd
  -- the distance from the end of the line as a barrier
  let Φ : ℝ × E → ℝ := fun p => ‖p.2 - k‖ ^ 2 - (M * (b + p.1)) ^ 2
  have hΦd : ∀ p : ℝ × E, HasFDerivAt Φ _ p := fun p =>
    (hasFDerivAt_snd.sub_const k).norm_sq.sub (((hasFDerivAt_fst.const_add b).const_mul M).pow 2)
  have hle : ∀ p : ℝ × E, p.1 ∈ Icc (-s₁) (-s₀) → (Φ p ≤ 0 ↔ ‖p.2 - k‖ ≤ M * (b + p.1)) :=
    fun p hp => by
      have h1 : 0 ≤ M * (b + p.1) := mul_nonneg hM.le (by linarith [hp.1])
      rw [sub_nonpos, sq_le_sq₀ (norm_nonneg _) h1]
  have hmem : ∀ p : ℝ × E, p.1 ∈ Icc (-s₁) (-s₀) → Q (ι p) = 0 → Φ p ≤ 0 →
      ι p ∈ Ω ∧ ‖V (ι p)‖ < M := fun p hp h1 h2 =>
    hCΩ (ι p) ⟨le_neg.2 hp.2, neg_le.2 hp.1⟩ h1 (by
      rw [sub_neg_eq_add]
      exact (hle p hp).1 h2)
  have hset : {p : ℝ × E | p.1 ∈ Icc (-s₁) (-s₀) ∧ (Q ∘ ι) p = 0 ∧ Φ p ≤ 0} =
      ι '' {p : ℝ × E | p.1 ∈ Icc s₀ s₁ ∧ Q p = 0 ∧ ‖p.2 - k‖ ≤ M * (b - p.1)} := by
    refine Subset.antisymm (fun p hp => ⟨ι p, ⟨⟨le_neg.2 hp.1.2, neg_le.2 hp.1.1⟩, hp.2.1, ?_⟩,
      hιι p⟩) ?_
    · rw [sub_neg_eq_add]
      exact (hle p hp.1).1 hp.2.2
    · rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
      have h3 : (ι p).1 ∈ Icc (-s₁) (-s₀) := ⟨neg_le_neg hp.2, neg_le_neg hp.1⟩
      exact ⟨h3, (congrArg Q (hιι p)).trans h1, (hle _ h3).2 h2⟩
  obtain ⟨w, L, C, hL, hw, hwC, hwV, hconf⟩ := ConfinedFlow.exists_lipschitz_field_confined
    (fun p => -V (ι p)) (hΩ.preimage hι.continuous)
    (hV.comp hι.contDiffOn fun p hp => hp).neg (Q ∘ ι) Φ 0 0 (-s₁) (-s₀)
    (hset ▸ hC.image hι.continuous) (fun p hp => (hmem p hp.1 hp.2.1 hp.2.2).1)
    (fun p hp => (hQd _ hp).comp p (hιd p).differentiableAt) (fun p _ => (hΦd p).differentiableAt)
    (fun p hp => by
      rw [fderiv_comp p (hQd _ hp) (hιd p).differentiableAt, (hιd p).fderiv]
      exact ((fderiv ℝ Q (ι p)).map_neg (1, V (ι p))).trans (neg_eq_zero.2 (hQ _ hp)))
    (fun p hp hp' h1 h2 => by
      have h3 : 0 < M * (b + p.1) := mul_pos hM (by linarith [hp'.1])
      have h4 : ‖p.2 - k‖ = M * (b + p.1) :=
        (sq_eq_sq₀ (norm_nonneg _) h3.le).1 (sub_eq_zero.1 h2)
      have h5 := (norm_inner_le_norm (𝕜 := ℝ) (p.2 - k) (-V (ι p))).trans_lt (by
        rw [norm_neg, h4]
        exact mul_lt_mul_of_pos_left (hmem p hp' h1 h2.le).2 h3)
      rw [(hΦd p).fderiv]
      change 2 • ⟪p.2 - k, -V (ι p)⟫_ℝ - (2 • (M * (b + p.1)) ^ (2 - 1)) * (M * 1) < 0
      have h6 := (le_abs_self _).trans_lt h5
      rw [show (M * (b + p.1)) ^ (2 - 1) = M * (b + p.1) from pow_one _, two_nsmul, two_nsmul]
      linarith)
  obtain ⟨γ, hγ₀, hγ⟩ := LipschitzFlow.exists_isSol hL hw hwC (-s₁) y
  have h0 : -s₁ ∈ Icc (-s₁) (-s₀) := ⟨le_rfl, neg_le_neg hs⟩
  have hγ' := hconf γ hγ (-s₁) h0 (by
    rw [hγ₀, hle _ h0]
    exact ⟨(congrArg (fun s => Q (s, y)) (neg_neg s₁)).trans hy, hyk⟩)
  refine ⟨fun s => γ (-s), by simp [hγ₀], fun s hs => ?_⟩
  have h1 : -s ∈ Icc (-s₁) (-s₀) := ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
  obtain ⟨h2, h3⟩ := hγ' (-s) h1
  refine ⟨(congrArg (fun s' => Q (s', γ (-s))) (neg_neg s)).symm.trans h2, (hle _ h1).1 h3, ?_⟩
  have h4 := (hγ (-s)).scomp s (hasDerivAt_neg s)
  have h5 := hwV.self_of_nhdsSet (-s, γ (-s)) ⟨h1, h2, h3⟩
  simp only [neg_smul, one_smul] at h4
  rw [h5, neg_neg, show ι (-s, γ (-s)) = (s, γ (-s)) from Prod.ext (neg_neg s) rfl] at h4
  exact h4

/-- Solutions of a differential equation on consecutive intervals may be joined. -/
theorem exists_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : ℝ → E → E}
    {u v : ℝ → E} {s₀ s₁ b : ℝ} (hs : s₀ ≤ s₁) (hb : s₁ < b) (h : v s₁ = u s₁)
    (hv : ∀ s ∈ Icc s₀ s₁, HasDerivWithinAt v (V s (v s)) (Icc s₀ s₁) s)
    (hu : ∀ s ∈ Ico s₁ b, HasDerivWithinAt u (V s (u s)) (Ico s₁ b) s) :
    ∃ u' : ℝ → E, EqOn u' v (Icc s₀ s₁) ∧ EqOn u' u (Ico s₁ b) ∧
      ∀ s ∈ Ico s₀ b, HasDerivWithinAt u' (V s (u' s)) (Ico s₀ b) s := by
  let u' : ℝ → E := fun s => if s < s₁ then v s else u s
  have hlt : EqOn u' v (Icc s₀ s₁) := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | rfl
    · exact if_pos h1
    · exact (if_neg (lt_irrefl s)).trans h.symm
  have hge : EqOn u' u (Ico s₁ b) := fun s hs => if_neg (not_lt.2 hs.1)
  refine ⟨u', hlt, hge, fun s hs' => ?_⟩
  have hl : HasDerivWithinAt u' (V s (u' s)) (Icc s₀ s₁) s := by
    by_cases h1 : s ≤ s₁
    · rw [hlt ⟨hs'.1, h1⟩]
      exact (hv s ⟨hs'.1, h1⟩).congr hlt (hlt ⟨hs'.1, h1⟩)
    · exact HasFDerivWithinAt.of_notMem_closure fun h2 =>
        h1 (closure_minimal Subset.rfl isClosed_Icc h2).2
  have hr : HasDerivWithinAt u' (V s (u' s)) (Ico s₁ b) s := by
    by_cases h1 : s₁ ≤ s
    · rw [hge ⟨h1, hs'.2⟩]
      exact (hu s ⟨h1, hs'.2⟩).congr hge (hge ⟨h1, hs'.2⟩)
    · exact HasFDerivWithinAt.of_notMem_closure fun h2 =>
        h1 (closure_minimal Ico_subset_Icc_self isClosed_Icc h2).1
  rw [← Icc_union_Ico_eq_Ico hs hb]
  exact hl.union hr

/-- A curve that converges to `k`, and whose speed near `k` is at most `M`, stays near `k`. -/
theorem norm_sub_le_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
    {k : E} {M r s₁ : ℝ} (hM : 0 ≤ M) (hr : M * (1 - s₁) < r)
    (hu : ∀ s ∈ Ico s₁ 1, ∃ V, HasDerivWithinAt u V (Ico s₁ 1) s ∧ (‖u s - k‖ < r → ‖V‖ ≤ M))
    (hlim : Tendsto u (𝓝[<] 1) (𝓝 k)) {s : ℝ} (hs : s ∈ Ico s₁ 1) : ‖u s - k‖ ≤ M * (1 - s) := by
  choose! V hV hVM using hu
  have hc : ContinuousOn u (Ico s₁ 1) := fun s hs => (hV s hs).continuousWithinAt
  -- if the curve is near `k` from a time on, the bound holds at this time
  have key : ∀ a ∈ Ico s₁ 1, (∀ s ∈ Ioo a 1, ‖u s - k‖ < r) → ‖u a - k‖ ≤ M * (1 - a) := by
    intro a ha h1
    have h2 : ∀ x ∈ Ioo a 1, ‖u x - k‖ ≤ M * (1 - x) := fun x hx => by
      have h3 : ∀ y ∈ Ioo x 1, ‖u x - u y‖ ≤ M * (1 - x) := fun y hy => by
        have h4 := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
          (fun t ht => (hV t ⟨ha.1.trans (hx.1.le.trans ht.1), ht.2.trans_lt hy.2⟩).mono
            fun t ht => ⟨ha.1.trans (hx.1.le.trans ht.1), ht.2.trans_lt hy.2⟩)
          (fun t ht => hVM t ⟨ha.1.trans (hx.1.le.trans ht.1), ht.2.trans_lt hy.2⟩
            (h1 t ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩))
          (right_mem_Icc.2 hy.1.le) (left_mem_Icc.2 hy.1.le)
        refine h4.trans (mul_le_mul_of_nonneg_left ?_ hM)
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hy.1)]
        linarith [hy.2]
      refine le_of_tendsto (tendsto_const_nhds.sub hlim).norm ?_
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy using h3 y hy
    have h3 : Tendsto u (𝓝[>] a) (𝓝 (u a)) := (hc a ha).mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsGT ha.2]
      exact nhdsWithin_mono a fun t ht => ⟨ha.1.trans ht.1.le, ht.2⟩)
    have h4 : Tendsto (fun x => M * (1 - x)) (𝓝[>] a) (𝓝 (M * (1 - a))) := by
      have h5 : Continuous fun x => M * (1 - x) := by fun_prop
      exact h5.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (h3.sub_const k).norm h4 ?_
    filter_upwards [Ioo_mem_nhdsGT ha.2] with x hx using h2 x hx
  -- otherwise there is a last time at which it is not near `k`
  refine key s hs fun a ha => by_contra fun h1 => ?_
  have hr0 : 0 < r := (mul_nonneg hM (sub_nonneg.2 (hs.1.trans hs.2.le))).trans_lt hr
  have h2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), ‖u x - k‖ < r := by
    have h3 := (hlim.sub_const k).norm
    rw [sub_self, norm_zero] at h3
    exact h3.eventually (gt_mem_nhds hr0)
  obtain ⟨t, ht, ht'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1 h2
  have h3 : IsCompact {x ∈ Icc s₁ (max a t) | r ≤ ‖u x - k‖} := by
    have h3 : ContinuousOn (fun x => ‖u x - k‖) (Icc s₁ (max a t)) :=
      ((hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt (max_lt ha.2 ht)⟩).sub continuousOn_const).norm
    exact isCompact_Icc.of_isClosed_subset
      (h3.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun x hx => hx.1
  obtain ⟨b, ⟨hb, hbr⟩, hb'⟩ := h3.exists_isGreatest
    ⟨a, ⟨hs.1.trans ha.1.le, le_max_left _ _⟩, not_lt.1 h1⟩
  have hb1 : b ∈ Ico s₁ 1 := ⟨hb.1, hb.2.trans_lt (max_lt ha.2 ht)⟩
  refine absurd (key b hb1 fun x hx => by_contra fun h4 => ?_) (not_le.2 (lt_of_lt_of_le ?_ hbr))
  · rcases le_or_gt x (max a t) with h5 | h5
    · exact hx.1.not_ge (hb' ⟨⟨hb.1.trans hx.1.le, h5⟩, not_lt.1 h4⟩)
    · exact h4 (ht' ⟨(le_max_right _ _).trans_lt h5, hx.2⟩)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hM) hr
    linarith [hb.1]

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {η : P × E → E →L[ℝ] ℝ} {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E}
  {ρ : P → ℝ} {κ : P × E → E} {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E}

/-- The curve `u`, at the times from `s₀` to `1`, is a horizontal lift of the motion of the time to
the fibres for the Kähler forms with the primitives `η (p, ·)`. -/
def IsHorizontalLine (g : P × E → W) (B : P → E →L[ℂ] E →L[ℂ] ℂ) (o : P → E) (ρ : P → ℝ)
    (η : P × E → E →L[ℝ] ℝ) (p : P) (s₀ : ℝ) (u : ℝ → E) : Prop :=
  ∀ s ∈ Ico s₀ 1, u s ∈ foldFibre g B o ρ p s ∧ ∃ V, HasDerivWithinAt u V (Ico s₀ 1) s ∧
    ∀ w ∈ tangent (foldFibre g B o ρ p s) (u s), kahlerForm η (p, u s) V w = 0

/-- The derivative of the quadratic function. -/
theorem IsFold.hasFDerivAt_form (h : IsFold g B o ρ κ N K) (p : P) (y : E) :
    HasFDerivAt (fun y => B p (y - o p) (y - o p))
      (((2 : ℂ) • B p (y - o p)).restrictScalars ℝ) y := by
  have h1 : HasFDerivAt (fun y => B p (y - o p) (y - o p)) _ y :=
    ((B p).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const _)).clm_apply
      ((hasFDerivAt_id y).sub_const (o p))
  refine HasFDerivAt.restrictScalars ℝ (h1.congr_fderiv ?_)
  ext v
  simp [h.symm p v, two_mul]

/-- The equations of the fibres over all times, and the vectors that lift the motion of the time. -/
theorem IsFold.fderiv_equations (h : IsFold g B o ρ κ N K) (p : P) (q : ℝ × E) :
    DifferentiableAt ℝ (fun q : ℝ × E => (g (p, q.2),
      B p (q.2 - o p) (q.2 - o p) + ((ρ p * (1 - q.1) : ℝ) : ℂ) ^ 2)) q ∧
    ∀ V, slope g (p, q.2) V = 0 → B p (q.2 - o p) V = (ρ p ^ 2 * (1 - q.1) : ℝ) →
      fderiv ℝ (fun q : ℝ × E => (g (p, q.2),
        B p (q.2 - o p) (q.2 - o p) + ((ρ p * (1 - q.1) : ℝ) : ℂ) ^ 2)) q (1, V) = 0 := by
  have h1 : HasDerivAt (fun r : ℝ => ((ρ p * (1 - r) : ℝ) : ℂ) ^ 2)
      (-(2 * (ρ p ^ 2 * (1 - q.1) : ℝ))) q.1 := by
    have h6 : HasDerivAt (fun r : ℝ => ρ p * (1 - r)) (-ρ p) q.1 := by
      simpa using ((hasDerivAt_id q.1).const_sub 1).const_mul (ρ p)
    refine (h6.ofReal_comp.pow 2).congr_deriv ?_
    push_cast
    ring
  have h2 := ((h.hasFDerivAt_form p q.2).comp q hasFDerivAt_snd).add
    (h1.hasFDerivAt.comp q hasFDerivAt_fst)
  have h3 := (((h.differentiable p q.2).hasFDerivAt.restrictScalars ℝ).comp q
    hasFDerivAt_snd).prodMk h2
  refine ⟨h3.differentiableAt, fun V hV hV' => ?_⟩
  have h4 : fderiv ℝ (fun q : ℝ × E => (g (p, q.2),
    B p (q.2 - o p) (q.2 - o p) + ((ρ p * (1 - q.1) : ℝ) : ℂ) ^ 2)) q = _ := h3.fderiv
  rw [h4]
  refine Prod.ext hV ?_
  change 2 * B p (q.2 - o p) V + (1 : ℝ) • (-(2 * (ρ p ^ 2 * (1 - q.1) : ℝ)) : ℂ) = 0
  rw [hV', one_smul, add_neg_cancel]

/-- The tangent vectors of a fibre are tangent to the submanifold and to the level. -/
theorem IsFold.of_mem_tangent_foldFibre (h : IsFold g B o ρ κ N K) {p : P} {s : ℝ} {y w : E}
    (hy : y ∈ foldFibre g B o ρ p s) (hw : w ∈ tangent (foldFibre g B o ρ p s) y) :
    slope g (p, y) w = 0 ∧ B p (y - o p) w = 0 := by
  have hg := (h.differentiable p y).hasFDerivAt.restrictScalars ℝ
  have hq := h.hasFDerivAt_form p y
  have h1 := fderiv_apply_eq_of_eqOn hg.differentiableAt (differentiableAt_const (0 : W))
    (fun y hy => hy.1) hy hw
  have h2 := fderiv_apply_eq_of_eqOn hq.differentiableAt
    (differentiableAt_const (-((ρ p * (1 - s) : ℝ) : ℂ) ^ 2)) (fun y hy => hy.2) hy hw
  rw [hg.fderiv, fderiv_const_apply] at h1
  rw [hq.fderiv, fderiv_const_apply] at h2
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_left two_ne_zero⟩

/-- The velocity of a curve in the fibres of a fold lifts the motion of the time. -/
theorem IsFold.velocity_of_mem_foldFibre (h : IsFold g B o ρ κ N K) {p : P} {s₀ : ℝ} {u : ℝ → E}
    (hu : ∀ s ∈ Ico s₀ 1, u s ∈ foldFibre g B o ρ p s) {s : ℝ} (hs : s ∈ Ico s₀ 1) {V : E}
    (hV : HasDerivWithinAt u V (Ico s₀ 1) s) :
    slope g (p, u s) V = 0 ∧ B p (u s - o p) V = (ρ p ^ 2 * (1 - s) : ℝ) := by
  have hg : HasFDerivAt (fun y => g (p, y)) ((slope g (p, u s)).restrictScalars ℝ) (u s) :=
    (h.differentiable p (u s)).hasFDerivAt.restrictScalars ℝ
  have hun := uniqueDiffOn_Ico s₀ 1 s hs
  refine ⟨hun.eq_deriv _ (hg.comp_hasDerivWithinAt s hV)
    ((hasDerivWithinAt_const s _ 0).congr (fun r hr => (hu r hr).1) (hu s hs).1), ?_⟩
  have h5 : HasDerivAt (fun r : ℝ => -((ρ p * (1 - r) : ℝ) : ℂ) ^ 2)
      (2 * (ρ p ^ 2 * (1 - s) : ℝ)) s := by
    have h6 : HasDerivAt (fun r : ℝ => ρ p * (1 - r)) (-ρ p) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).const_mul (ρ p)
    refine (h6.ofReal_comp.pow 2).neg.congr_deriv ?_
    push_cast
    ring
  have h6 := hun.eq_deriv _ ((h.hasFDerivAt_form p (u s)).comp_hasDerivWithinAt s hV)
    (h5.hasDerivWithinAt.congr (fun r hr => (hu r hr).2) (hu s hs).2)
  exact mul_left_cancel₀ two_ne_zero h6

namespace IsFoldGradient

variable (hY : IsFoldGradient g B o η Y U)
include hY

/-- The velocities of the lines along the gradient field are smooth. -/
theorem contDiffOn_velocity (p : P) :
    IsOpen {q : ℝ × E | (p, q.2) ∈ U ∧ 0 < (B p (q.2 - o p) (Y (p, q.2))).re} ∧
    ContDiffOn ℝ 1 (fun q : ℝ × E =>
      (ρ p ^ 2 * (1 - q.1) / (B p (q.2 - o p) (Y (p, q.2))).re) • Y (p, q.2))
      {q : ℝ × E | (p, q.2) ∈ U ∧ 0 < (B p (q.2 - o p) (Y (p, q.2))).re} := by
  have hYp : ContDiffOn ℝ ∞ (fun y => Y (p, y)) {y | (p, y) ∈ U} :=
    hY.contDiffOn.comp (contDiff_prodMk_right p).contDiffOn fun y hy => hy
  have hq : ContDiffOn ℝ ∞ (fun y => (B p (y - o p) (Y (p, y))).re) {y | (p, y) ∈ U} :=
    Complex.reCLM.contDiff.comp_contDiffOn (contDiff_apply_complex.comp_contDiffOn
      ((((B p).contDiff.restrict_scalars ℝ).comp
        (contDiff_id.sub contDiff_const)).contDiffOn.prodMk hYp))
  refine ⟨(hq.continuousOn.isOpen_inter_preimage (hY.isOpen.preimage (by fun_prop))
    isOpen_Ioi).preimage continuous_snd, ?_⟩
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E => ρ p ^ 2 * (1 - q.1) := by fun_prop
  exact ((h1.contDiffOn.div (hq.comp contDiff_snd.contDiffOn fun q hq => hq.1)
    fun q hq => hq.2.ne').smul (hYp.comp contDiff_snd.contDiffOn fun q hq => hq.1)).of_le (by simp)

variable [FiniteDimensional ℂ E]

/-- Horizontal lifts of the motion of the time follow the gradient field. -/
theorem velocity_eq {p : P} {y : E} (hyU : (p, y) ∈ U) (hpos : 0 < (B p (y - o p) (Y (p, y))).re)
    {V : E} (hV : slope g (p, y) V = 0) {c : ℝ} (hc : B p (y - o p) V = c)
    (ho : ∀ w, slope g (p, y) w = 0 → B p (y - o p) w = 0 → kahlerForm η (p, y) V w = 0) :
    V = (c / (B p (y - o p) (Y (p, y))).re) • Y (p, y) := by
  obtain ⟨Ω, -, hΩ⟩ := exists_kahlerForm_eq hY.contDiff
  set a : ℝ := c / (B p (y - o p) (Y (p, y))).re
  have h1 : slope g (p, y) (V - a • Y (p, y)) = 0 := by
    rw [map_sub, hV, ← Complex.coe_smul, map_smul, hY.slope_eq _ hyU, smul_zero, sub_zero]
  have h2 : B p (y - o p) (V - a • Y (p, y)) = 0 := by
    have h3 : B p (y - o p) (Y (p, y)) = (B p (y - o p) (Y (p, y))).re :=
      Complex.ext rfl (hY.im_form hyU)
    rw [map_sub, hc, ← Complex.coe_smul, map_smul, h3, smul_eq_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hpos.ne', sub_self]
  refine sub_eq_zero.1 (by_contra fun h0 => ?_)
  have h3 := hY.pos _ hyU _ h0
  have h4 := ho (Complex.I • (V - a • Y (p, y))) (by rw [map_smul, h1, smul_zero])
    (by rw [map_smul, h2, smul_zero])
  have h5 := hY.form_I_smul hyU h1
  rw [← hΩ] at h3 h4 h5
  rw [(Ω (p, y)).map_sub V, sub_apply, h4, (Ω (p, y)).map_smul, smul_apply, h5, h2] at h3
  simp at h3

variable (h : IsFold g B o ρ κ N K)
include h

/-- Lines along the gradient field are horizontal. -/
theorem isHorizontalLine_of_isGradientLine {z : P × E} {s₀ : ℝ} {u : ℝ → E}
    (hu : IsGradientLine g B o ρ Y z.1 s₀ u) (huU : ∀ s ∈ Ico s₀ 1, (z.1, u s) ∈ U) :
    IsHorizontalLine g B o ρ η z.1 s₀ u := fun s hs => by
  obtain ⟨Ω, -, hΩ⟩ := exists_kahlerForm_eq hY.contDiff
  refine ⟨(hu s hs).1, _, (hu s hs).2, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := h.of_mem_tangent_foldFibre (hu s hs).1 hw
  have h3 := hY.form_eq _ (huU s hs) w h1
  simp only [h2, Complex.zero_im] at h3
  rw [← hΩ] at h3 ⊢
  rw [(Ω (z.1, u s)).map_smul, smul_apply, h3, smul_zero]

/-- From each point of a fibre near the critical set there is a line along the gradient field to
earlier times, if the speed is bounded there. -/
theorem exists_earlierLine {M r s₀ s₁ : ℝ} (hM : 0 < M) (hr : M * (1 - s₀) < r) {z : P × E}
    (hMr : ∀ s ∈ Ico s₀ 1, ∀ y ∈ foldFibre g B o ρ z.1 s, ‖y - z.2‖ < r →
      (z.1, y) ∈ U ∧ 0 < (B z.1 (y - o z.1) (Y (z.1, y))).re ∧
        ‖(ρ z.1 ^ 2 * (1 - s) / (B z.1 (y - o z.1) (Y (z.1, y))).re) • Y (z.1, y)‖ < M)
    (hs₁ : s₁ ∈ Ico s₀ 1) {y : E} (hy : y ∈ foldFibre g B o ρ z.1 s₁)
    (hyk : ‖y - z.2‖ ≤ M * (1 - s₁)) :
    ∃ v : ℝ → E, v s₁ = y ∧ ∀ s ∈ Icc s₀ s₁, v s ∈ foldFibre g B o ρ z.1 s ∧
      ‖v s - z.2‖ ≤ M * (1 - s) ∧ HasDerivAt v
        ((ρ z.1 ^ 2 * (1 - s) / (B z.1 (v s - o z.1) (Y (z.1, v s))).re) • Y (z.1, v s)) s := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.proper_real E
  let Q : ℝ × E → W × ℂ := fun p =>
    (g (z.1, p.2), B z.1 (p.2 - o z.1) (p.2 - o z.1) + ((ρ z.1 * (1 - p.1) : ℝ) : ℂ) ^ 2)
  have hQ0 : ∀ p, Q p = 0 ↔ p.2 ∈ foldFibre g B o ρ z.1 p.1 := fun p => by
    rw [Prod.mk_eq_zero, foldFibre, mem_ofPred_eq, eq_neg_iff_add_eq_zero]
  have hQc : Continuous Q :=
    continuous_iff_continuousAt.2 fun p => (h.fderiv_equations z.1 p).1.continuousAt
  obtain ⟨hΩ, hV⟩ := hY.contDiffOn_velocity (ρ := ρ) z.1
  have hcomp : IsCompact {p : ℝ × E | p.1 ∈ Icc s₀ s₁ ∧ Q p = 0 ∧ ‖p.2 - z.2‖ ≤ M * (1 - p.1)} :=
    (isCompact_Icc.prod (isCompact_closedBall z.2 (M * (1 - s₀)))).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_eq hQc continuous_const).inter
        (isClosed_le (f := fun p : ℝ × E => ‖p.2 - z.2‖) (g := fun p => M * (1 - p.1))
          (by fun_prop) (by fun_prop))))
      fun p hp => ⟨hp.1, mem_closedBall_iff_norm.2 (hp.2.2.trans
        (mul_le_mul_of_nonneg_left (by linarith [hp.1.1]) hM.le))⟩
  obtain ⟨v, hv₁, hv⟩ := exists_extension_of_confined hΩ hV (Q := Q) (k := z.2)
    (fun p _ => (h.fderiv_equations z.1 p).1)
    (fun p hp => by
      have h3 : B z.1 (p.2 - o z.1) (Y (z.1, p.2)) = (B z.1 (p.2 - o z.1) (Y (z.1, p.2))).re :=
        Complex.ext rfl (hY.im_form hp.1)
      refine (h.fderiv_equations z.1 p).2 _ ?_ ?_
      · rw [← Complex.coe_smul, map_smul, hY.slope_eq _ hp.1, smul_zero]
      · rw [← Complex.coe_smul, map_smul, h3, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
          div_mul_cancel₀ _ hp.2.ne'])
    hM hs₁.1 hs₁.2 hcomp
    (fun p hp h1 h2 => by
      obtain ⟨h3, h4, h5⟩ := hMr p.1 ⟨hp.1, hp.2.trans_lt hs₁.2⟩ p.2 ((hQ0 p).1 h1)
        (h2.trans_lt ((mul_le_mul_of_nonneg_left (by linarith [hp.1]) hM.le).trans_lt hr))
      exact ⟨⟨h3, h4⟩, h5⟩) ((hQ0 (s₁, y)).2 hy) hyk
  exact ⟨v, hv₁, fun s hs => ⟨(hQ0 (s, v s)).1 (hv s hs).1, (hv s hs).2⟩⟩

/-- Lines along the gradient field extend to earlier times if their speed is bounded there. -/
theorem exists_extension {M r s₀ s₁ : ℝ} (hM : 0 < M) (hr : M * (1 - s₀) < r) {z : P × E}
    (hMr : ∀ s ∈ Ico s₀ 1, ∀ y ∈ foldFibre g B o ρ z.1 s, ‖y - z.2‖ < r →
      (z.1, y) ∈ U ∧ 0 < (B z.1 (y - o z.1) (Y (z.1, y))).re ∧
        ‖(ρ z.1 ^ 2 * (1 - s) / (B z.1 (y - o z.1) (Y (z.1, y))).re) • Y (z.1, y)‖ < M)
    (hs₁ : s₁ ∈ Ico s₀ 1) {u : ℝ → E} (hu : IsGradientLine g B o ρ Y z.1 s₁ u)
    (huk : ‖u s₁ - z.2‖ ≤ M * (1 - s₁)) :
    ∃ u', EqOn u' u (Ico s₁ 1) ∧ IsGradientLine g B o ρ Y z.1 s₀ u' ∧
      ∀ s ∈ Ico s₀ s₁, ‖u' s - z.2‖ ≤ M * (1 - s) := by
  obtain ⟨v, hv₁, hv⟩ := hY.exists_earlierLine h hM hr hMr hs₁ (hu s₁ ⟨le_rfl, hs₁.2⟩).1 huk
  obtain ⟨u', hlt, hge, hu'⟩ := exists_glue
    (V := fun s y => (ρ z.1 ^ 2 * (1 - s) / (B z.1 (y - o z.1) (Y (z.1, y))).re) • Y (z.1, y))
    hs₁.1 hs₁.2 hv₁ (fun s hs => (hv s hs).2.2.hasDerivWithinAt) fun s hs => (hu s hs).2
  refine ⟨u', hge, fun s hs => ⟨?_, hu' s hs⟩, fun s hs => ?_⟩
  · rcases lt_or_ge s s₁ with h1 | h1
    · rw [hlt ⟨hs.1, h1.le⟩]
      exact (hv s ⟨hs.1, h1.le⟩).1
    · rw [hge ⟨h1, hs.2⟩]
      exact (hu s ⟨h1, hs.2⟩).1
  · rw [hlt ⟨hs.1, hs.2.le⟩]
    exact (hv s ⟨hs.1, hs.2.le⟩).2.1

variable [FiniteDimensional ℝ P] (hKU : K ⊆ U)
include hKU

/-- In the fibres near the critical set the lifts of the motion of the time along the gradient field
are bounded. -/
theorem exists_speedBound : ∃ M > 0, ∃ r > 0, ∀ z ∈ K, ∀ s ∈ Ico (0 : ℝ) 1,
    ∀ y ∈ foldFibre g B o ρ z.1 s, ‖y - z.2‖ < r →
      (z.1, y) ∈ U ∧ 0 < (B z.1 (y - o z.1) (Y (z.1, y))).re ∧
        ‖(ρ z.1 ^ 2 * (1 - s) / (B z.1 (y - o z.1) (Y (z.1, y))).re) • Y (z.1, y)‖ < M := by
  obtain ⟨L, hL, r, hr, hLr⟩ := hY.exists_fieldBounds h hKU
  refine ⟨L * L + 1, by positivity, r, hr, fun z hz s hs y hy hyr => ?_⟩
  obtain ⟨hU, -, h1, -, h2⟩ := hLr z hz y hyr
  have h3 := h2 s hs hy
  have hρ : 0 < ρ z.1 ^ 2 * (1 - s) :=
    mul_pos (sq_pos_of_ne_zero (h.radius_ne_zero z hz)) (sub_pos.2 hs.2)
  have h4 : 0 < ‖Y (z.1, y)‖ := (mul_pos_iff_of_pos_left hL).1 (hρ.trans_le h3)
  have h5 : 0 < (B z.1 (y - o z.1) (Y (z.1, y))).re :=
    (mul_pos_iff_of_pos_left hL).1 ((pow_pos h4 2).trans_le h1)
  refine ⟨hU, h5, lt_of_le_of_lt ?_ (lt_add_one _)⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h5]
  nlinarith [mul_le_mul_of_nonneg_right h3 h4.le, mul_le_mul_of_nonneg_left h1 hL.le]

/-- **Horizontal lines into the critical set** at late times approach it at a bounded speed along
the gradient field, and extend to a common earlier time. -/
theorem exists_lineBound {e : ℝ} (he : e < 1) (htan : ∀ z ∈ K, ∀ s ∈ Ico e 1,
      ∀ y ∈ foldFibre g B o ρ z.1 s, ∀ v, slope g (z.1, y) v = 0 → B z.1 (y - o z.1) v = 0 →
        v ∈ tangent (foldFibre g B o ρ z.1 s) y) :
    ∃ M > 0, ∃ s₀ ∈ Ico e 1, ∀ z ∈ K, ∀ s₁ ∈ Ico s₀ 1, ∀ u, IsHorizontalLine g B o ρ η z.1 s₁ u →
      Tendsto u (𝓝[<] 1) (𝓝 z.2) → IsGradientLine g B o ρ Y z.1 s₁ u ∧
        (∀ s ∈ Ico s₁ 1, (z.1, u s) ∈ U ∧ ‖u s - z.2‖ ≤ M * (1 - s)) ∧
          ∃ u', EqOn u' u (Ico s₁ 1) ∧ IsHorizontalLine g B o ρ η z.1 s₀ u' := by
  obtain ⟨M, hM, r, hr, hMr⟩ := hY.exists_speedBound h hKU
  obtain ⟨s₀, he₀, h0, hs₀1, hr₀⟩ : ∃ s₀, e ≤ s₀ ∧ 0 ≤ s₀ ∧ s₀ < 1 ∧ M * (1 - s₀) < r := by
    refine ⟨max (max e 0) (1 - r / (2 * M)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      max_lt (max_lt he one_pos) (sub_lt_self _ (by positivity)), ?_⟩
    have h1 := le_max_right (max e 0) (1 - r / (2 * M))
    refine (mul_le_mul_of_nonneg_left (sub_le_comm.1 h1) hM.le).trans_lt ?_
    have h3 : M * (r / (2 * M)) = r / 2 := by field_simp
    linarith
  refine ⟨M, hM, s₀, ⟨he₀, hs₀1⟩, fun z hz s₁ hs₁ u hu hlim => ?_⟩
  have hs₀ : ∀ s ∈ Ico s₁ 1, s ∈ Ico e 1 ∧ s ∈ Ico 0 1 := fun s hs =>
    ⟨⟨he₀.trans (hs₁.1.trans hs.1), hs.2⟩, ⟨h0.trans (hs₁.1.trans hs.1), hs.2⟩⟩
  have hMr' : M * (1 - s₁) < r :=
    (mul_le_mul_of_nonneg_left (by linarith [hs₁.1]) hM.le).trans_lt hr₀
  choose! V hV hVo using fun s hs => (hu s hs).2
  have hvel : ∀ s ∈ Ico s₁ 1, ‖u s - z.2‖ < r → (z.1, u s) ∈ U ∧ ‖V s‖ < M ∧
      V s = (ρ z.1 ^ 2 * (1 - s) / (B z.1 (u s - o z.1) (Y (z.1, u s))).re) • Y (z.1, u s) :=
    fun s hs hsr => by
      obtain ⟨h1, h2, h3⟩ := hMr z hz s (hs₀ s hs).2 _ (hu s hs).1 hsr
      obtain ⟨h4, h5⟩ := h.velocity_of_mem_foldFibre (fun s hs => (hu s hs).1) hs (hV s hs)
      have h6 := hY.velocity_eq h1 h2 h4 h5 fun w hw hw' =>
        hVo s hs w (htan z hz s (hs₀ s hs).1 _ (hu s hs).1 w hw hw')
      exact ⟨h1, h6 ▸ h3, h6⟩
  have hb : ∀ s ∈ Ico s₁ 1, ‖u s - z.2‖ ≤ M * (1 - s) := fun s hs =>
    norm_sub_le_of_tendsto hM.le hMr' (fun s hs => ⟨V s, hV s hs, fun hsr =>
      (hvel s hs hsr).2.1.le⟩) hlim hs
  have hb' : ∀ s ∈ Ico s₁ 1, ‖u s - z.2‖ < r := fun s hs => (hb s hs).trans_lt
    ((mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM.le).trans_lt hMr')
  have hu₁ : IsGradientLine g B o ρ Y z.1 s₁ u := fun s hs =>
    ⟨(hu s hs).1, (hvel s hs (hb' s hs)).2.2 ▸ hV s hs⟩
  have hMr₀ := fun s (hs : s ∈ Ico s₀ 1) => hMr z hz s ⟨h0.trans hs.1, hs.2⟩
  obtain ⟨u', hu', hu₀, hb₀⟩ := hY.exists_extension h hM hr₀ hMr₀ hs₁ hu₁
    (hb s₁ ⟨le_rfl, hs₁.2⟩)
  refine ⟨hu₁, fun s hs => ⟨(hvel s hs (hb' s hs)).1, hb s hs⟩, u', hu',
    hY.isHorizontalLine_of_isGradientLine h hu₀ fun s hs => ?_⟩
  rcases lt_or_ge s s₁ with h1 | h1
  · exact (hMr₀ s hs _ (hu₀ s hs).1 ((hb₀ s ⟨hs.1, h1⟩).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM.le).trans_lt hr₀))).1
  · rw [hu' ⟨h1, hs.2⟩]
    exact (hvel s ⟨h1, hs.2⟩ (hb' s ⟨h1, hs.2⟩)).1

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
