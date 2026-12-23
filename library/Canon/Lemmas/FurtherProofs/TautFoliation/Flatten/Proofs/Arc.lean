/-
One-forms flattened along arcs of orbits.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.Step
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.Sweep

/-!
# Flattening along arcs of orbits

Let the differential of a one-form vanish on the field of a flow, and let an arc of an orbit have
its ends in the open set `W`.  Then the one-form can be changed a little such that its differential
vanishes near the middle of the arc, and is multiplied by a non-negative function off `W`.  A
surface through the orbit may be prescribed, along which the form becomes flat.

## Main results

* `FurtherProofs.TautFoliation.exists_flat_arc`
-/

open Canon Canon.MorseDynamics Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A cut-off function on the line which is one on a given interval. -/
theorem exists_arcCutoff {T₀ A₀ A₁ T₁ : ℝ} (h₀ : T₀ < A₀) (h₁ : A₁ < T₁) : ∃ θ : ℝ → ℝ,
    ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∈ Icc A₀ A₁, θ t = 1) ∧
      ∀ t ∉ Icc T₀ T₁, θ t = 0 := by
  refine ⟨fun t => Real.smoothTransition ((t - T₀) / (A₀ - T₀)) *
    Real.smoothTransition ((T₁ - t) / (T₁ - A₁)), ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h₀)).2 (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h₁)).2 (by linarith [ht.2])),
      one_mul]
  · beta_reduce
    rcases not_and_or.1 ht with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (T₁ - t) / _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- A cut-off function on the plane which is one near the middle of an arc, and changes in the
second direction only near its ends. -/
theorem exists_planeCutoff (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {T₀ A₀ A₁ T₁ : ℝ} (h₀ : T₀ < A₀)
    (h₁ : A₁ < T₁) : ∃ k : ℝ × ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ q, k q ∈ Icc (0 : ℝ) 1) ∧
      tsupport k ⊆ Icc (a - δ) (a + δ) ×ˢ Icc T₀ T₁ ∧
      (tsupport fun q => fderiv ℝ k q (0, 1)) ⊆
        Icc (a - δ) (a + δ) ×ˢ (Icc T₀ A₀ ∪ Icc A₁ T₁) ∧
      ∀ᶠ x in 𝓝 a, ∀ t ∈ Ioo A₀ A₁, ∀ᶠ q in 𝓝 (x, t), k q = 1 := by
  obtain ⟨χ, hχ, hχ1, hχ0, hχδ, -⟩ := exists_lineCutoff hδ
  obtain ⟨θ, hθ, hθ1, hθA, hθT⟩ := exists_arcCutoff h₀ h₁
  have hk : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ (q.1 - a) * θ q.2 :=
    (hχ.comp (by fun_prop)).mul (hθ.comp (by fun_prop))
  have hsupp : tsupport (fun q : ℝ × ℝ => χ (q.1 - a) * θ q.2) ⊆ Icc (a - δ) (a + δ) ×ˢ Icc T₀ T₁ :=
    closure_minimal (fun q hq => by
      refine ⟨?_, by_contra fun h => right_ne_zero_of_mul hq (hθT _ h)⟩
      by_contra h
      refine left_ne_zero_of_mul hq (hχδ _ ?_)
      by_contra! h1
      exact h ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩)
      (isClosed_Icc.prod isClosed_Icc)
  refine ⟨_, hk, fun q => ⟨mul_nonneg (hχ1 _).1 (hθ1 _).1, mul_le_one₀ (hχ1 _).2 (hθ1 _).1
    (hθ1 _).2⟩, hsupp, closure_minimal (fun q hq => ?_) (isClosed_Icc.prod
      (isClosed_Icc.union isClosed_Icc)), ?_⟩
  · have h1 := hsupp (support_fderiv_subset ℝ (a := q) fun h => hq (DFunLike.congr_fun h (0, 1)))
    refine ⟨h1.1, by_contra fun h => hq ?_⟩
    have h2 : q.2 ∈ Ioo A₀ A₁ := by
      refine ⟨?_, ?_⟩ <;> by_contra! h3
      exacts [h (.inl ⟨h1.2.1, h3⟩), h (.inr ⟨h3, h1.2.2⟩)]
    have h3 : Continuous fun s : ℝ => q.2 + s := by fun_prop
    refine ((hk.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt (0, 1)).unique
      ((hasDerivAt_const (0 : ℝ) (χ (q.1 - a))).congr_of_eventuallyEq ?_)
    filter_upwards [h3.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using h2))] with s hs
    simp [hθA _ (Ioo_subset_Icc_self hs)]
  · have h1 : ContinuousAt (fun x : ℝ => x - a) a := by fun_prop
    rw [ContinuousAt, sub_self] at h1
    filter_upwards [eventually_eventually_nhds.2 (h1.eventually hχ0)] with x hx t ht
    filter_upwards [hx.prodMk_nhds (isOpen_Ioo.mem_nhds ht)] with q hq
    rw [hq.1, hθA _ (Ioo_subset_Icc_self hq.2), one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {φ : ℝ → M → M} {X : M → Space}

/-- **A one-form flattened near an arc of an orbit**, along a surface `b` through the orbit. -/
theorem exists_flat_arc (hφ : IsFlowOf φ X) (hX : ∀ x, X x ≠ 0)
    {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hker : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![X x, w] = 0) {W : Set M} (hW : IsOpen W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M → E}
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hei : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x))
    {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) {a : ℝ}
    (hpos : 0 < Manifold.extDeriv (𝓡 3) l (b (a, 0))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (a, 0) (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (a, 0) (0, 1)])
    {T₀ A₀ A₁ T₁ : ℝ} (h₀ : T₀ < A₀) (h₁ : A₁ < T₁)
    (hinj : InjOn (fun t => φ t (b (a, 0))) (Icc T₀ T₁))
    (hends : ∀ t ∈ Icc T₀ A₀ ∪ Icc A₁ T₁, φ t (b (a, 0)) ∈ W) :
    ∃ r > 0, ∀ l', IsThinned l W l' → ∀ F : Set M, IsClosed F →
      (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l' q = 0) → ∀ ε > 0,
      ∃ l'', IsThinned l W l'' ∧
        (∀ x (v : Space), |l'' x ![v] - l' x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
        (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l'' q = 0) ∧
        ∀ x ∈ Metric.closedBall a r, ∀ t ∈ Ioo A₀ A₁, φ t (b (x, 0)) ∉ W →
          ∀ᶠ q in 𝓝 (φ t (b (x, 0))), Manifold.extDeriv (𝓡 3) l'' q = 0 := by
  have hΘ := contMDiff_sweep hφ hb
  have hρ := contDiff_density hΘ hl
  have hpos' : ∀ t, 0 < density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) !₂[a, 0, t] := fun t => by
    rw [density_sweep hφ hb hker hl]
    exact hpos
  obtain ⟨Φ, hΦ, hΦ', hΦs⟩ := exists_sweep_chart hφ hb hker (p := (a, 0)) hX
    (fun t => (hpos' t).ne') hinj
  -- near the arc
  have hcont : Continuous fun z : (ℝ × ℝ) × ℝ => (!₂[z.1.1, z.1.2, z.2] : Space) := by fun_prop
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, 0), ∀ t ∈ Icc T₀ T₁, (!₂[q.1, q.2, t] : Space) ∈ Φ.source ∧
      0 < density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) !₂[q.1, q.2, t] :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hcont.continuousAt.eventually (Φ.open_source.mem_nhds (hΦs t ht))).and
        ((hρ.continuous.comp hcont).continuousAt.eventually (lt_mem_nhds (hpos' t)))
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (a, 0), ∀ t ∈ Icc T₀ A₀ ∪ Icc A₁ T₁, sweep φ b !₂[q.1, q.2, t] ∈ W :=
    (isCompact_Icc.union isCompact_Icc).eventually_forall_of_forall_eventually fun t ht =>
      (hΘ.continuous.comp hcont).continuousAt.eventually (hW.mem_nhds (hends t ht))
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  have h5 : ∀ q ∈ Icc (a - δ / 2) (a + δ / 2) ×ˢ Icc (-(δ / 2)) (δ / 2), dist q (a, 0) < δ :=
    fun q hq => by
      rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt,
        abs_lt]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  obtain ⟨k, hk, hk1, hks, hkt, hkn⟩ := exists_planeCutoff a (half_pos hδ) h₀ h₁
  obtain ⟨r, hr, hkn⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hkn
  refine ⟨r, hr, fun l' hl' F hF hFl ε hε => ?_⟩
  obtain ⟨l'', h6, h7, h8, h9⟩ := hl'.exists_squeeze hW he hei (Φ := Φ) (hΦ ▸ hΘ) hΦ'
    (hΦ ▸ reading_sweep_single_two hφ hb hker) hk
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport k) hks) hk1
    (half_pos hδ) (fun q hq s hs => ((h4 (h5 (q.1, s) ⟨(hks hq).1, hs⟩)).1 q.2 (hks hq).2).1)
    (fun q hq s hs => hΦ ▸ ((h4 (h5 (q.1, s) ⟨(hks hq).1, hs⟩)).1 q.2 (hks hq).2).2)
    (fun q hq s hs => hΦ ▸ (h4 (h5 (q.1, s) ⟨(hkt hq).1, hs⟩)).2 q.2 (hkt hq).2) hF hFl hε
  rw [hΦ] at h9
  exact ⟨l'', h6, h7, h8, fun x hx t ht => h9 (x, t) (hkn hx t ht)⟩

end FurtherProofs.TautFoliation

end
