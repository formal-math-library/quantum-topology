/-
A clock and a region for one of finitely many curves.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Clocks for curves

Finitely many curves in a product of lines have limits at both ends and do not meet each other, nor
themselves, nor the limits.  Where one of the curves passes a hyperplane, a region is chosen so that
of all points near the curves and the limits only those near this passage lie in the hyperplane and
in the region.  A path that follows the curve passes there exactly once.

## Main definition

* `FurtherProofs.MonopoleKnot.IsPassage δ E c V q k h b`: the passage of the curve `c q`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isPassage`: small regions around a point of a curve.
* `FurtherProofs.MonopoleKnot.exists_forall_mem_of_sum_le`: they fix the curve and the time.
-/

open scoped Topology Uniformity
open Set Filter Function

namespace FurtherProofs.MonopoleKnot

/-- The curve `c q` passes the hyperplane `y k = h` in the region `b ≤ 0`.  There no point is
`V`-near `E`, and points which are `V`-near the curves are near `c q`, lie inside the region and
move in the direction of `c q`.  Paths which are `V`-near `c q` are there exactly once.  The
coordinate `δ k` is the velocity of `k`. -/
structure IsPassage {κ Q : Type*} (δ : κ → κ) (E : Set (κ → ℝ)) (c : Q → ℝ → κ → ℝ)
    (V : Set ((κ → ℝ) × (κ → ℝ))) (q : Q) (k : κ) (h : ℝ) (b : (κ → ℝ) → ℝ) : Prop where
  notMem {y : κ → ℝ} : y k = h → b y ≤ 0 → ∀ e ∈ E, (e, y) ∉ V
  eq_and_neg {y : κ → ℝ} {q' : Q} {τ : ℝ} : y k = h → b y ≤ 0 → (c q' τ, y) ∈ V →
    q' = q ∧ b y < 0 ∧ 0 < y (δ k) * c q 0 (δ k)
  existsUnique {f : ℝ → κ → ℝ} : (∀ τ, HasDerivAt (fun τ => f τ k) (f τ (δ k)) τ) →
    (∀ τ, (c q τ, f τ) ∈ V) → ∃! τ, f τ k = h ∧ b (f τ) ≤ 0

variable {κ Q : Type*} {E : Set (κ → ℝ)} {c : Q → ℝ → κ → ℝ}

theorem IsPassage.mono {δ : κ → κ} {V V' : Set ((κ → ℝ) × (κ → ℝ))} {q : Q} {k : κ} {h : ℝ}
    {b : (κ → ℝ) → ℝ} (hp : IsPassage δ E c V q k h b) (hV : V' ⊆ V) :
    IsPassage δ E c V' q k h b :=
  ⟨fun h0 hb e he h => hp.notMem h0 hb e he (hV h), fun h0 hb h => hp.eq_and_neg h0 hb (hV h),
    fun hf h => hp.existsUnique hf fun τ => hV (h τ)⟩

private theorem eventually_eq_and_abs_lt [Finite Q] (hc : ∀ q, Continuous (c q))
    (hcE : ∀ q, ∃ e ∈ E, ∃ e' ∈ E, Tendsto (c q) atBot (𝓝 e) ∧ Tendsto (c q) atTop (𝓝 e'))
    (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ, c q τ ∉ E) (q : Q) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 (c q 0), ∀ q' τ, c q' τ = x → q' = q ∧ |τ| < ε := by
  refine eventually_all.2 fun q' => eventually_comap.1 (mem_iff_ultrafilter.2 fun U hU => ?_)
  have hU : Tendsto (c q') U (𝓝 (c q 0)) := tendsto_iff_comap.2 hU
  by_cases h : ↑U ≤ cocompact ℝ
  · obtain ⟨e, he, e', he', h1, h2⟩ := hcE q'
    rw [cocompact_eq_atBot_atTop, Ultrafilter.le_sup_iff] at h
    rcases h with h | h
    · exact (hcn q 0 (tendsto_nhds_unique (h1.mono_left h) hU ▸ he)).elim
    · exact (hcn q 0 (tendsto_nhds_unique (h2.mono_left h) hU ▸ he')).elim
  · obtain ⟨s, hs, hs'⟩ := Filter.not_le.1 h
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
    obtain ⟨t, -, h⟩ := hK.ultrafilter_le_nhds' U
      (Ultrafilter.compl_notMem_iff.1 fun h => hs' (mem_of_superset h hKs))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hci (a₁ := (q', t)) (a₂ := (q, 0))
      (tendsto_nhds_unique (((hc q').tendsto t).mono_left h) hU))
    exact h ((eventually_abs_sub_lt 0 hε).mono fun τ hτ => ⟨rfl, by simpa using hτ⟩)

private theorem exists_forall_abs_sub_lt {x₀ : κ → ℝ} {P : (κ → ℝ) → Prop}
    (h : ∀ᶠ x in 𝓝 x₀, P x) :
    ∃ (A : Finset κ) (η : ℝ), 0 < η ∧ ∀ x, (∀ a ∈ A, |x a - x₀ a| < η) → P x := by
  rw [nhds_pi] at h
  obtain ⟨A, t, ht, hA⟩ := mem_pi'.1 h
  have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ a ∈ A, Metric.ball (x₀ a) η ⊆ t a :=
    eventually_mem_nhdsWithin.and ((eventually_all_finset A).2 fun a _ => by
      obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 (ht a)
      exact mem_of_superset (Ioo_mem_nhdsGT hη) fun ξ hξ =>
        (Metric.ball_subset_ball hξ.2.le).trans h)
  obtain ⟨η, hη, h⟩ := h.exists
  exact ⟨A, η, hη, fun x hx => hA fun a ha => h a ha (hx a ha)⟩

private theorem mul_sub_lt_sub {g g' : ℝ → ℝ} (hg : ∀ τ, HasDerivAt g (g' τ) τ) {ε μ : ℝ}
    (h : ∀ τ, |τ| ≤ ε → μ < g' τ) {s t : ℝ} (hs : |s| ≤ ε) (ht : |t| ≤ ε) (hst : s < t) :
    μ * (t - s) < g t - g s :=
  (convex_Icc (-ε) ε).mul_sub_lt_image_sub_of_lt_deriv
    (fun τ _ => (hg τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hg τ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (h τ (abs_le.2 (mem_Icc.1 (interior_subset hτ)))).trans_eq (hg τ).deriv.symm)
    s (abs_le.1 hs) t (abs_le.1 ht) hst

/-- **A clock and a region** for one of finitely many curves.  They may be changed slightly. -/
theorem exists_isPassage [Finite Q] {δ : κ → κ} {E : Set (κ → ℝ)} {c : Q → ℝ → κ → ℝ}
    (hE : E.Finite) (hc : ∀ q k τ, HasDerivAt (fun τ => c q τ k) (c q τ (δ k)) τ)
    (hcE : ∀ q, ∃ e ∈ E, ∃ e' ∈ E, Tendsto (c q) atBot (𝓝 e) ∧ Tendsto (c q) atTop (𝓝 e'))
    (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ, c q τ ∉ E) (q : Q) {k : κ}
    (hk : c q 0 (δ k) ≠ 0) :
    ∃ (A₀ : Finset κ) (r₀ : ℝ), 0 < r₀ ∧ ∀ A ⊇ A₀, ∀ r ∈ Ioo 0 r₀, ∃ ν > 0, ∃ V ∈ 𝓤 (κ → ℝ),
      ∀ h r', |h - c q 0 k| < ν → |r' - r| < ν →
        IsPassage δ E c V q k h fun y => ∑ a ∈ A, (y a - c q 0 a) ^ 2 - r' := by
  classical
  have hcont (q : Q) (a : κ) : Continuous fun τ => c q τ a :=
    continuous_iff_continuousAt.2 fun τ => (hc q a τ).continuousAt
  obtain ⟨w, hw⟩ : ∃ w, c q 0 (δ k) = w := ⟨_, rfl⟩
  rw [hw] at hk
  have hw0 : 0 < w ^ 2 := by positivity
  obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ τ, |τ| ≤ ε → w ^ 2 / 2 < c q τ (δ k) * w := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((((hcont q (δ k)).mul_const w).tendsto
      0).eventually_const_lt (show w ^ 2 / 2 < c q 0 (δ k) * w by rw [hw]; linarith))
    exact ⟨ε / 2, half_pos hε, fun τ hτ => h (by
      rw [Real.dist_eq, sub_zero]; linarith)⟩
  obtain ⟨A₀, η, hη, hA₀⟩ := exists_forall_abs_sub_lt (.and (hE.isClosed.isOpen_compl.mem_nhds
    (hcn q 0)) (eventually_eq_and_abs_lt (fun q => continuous_pi (hcont q)) hcE hci hcn q hε))
  refine ⟨A₀, (η / 2) ^ 2, by positivity, fun A hA r ⟨hr0, hr⟩ => ?_⟩
  obtain ⟨ε₁, hε₁, hε₁', h2⟩ : ∃ ε₁ > 0, ε₁ ≤ ε ∧ ∀ τ, |τ| ≤ ε₁ →
      ∑ a ∈ A, (c q τ a - c q 0 a) ^ 2 < r / 4 := by
    have h : Continuous fun τ => ∑ a ∈ A, (c q τ a - c q 0 a) ^ 2 :=
      continuous_finsetSum A fun a _ => ((hcont q a).sub continuous_const).pow 2
    obtain ⟨ε', hε', h⟩ := Metric.eventually_nhds_iff.1 ((h.tendsto 0).eventually_lt_const
      (show ∑ a ∈ A, (c q 0 a - c q 0 a) ^ 2 < r / 4 by simpa using by positivity))
    refine ⟨min ε (ε' / 2), by positivity, min_le_left _ _, fun τ hτ => h ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [min_le_right ε (ε' / 2)]
  obtain ⟨ν, hν, hν₁, hν₂, hν₃, hν₄, hν₅, hν₆⟩ : ∃ ν > 0, ν < η / 2 ∧ A.card * ν ^ 2 < r / 8 ∧
      ν * |w| < w ^ 2 / 4 ∧ 2 * ν * |w| < w ^ 2 / 2 * ε₁ ∧ ν < r / 4 ∧ ν < (η / 2) ^ 2 - r := by
    have h {φ : ℝ → ℝ} (hφ : Continuous φ) {b : ℝ} (hb : φ 0 < b) : ∀ᶠ ν in 𝓝[>] 0, φ ν < b :=
      ((hφ.tendsto 0).eventually_lt_const hb).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and ((h continuous_id (half_pos hη)).and
      ((h (φ := fun ν => A.card * ν ^ 2) (by fun_prop) (by simpa using by positivity)).and
        ((h (φ := fun ν => ν * |w|) (by fun_prop) (by simpa using by positivity)).and
          ((h (φ := fun ν => 2 * ν * |w|) (by fun_prop) (by simpa using by positivity)).and
            ((h continuous_id (by positivity)).and (h continuous_id (sub_pos.2 hr)))))))).exists
  -- Points in the region are near the point `c q 0` of the curve.
  have h3 {y : κ → ℝ} (hy : ∑ a ∈ A, (y a - c q 0 a) ^ 2 ≤ (η / 2) ^ 2) {a : κ} (ha : a ∈ A) :
      |y a - c q 0 a| ≤ η / 2 :=
    abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun a => (y a - c q 0 a) ^ 2)
      (fun a _ => sq_nonneg _) ha).trans hy) (by positivity)
  let B := insert k (insert (δ k) A)
  have h4 {x y : κ → ℝ} (hxy : ∀ a ∈ B, |x a - y a| < ν)
      (hy : ∑ a ∈ A, (y a - c q 0 a) ^ 2 ≤ (η / 2) ^ 2) :
      x ∉ E ∧ ∀ q' τ, c q' τ = x → q' = q ∧ |τ| < ε :=
    hA₀ x fun a ha => by
      have h5 := hxy a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hA ha)))
      linarith [abs_sub_le (x a) (y a) (c q 0 a), h3 hy (hA ha)]
  have hw' {u v : ℝ} (h : |u - v| < ν) : |u * w - v * w| < ν * |w| := by
    rw [← sub_mul, abs_mul]
    exact mul_lt_mul_of_pos_right h (abs_pos.2 hk)
  have h5 {τ : ℝ} (hτ : |τ| ≤ ε₁) {y : κ → ℝ} (hy : ∀ a ∈ B, |c q τ a - y a| < ν) :
      ∑ a ∈ A, (y a - c q 0 a) ^ 2 < 3 * r / 4 := by
    have h6 : ∑ a ∈ A, (y a - c q 0 a) ^ 2 ≤
        ∑ a ∈ A, (2 * (c q τ a - c q 0 a) ^ 2 + 2 * ν ^ 2) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h7 := sq_lt_sq' (abs_lt.1 (hy a (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ha)))).1 (abs_lt.1 (hy a (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem ha)))).2
      nlinarith [sq_nonneg ((c q τ a - c q 0 a) + (c q τ a - y a))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h6
    linarith [h2 τ hτ]
  have h6 {τ : ℝ} (hτ : |τ| ≤ ε) {y : κ → ℝ} (hy : ∀ a ∈ B, |c q τ a - y a| < ν) :
      w ^ 2 / 4 < y (δ k) * w := by
    have h7 := hw' (hy (δ k) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    linarith [(abs_lt.1 h7).2, h1 τ hτ]
  have h7 (s t : ℝ) (hs : |s| ≤ ε) (ht : |t| ≤ ε) (hst : s < t) :
      w ^ 2 / 2 * (t - s) < c q t k * w - c q s k * w :=
    mul_sub_lt_sub (fun τ => (hc q k τ).mul_const w) h1 hs ht hst
  refine ⟨ν, hν, {p | ∀ a ∈ B, |p.1 a - p.2 a| < ν}, (eventually_all_finset B).2 fun a _ =>
    Pi.uniformContinuous_proj (fun _ => ℝ) a (Metric.dist_mem_uniformity hν),
      fun h r' hh hr' => ?_⟩
  have hh' := abs_lt.1 (hw' hh)
  have hr1 := abs_lt.1 hr'
  have h8 {τ : ℝ} (hτ : |τ| < ε) {y : κ → ℝ} (hy : ∀ a ∈ B, |c q τ a - y a| < ν)
      (hyk : y k = h) : |τ| < ε₁ := by
    have h9 := abs_lt.1 (hw' (hy k (Finset.mem_insert_self _ _)))
    rw [hyk] at h9
    refine abs_lt.2 ⟨?_, ?_⟩
    · by_contra! h
      nlinarith [h7 τ 0 hτ.le (by simpa using hε.le) (by linarith)]
    · by_contra! h
      nlinarith [h7 0 τ (by simpa using hε.le) hτ.le (by linarith)]
  refine ⟨fun hyk hy e he h => (h4 h (by linarith)).1 he, fun {y q' τ} hyk hy h => ?_,
    fun {f} hf hfV => ?_⟩
  · obtain ⟨rfl, hτ⟩ := (h4 h (by linarith)).2 q' τ rfl
    refine ⟨rfl, ?_, (by positivity : 0 < w ^ 2 / 4).trans ?_⟩
    · linarith [h5 (h8 hτ h hyk).le h]
    · rw [hw]
      exact h6 hτ.le h
  · have h9 (τ : ℝ) := abs_lt.1 (hw' (hfV τ k (Finset.mem_insert_self _ _)))
    have h10 : |ε₁| ≤ ε := (abs_of_pos hε₁).trans_le hε₁'
    have h11 : h * w ∈ (fun τ => f τ k * w) '' Icc (-ε₁) ε₁ := by
      refine intermediate_value_Icc (by linarith)
        (fun τ _ => ((hf τ).mul_const w).continuousAt.continuousWithinAt) ⟨?_, ?_⟩
      · linarith [h7 (-ε₁) 0 (by simpa using h10) (by simpa using hε.le) (by linarith), h9 (-ε₁)]
      · linarith [h7 0 ε₁ (by simpa using hε.le) h10 hε₁, h9 ε₁]
    obtain ⟨τ, hτ, h11⟩ := h11
    refine ⟨τ, ⟨mul_right_cancel₀ hk h11, by linarith [h5 (abs_le.2 hτ) (hfV τ)]⟩,
      fun τ' ⟨h12, h13⟩ => ?_⟩
    have h14 (s t : ℝ) (hs : |s| ≤ ε) (ht : |t| ≤ ε) (hst : s < t) : f s k ≠ f t k := fun h => by
      have h15 := mul_sub_lt_sub (fun τ => (hf τ).mul_const w) (fun τ hτ => h6 hτ (hfV τ)) hs ht hst
      rw [h, sub_self] at h15
      exact h15.not_ge (mul_nonneg (by positivity) (sub_nonneg.2 hst.le))
    have h15 := ((h4 (hfV τ') (by linarith)).2 q τ' rfl).2.le
    have h16 := (abs_le.2 hτ).trans hε₁'
    have h17 : f τ' k = f τ k := h12.trans (mul_right_cancel₀ hk h11).symm
    exact by_contra fun h => (lt_or_gt_of_ne h).elim (fun h => h14 _ _ h15 h16 h h17)
      fun h => h14 _ _ h16 h15 h h17.symm

/-- A curve with limits at both ends is uniformly continuous. -/
private theorem uniformContinuous_of_tendsto {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul ℝ F] {g : ℝ → F} (hg : Continuous g) {e e' : F}
    (h : Tendsto g atBot (𝓝 e)) (h' : Tendsto g atTop (𝓝 e')) : UniformContinuous g := by
  have h1 : UniformContinuous fun τ : ℝ => max 0 (min 1 τ) • (e' - e) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (e' - e)).uniformContinuous.comp
      ((LipschitzWith.id.const_min 1).const_max 0).uniformContinuous
  have h2 : UniformContinuous fun τ : ℝ => g τ - max 0 (min 1 τ) • (e' - e) := by
    refine (hg.sub h1.continuous).uniformContinuous_of_tendsto_cocompact (x := e) ?_
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨h.congr' ?_, ?_⟩
    · filter_upwards [eventually_le_atBot 0] with τ hτ
      simp [hτ]
    · have h3 := h'.sub_const (e' - e)
      rw [sub_sub_cancel] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with τ hτ
      simp [hτ]
  simpa using h2.add h1

/-- **A region fixes the curve and the time**: paths that follow one of finitely many curves, and
are in a small region about the point `c q 0` at the time zero, follow `c q` without a
translation. -/
theorem exists_forall_mem_of_sum_le [Finite Q] (hE : E.Finite) (hc : ∀ q, Continuous (c q))
    (hcE : ∀ q, ∃ e ∈ E, ∃ e' ∈ E, Tendsto (c q) atBot (𝓝 e) ∧ Tendsto (c q) atTop (𝓝 e'))
    (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ, c q τ ∉ E) (q : Q)
    {W : Set ((κ → ℝ) × (κ → ℝ))} (hW : W ∈ 𝓤 (κ → ℝ)) :
    ∃ (A₀ : Finset κ) (r₀ : ℝ), 0 < r₀ ∧ ∃ V ∈ 𝓤 (κ → ℝ), ∀ A ⊇ A₀, ∀ y : κ → ℝ,
      ∑ a ∈ A, (y a - c q 0 a) ^ 2 ≤ r₀ → (∀ e ∈ E, (e, y) ∉ V) ∧
        ∀ (q' : Q) (σ : ℝ) (f : ℝ → κ → ℝ), f 0 = y → (∀ τ, (c q' (σ + τ), f τ) ∈ V) →
          q' = q ∧ ∀ τ, (c q τ, f τ) ∈ W := by
  obtain ⟨W₁, hW₁, hW⟩ := comp_mem_uniformity_sets hW
  obtain ⟨e, -, e', -, he, he'⟩ := hcE q
  obtain ⟨ε, hε, h1⟩ := Metric.mem_uniformity_dist.1
    (uniformContinuous_of_tendsto (hc q) he he' hW₁)
  obtain ⟨V₀, hV₀, h2⟩ := UniformSpace.mem_nhds_iff.1 (inter_mem
    (hE.isClosed.isOpen_compl.mem_nhds (hcn q 0)) (eventually_eq_and_abs_lt hc hcE hci hcn q hε))
  obtain ⟨V₁, hV₁, h3⟩ := comp_mem_uniformity_sets hV₀
  obtain ⟨A₀, η, hη, hA₀⟩ := exists_forall_abs_sub_lt (UniformSpace.ball_mem_nhds (c q 0) hV₁)
  refine ⟨A₀, (η / 2) ^ 2, by positivity, W₁ ∩ Prod.swap ⁻¹' V₁,
    inter_mem hW₁ (symm_le_uniformity hV₁), fun A hA y hy => ?_⟩
  have h4 {x : κ → ℝ} (hx : (x, y) ∈ W₁ ∩ Prod.swap ⁻¹' V₁) :
      x ∉ E ∧ ∀ q' τ, c q' τ = x → q' = q ∧ |τ| < ε := by
    refine h2 (h3 ⟨y, hA₀ y fun a ha => ?_, hx.2⟩)
    have h5 : |y a - c q 0 a| ≤ η / 2 := abs_le_of_sq_le_sq ((Finset.single_le_sum
      (f := fun a => (y a - c q 0 a) ^ 2) (fun _ _ => sq_nonneg _) (hA ha)).trans hy)
        (by positivity)
    linarith
  refine ⟨fun e he h => (h4 h).1 he, fun q' σ f hf h => ?_⟩
  obtain ⟨rfl, hσ⟩ := (h4 (hf ▸ h 0)).2 q' σ (by rw [add_zero])
  exact ⟨rfl, fun τ => hW ⟨_, h1 (by simpa [Real.dist_eq] using hσ), (h τ).1⟩⟩

end FurtherProofs.MonopoleKnot
