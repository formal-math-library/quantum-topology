/-
Operators over a cylinder with slice terms are glued.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineFredholm

/-!
# Operators over a cylinder are glued

An operator over a cylinder whose slice term converges looks like its limit at late times.  So two
operators with a common limit in the middle are glued to one operator.  Its slice term is the first
path, followed by the second one after a long time.

## Main definition

* `FurtherProofs.InstantonKnot.followed β c b b'`: one path after the other.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSplitting_lineOperator`: operators split in the
  limit if their slice terms do.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSplit_of_mem_lineOperators`: **operators are
  glued.**
* `FurtherProofs.InstantonKnot.MetricBundle.isSplitting_of_mem_lineOperators`: an operator splits
  into itself and its limit.
* `FurtherProofs.InstantonKnot.MetricBundle.agreeNear_of_mem_lineOperators`: near the place of the
  cut it looks like its first limit.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Path

variable {X : Type*} [NormedAddCommGroup X] {b : ℝ → X} {β : X} {σ ε : ℝ}

/-- A path is near its limit at early times. -/
theorem eventually_forall_norm_sub_le_of_atBot (hσ : σ * σ = 1)
    (hb : Tendsto (fun t => b (σ * t)) atBot (𝓝 β)) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ t, σ * t ≤ -r → ‖b t - β‖ ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((hb.sub_const β).norm.eventually_le_const
    (by rwa [sub_self, norm_zero]))
  filter_upwards [eventually_ge_atTop (-a)] with r hr t ht
  have h1 := ha (σ * t) (by linarith)
  rwa [← mul_assoc, hσ, one_mul] at h1

/-- A path is near its limit at late times. -/
theorem eventually_forall_norm_sub_le_of_atTop (hσ : σ * σ = 1)
    (hb : Tendsto (fun t => b (σ * t)) atTop (𝓝 β)) (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ t, r ≤ σ * t → ‖b t - β‖ ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((hb.sub_const β).norm.eventually_le_const
    (by rwa [sub_self, norm_zero]))
  filter_upwards [eventually_ge_atTop a] with r hr t ht
  have h1 := ha (σ * t) (hr.trans ht)
  rwa [← mul_assoc, hσ, one_mul] at h1

/-- The path `b` with the path `b'` behind it, whose times are moved by `c`.  Far away from each
other both are near `β`. -/
def followed (β : X) (c : ℝ) (b b' : ℝ →ᵇ X) : ℝ →ᵇ X :=
  b + (b'.compContinuous ⟨(· + c), by fun_prop⟩ - .const ℝ β)

theorem norm_sub_followed (c t : ℝ) (b b' : ℝ →ᵇ X) :
    ‖b t - followed β c b b' t‖ = ‖b' (t + c) - β‖ := by
  rw [norm_sub_rev]
  exact congrArg norm (add_sub_cancel_left (b t) (b' (t + c) - β))

theorem norm_sub_followed' (c t : ℝ) (b b' : ℝ →ᵇ X) :
    ‖b' t - followed β c b b' (t + -c)‖ = ‖b (t + -c) - β‖ := by
  have h1 : followed β c b b' (t + -c) = b (t + -c) + (b' (t + -c + c) - β) := rfl
  rw [h1, neg_add_cancel_right, norm_sub_rev]
  congr 1
  abel

theorem tendsto_followed {l : Filter ℝ} (hl : ∀ c, Tendsto (· + c) l l) (hσ : σ * σ = 1) (c : ℝ)
    {b b' : ℝ →ᵇ X} {β₀ β₁ β₂ : X} (h : Tendsto (fun t => b (σ * t)) l (𝓝 β₀))
    (h' : Tendsto (fun t => b' (σ * t)) l (𝓝 β₁)) (hβ : β₀ + (β₁ - β) = β₂) :
    Tendsto (fun t => followed β c b b' (σ * t)) l (𝓝 β₂) := by
  rw [← hβ]
  refine h.add (((h'.comp (hl (σ * c))).congr fun t => congrArg b' ?_).sub_const β)
  change σ * (t + σ * c) = σ * t + c
  linear_combination c * hσ

end Path

/-- The norm of a tail. -/
private theorem inner_tailLp {X V : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hs : Measurable s) (a : ℝ) (f : Lp V 2 μ) :
    ⟪f, tailLp hs a f⟫ = ‖tailLp hs a f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ((coeFn_tailLp hs a f).mono fun x hx => ?_)
  dsimp only
  rw [hx]
  by_cases h : x ∈ {x | a ≤ s x}
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, inner_zero_right, inner_zero_right]

theorem tailLp_zero {X V : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    [NormedAddCommGroup V] (hs : Measurable s) (a : ℝ) : tailLp hs a (0 : Lp V 2 μ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tailLp hs a (0 : Lp V 2 μ), Lp.coeFn_zero V 2 μ] with x h1 h2
  rw [h1, h2]
  exact indicator_apply_eq_zero.2 fun _ => h2

/-- Maps of the values keep tails. -/
private theorem tailLp_compLpL {X V W : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hs : Measurable s) (a : ℝ) (L : V →L[ℝ] W) (f : Lp V 2 μ) :
    tailLp hs a (L.compLpL 2 μ f) = L.compLpL 2 μ (tailLp hs a f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tailLp hs a (L.compLpL 2 μ f), coeFn_tailLp hs a f,
    L.coeFn_compLpL (p := 2) f, L.coeFn_compLpL (p := 2) (tailLp hs a f)] with x h1 h2 h3 h4
  rw [h1, h4, h2]
  by_cases h : x ∈ {x | a ≤ s x}
  · rw [indicator_of_mem h, indicator_of_mem h, h3]
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero]

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V) {s : ℝ → ℝ} (hs : Continuous s) {a ε : ℝ} (hε : 0 ≤ ε)
  {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (hb : ∀ t, a ≤ s t → ‖b t‖ ≤ ε)

include hε hb

private theorem norm_tailLp_sliceEquiv_le (f : Lp V 2 T.cylinder.volume) :
    ‖tailLp hs.measurable a (F.sliceEquiv (F.sliceTerm b f))‖ ≤ ε * ‖f‖ := by
  rw [← F.sliceEquiv.norm_map f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_tailLp hs.measurable a (F.sliceEquiv (F.sliceTerm b f)),
    F.coeFn_sliceEquiv_sliceTerm b f] with t h4 h5
  rw [h4]
  by_cases h : t ∈ {t | a ≤ s t}
  · rw [indicator_of_mem h, h5]
    exact (b t).le_of_opNorm_le (hb t h) _
  · rw [indicator_of_notMem h, norm_zero]
    positivity

/-- **A slice term has small values** at the times where it is small. -/
theorem MetricBundle.norm_tailLp_sliceTerm_le (f : Lp V 2 T.cylinder.volume) :
    ‖tailLp (hs.measurable.comp measurable_fst) a (F.sliceTerm b f)‖ ≤ ε * ‖f‖ := by
  have h1 := inner_tailLp (hs.measurable.comp measurable_fst) a (F.sliceTerm b f)
  have h2 : ∀ᵐ p ∂T.cylinder.volume, p.1 ∈ {t | s t < a} →
      tailLp (hs.measurable.comp measurable_fst) a (F.sliceTerm b f) p = 0 := by
    filter_upwards [coeFn_tailLp (hs.measurable.comp measurable_fst) a (F.sliceTerm b f)]
      with p hp h
    have h' : p ∉ {p : ℝ × N | a ≤ (s ∘ Prod.fst) p} := not_le.2 h
    exact hp.trans (indicator_of_notMem h' _)
  generalize tailLp (hs.measurable.comp measurable_fst) a (F.sliceTerm b f) = g at h1 h2 ⊢
  have h3 := abs_inner_le_tailLp hs.measurable a (F.sliceEquiv (F.sliceTerm b f))
    (F.sliceEquiv_ae_eq_zero (isOpen_lt hs continuous_const) h2)
  rw [F.sliceEquiv.inner_map_map, F.sliceEquiv.norm_map, h1, abs_of_nonneg (sq_nonneg _)] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (norm_tailLp_sliceEquiv_le F hs hε hb f)
    (norm_nonneg g))
  rcases (norm_nonneg g).eq_or_lt with h5 | h5
  · exact h5.symm.trans_le (by positivity)
  · exact le_of_mul_le_mul_right ((sq _).symm.trans_le h4) h5

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section End

variable {Ψ : T.End J} {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) {a : ℝ}

open MetricFrame.End (laterPieces)

/-- **Operators split in the limit** if their slice terms do. -/
theorem MetricBundle.isSplitting_lineOperator
    {b : Ioi (0 : ℝ) → ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {b' b'' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h' : ∀ ε > 0, ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ t, Ψ.sign * t + 2 * a < 3 / 2 * r →
      ‖b' t - b r t‖ ≤ ε)
    (h'' : ∀ ε > 0, ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ t, -Ψ.sign * t < 3 / 2 * r →
      ‖b'' t - b r (t + Ψ.sign * (2 * r - 2 * a))‖ ≤ ε) :
    IsSplitting atTop (laterPieces W hF' a) (fun r => F.lineOperator F' γ L L' (b r))
      ((F.lineOperator F' γ L L' b').prodMap (F.lineOperator F' γ L L' b'')) := fun ε hε => by
  have h1 : Tendsto (fun r : Ioi (0 : ℝ) => 2 * (‖symbolMap γ‖ * (neckSlope / r))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun r : Ioi (0 : ℝ) => neckSlope / r) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (map_val_Ioi_atTop 0).le _
    simpa using (h3.const_mul ‖symbolMap γ‖).const_mul 2
  have h2 : 0 < ε / (4 * (‖L'‖ * ‖L‖ + 1)) := by positivity
  filter_upwards [h1.eventually_le_const (half_pos hε), h' _ h2, h'' _ h2] with r h1 h3 h4
  refine (isSplit_lineOperator hF' h2.le h3 h4).mono ?_
  have h5 : ‖L'‖ * (ε / (4 * (‖L'‖ * ‖L‖ + 1))) * ‖L‖ ≤ ε / 4 := by
    rw [mul_right_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- Two operators are near each other on the sections which vanish at the times where their slice
terms are not near each other. -/
theorem MetricBundle.norm_lineOperator_sub_le {U : Set ℝ} (hU : IsOpen U) {ε : ℝ} (hε : 0 ≤ ε)
    {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t ∉ U, ‖b' t - b t‖ ≤ ε) {G : F'.jets}
    (hG : ∀ᵐ p ∂Ψ.frame.cylinder.volume, p.1 ∈ U → F'.jetValue G p = 0) :
    ‖F.lineOperator F' γ L L' b' G - F.lineOperator F' γ L L' b G‖ ≤ ‖L'‖ * ε * ‖L‖ * ‖G‖ := by
  rw [lineOperator_sub_apply]
  exact (norm_compLpL_sliceTerm_le hU hε hb hG).trans
    (mul_le_mul_of_nonneg_left (norm_jetValue_le G) (by positivity))

/-- The difference of two operators has small values at the times where their slice terms are near
each other. -/
theorem MetricBundle.norm_tailLp_lineOperator_sub_le {s : ℝ → ℝ} (hs : Continuous s) {r ε : ℝ}
    (hε : 0 ≤ ε)
    {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t, r ≤ s t → ‖b' t - b t‖ ≤ ε) (G : F'.jets) :
    ‖tailLp (hs.measurable.comp measurable_fst) r
      (F.lineOperator F' γ L L' b' G - F.lineOperator F' γ L L' b G)‖ ≤ ‖L'‖ * ε * ‖L‖ * ‖G‖ := by
  have h1 := F.norm_tailLp_sliceTerm_le hs hε (b := b' - b) hb (L.compLpL 2 _ (F'.jetValue G))
  have h2 := ((L.compLpL 2 Ψ.frame.cylinder.volume).le_of_opNorm_le L.norm_compLpL_le
    (F'.jetValue G)).trans (mul_le_mul_of_nonneg_left (norm_jetValue_le G) (norm_nonneg L))
  rw [lineOperator_sub_apply, tailLp_compLpL, mul_assoc, mul_assoc]
  exact ((L'.compLpL 2 _).le_of_opNorm_le L'.norm_compLpL_le _).trans
    (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hε)) (norm_nonneg L'))

variable {β₀ β₁ β₂ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {K K' : F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}

include hF' in
/-- **Operators over the cylinder are glued**: the limits in the middle have to agree. -/
theorem MetricBundle.exists_isSplit_of_mem_lineOperators (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁)
    (hK' : K' ∈ F.lineOperators F' γ L L' β₁ β₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∃ G ∈ F.lineOperators F' γ L L' β₀ β₂,
      (laterPieces W hF' a r).IsSplit G (K.prodMap K') ε := by
  obtain ⟨b, hb₀, hb₁, rfl⟩ := hK
  obtain ⟨b', hb₁', hb₂, rfl⟩ := hK'
  have h2 (r : Ioi (0 : ℝ)) (t : ℝ) : Ψ.sign * (t + -(Ψ.sign * (2 * r - 2 * a))) =
      Ψ.sign * t - (2 * r - 2 * a) := by
    rw [mul_add, mul_neg, Ψ.sign_mul_cancel_left, ← sub_eq_add_neg]
  have h1 : IsSplitting atTop (laterPieces W hF' a)
      (fun r => F.lineOperator F' γ L L' (followed β₁ (-(Ψ.sign * (2 * r - 2 * a))) b b'))
        ((F.lineOperator F' γ L L' b).prodMap (F.lineOperator F' γ L L' b')) := by
    refine isSplitting_lineOperator hF' (fun ε hε => ?_) fun ε hε => ?_
    · have h3 := eventually_forall_norm_sub_le_of_atBot Ψ.sign_mul_self hb₁' hε
      filter_upwards [(Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le).eventually h3] with
        r hr t ht
      exact (norm_sub_followed _ t b b').trans_le (hr _ (by rw [h2]; linarith))
    · have h3 := eventually_forall_norm_sub_le_of_atTop Ψ.sign_mul_self hb₁ hε
      have h4 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2 - 2 * a) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le)
      filter_upwards [h4.eventually h3] with r hr t ht
      have h5 := norm_sub_followed' (β := β₁) (-(Ψ.sign * (2 * r - 2 * a))) t b b'
      rw [neg_neg] at h5
      refine h5.trans_le (hr _ ?_)
      rw [mul_add, Ψ.sign_mul_cancel_left]
      linarith
  filter_upwards [h1 ε hε] with r hr
  refine ⟨_, ⟨followed β₁ (-(Ψ.sign * (2 * r - 2 * a))) b b', ?_, ?_, rfl⟩, hr⟩
  · exact tendsto_followed (fun c => tendsto_atBot_add_const_right _ c tendsto_id) Ψ.sign_mul_self _
      hb₀ hb₁' (by rw [sub_self, add_zero])
  · exact tendsto_followed (fun c => tendsto_atTop_add_const_right _ c tendsto_id) Ψ.sign_mul_self _
      hb₁ hb₂ (add_sub_cancel _ _)

/-- **An operator over the cylinder splits** into itself and its limit. -/
theorem MetricBundle.isSplitting_of_mem_lineOperators (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) :
    IsSplitting atTop (laterPieces W hF' a) (fun _ => K)
      (K.prodMap (F.lineOperator F' γ L L' (.const ℝ β₁))) := by
  obtain ⟨b, -, hb, rfl⟩ := hK
  refine isSplitting_lineOperator hF' (fun ε hε => .of_forall fun r t _ => ?_) fun ε hε => ?_
  · exact (norm_eq_zero.2 (sub_self (b t))).trans_le hε.le
  · have h4 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2 - 2 * a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le)
    filter_upwards [h4.eventually (eventually_forall_norm_sub_le_of_atTop Ψ.sign_mul_self hb hε)]
      with r hr t ht
    refine (norm_sub_rev _ _).trans_le (hr _ ?_)
    rw [mul_add, Ψ.sign_mul_cancel_left]
    linarith

theorem mul_div_mul_le {x y c ε n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) (hε : 0 ≤ ε)
    (hn : 0 ≤ n) : x * (ε / (c * (x * y + 1))) * y * (c * n) ≤ ε * n := by
  have h1 : 0 < x * y + 1 := by positivity
  have h2 : x * (ε / (c * (x * y + 1))) * y * (c * n) = x * y / (x * y + 1) * (ε * n) := by
    field_simp
  rw [h2]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one h1).2 (by linarith))

/-- **Near the place of the cut** an operator over the cylinder looks like its first limit. -/
theorem MetricBundle.agreeNear_of_mem_lineOperators {X Y X₁ Y₁ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    {P : Ioi (0 : ℝ) → Pieces X Y (X₁ × F'.jets) (Y₁ × Lp W 2 Ψ.frame.cylinder.volume)}
    (hP : ∀ᶠ r in atTop, (P r).IsBoundedBy 4)
    (hm : ∀ (r : Ioi (0 : ℝ)) v, (P r).mixing v ∈ F'.supportedJets {p | -Ψ.sign * p.1 < r / 2}ᶜ)
    (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) :
    AgreeNear atTop P K (F.lineOperator F' γ L L' (.const ℝ β₀)) := by
  obtain ⟨b, hb, -, rfl⟩ := hK
  intro ε hε
  have h1 : 0 < ε / (17 * (‖L'‖ * ‖L‖ + 1)) := by positivity
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  filter_upwards [hP, h2.eventually
    (eventually_forall_norm_sub_le_of_atBot Ψ.sign_mul_self hb h1)] with r h3 hr' v
  have h5 : ‖(P r).mixing v‖ ≤ 17 * ‖v‖ := by
    have h6 := (norm_snd_le _).trans ((h3.norm_cut _).trans
      (mul_le_mul_of_nonneg_left (h3.norm_glue v) zero_le_four))
    exact (norm_sub_le _ _).trans ((add_le_add h6 (norm_snd_le v)).trans_eq (by ring))
  have h6 : ∀ t ∉ {t | -Ψ.sign * t < r / 2},
      ‖b t - BoundedContinuousFunction.const ℝ β₀ t‖ ≤ ε / (17 * (‖L'‖ * ‖L‖ + 1)) := fun t ht => by
    have h7 : ¬-Ψ.sign * t < r / 2 := ht
    exact hr' t (by linarith)
  have h8 := norm_lineOperator_sub_le (γ := γ) (L := L) (L' := L') (F' := F')
    (isOpen_lt (by fun_prop) continuous_const) h1.le h6 (G := (P r).mixing v)
    ((MetricBundle.mem_supportedJets.1 (hm r v)).mono fun p hp h => (hp (not_not.2 h)).1)
  exact h8.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans
    (mul_div_mul_le (norm_nonneg L') (norm_nonneg L) (by norm_num) hε.le (norm_nonneg v)))

/-- The operators over the cylinder are glued from two others. -/
theorem MetricBundle.isGlueing_lineOperators [FiniteDimensional ℝ W] {𝓛 : Type*}
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hβ : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible) (a : ℝ) (r s t : 𝓛) :
    IsGlueing atTop (laterPieces W hF' a) (F.lineOperators F' γ L L' (β r) (β t))
      (F.lineOperators F' γ L L' (β r) (β s)) (F.lineOperators F' γ L L' (β s) (β t)) where
  isExhausting := MetricFrame.End.isExhausting_laterPieces W hF' a
  whole := isOperatorClass_lineOperators hF' (hβ r) (hβ t)
  first := isOperatorClass_lineOperators hF' (hβ r) (hβ s)
  second := isOperatorClass_lineOperators hF' (hβ s) (hβ t)
  exists_isSplit hK hK' hε := exists_isSplit_of_mem_lineOperators hF' hK hK' hε

end End

end FurtherProofs.InstantonKnot
