/-
Cutting sections over manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tail

/-!
# Longer and longer necks

As the neck of a manifold grows, the place where sections are cut moves away from every compact part
of the halves.  So operators on manifolds with long necks are invertible if the operators on the
halves are, and their signs are products.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isExhausting_pieces`: the places of the cuts move away.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem tendsto_of_norm_sub_le {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι}
    {f : ι → X} {a : X} {c : ι → ℝ} (h : ∀ᶠ i in l, ‖f i - a‖ ≤ c i) (hc : Tendsto c l (𝓝 0)) :
    Tendsto f l (𝓝 a) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) h hc)

private theorem tendsto_of_le {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}
    {f : ι → X →L[ℝ] ℝ} {a : X →L[ℝ] ℝ} {c : ι → ℝ} (h0 : ∀ i, 0 ≤ c i)
    (h : ∀ᶠ i in l, ∀ x, |f i x - a x| ≤ c i * ‖x‖) (hc : Tendsto c l (𝓝 0)) :
    Tendsto f l (𝓝 a) :=
  tendsto_of_norm_sub_le (h.mono fun i hi => (f i - a).opNorm_le_bound (h0 i) hi) hc

section Tail

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → ℝ}

/-- The part of a square integrable function where `a ≤ s`. -/
def tailLp [NormedAddCommGroup V] (hs : Measurable s) (a : ℝ) (f : Lp V 2 μ) : Lp V 2 μ :=
  ((Lp.memLp f).indicator (measurableSet_le (measurable_const (a := a)) hs)).toLp

theorem coeFn_tailLp [NormedAddCommGroup V] (hs : Measurable s) (a : ℝ) (f : Lp V 2 μ) :
    tailLp hs a f =ᵐ[μ] {x | a ≤ s x}.indicator f := MemLp.coeFn_toLp _

/-- **The tails tend to zero.** -/
theorem tendsto_tailLp [NormedAddCommGroup V] (hs : Measurable s) (f : Lp V 2 μ) :
    Tendsto (fun a => ‖tailLp hs a f‖) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (PropertyP.tendsto_eLpNorm_indicator_le hs two_ne_zero ENNReal.ofNat_ne_top (Lp.memLp f))
  exact h.congr fun a => (Lp.norm_toLp _ _).symm

/-- Inner products with functions which live far out. -/
theorem abs_inner_le_tailLp [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hs : Measurable s)
    (a : ℝ) (f : Lp V 2 μ) {g : Lp V 2 μ} (hg : ∀ᵐ x ∂μ, s x < a → g x = 0) :
    |⟪f, g⟫| ≤ ‖tailLp hs a f‖ * ‖g‖ := by
  have h : ⟪f, g⟫ = ⟪tailLp hs a f, g⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg, coeFn_tailLp hs a f] with x h1 h2
    rcases lt_or_ge (s x) a with hx | hx
    · rw [h1 hx, inner_zero_right, inner_zero_right]
    · rw [h2, indicator_of_mem (by exact hx)]
  rw [h]
  exact abs_real_inner_le_norm _ _

end Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  [IsManifold I₂ ∞ N₂] [MeasurableSpace N₂] [BorelSpace N₂] [BoundarylessManifold I₂ N₂]
  [SigmaCompactSpace N₂] [T2Space N₂] {n : ℕ} {T' : MetricFrame I' N n} {T₂ : MetricFrame I₂ N₂ n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F₂ : MetricBundle T₂ V}

namespace MetricFrame.IsSharedCutoff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {j : OpenPartialHomeomorph N M} {δ : ℝ}
  {χ : N → ℝ} {χ' : M → ℝ}
  {j₂ : OpenPartialHomeomorph N₂ M} {δ₂ : ℝ} {χ₂ : N₂ → ℝ} {χ₂' : M → ℝ} {K : Set N}

omit [T2Space M] [T2Space N] in
/-- Functions which live where the cut-off is one do not change when they are glued and cut off. -/
theorem cutLp_cutLp_symm (h : T'.IsSharedCutoff T j δ χ χ') (hK : ∀ x ∈ K, χ x = 1)
    {f : Lp W 2 T'.volume} (hf : ∀ᵐ x ∂T'.volume, x ∉ K → f x = 0) :
    h.cutLp W (h.symm.cutLp W f) = f := by
  refine Lp.ext ?_
  filter_upwards [h.symm.coeFn_cutLp_symm_cutLp f, hf] with x h1 h2
  refine Eq.trans h1 ?_
  by_cases hx : x ∈ K
  · rw [hK x hx, one_pow, one_smul]
  · rw [h2 hx, smul_zero]

omit [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space M] [T2Space N] [T2Space N₂] in
/-- Functions which live where a cut-off is one vanish in the other part. -/
theorem cutLp_cutLp_symm_eq_zero (h : T'.IsSharedCutoff T j δ χ χ')
    (h₂ : T₂.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1)
    (hK : ∀ x ∈ K, χ x = 1) {f : Lp W 2 T'.volume} (hf : ∀ᵐ x ∂T'.volume, x ∉ K → f x = 0) :
    h₂.cutLp W (h.symm.cutLp W f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [h₂.coeFn_cutLp (h.symm.cutLp W f),
    h₂.toIsIdentification.ae_comp (h.symm.coeFn_cutLp f),
    h₂.toIsIdentification.ae_comp (h.symm.toIsIdentification.ae_comp hf),
    Lp.coeFn_zero W 2 T₂.volume] with x h1 h3 h4 h0
  rw [h1, h0, Pi.zero_apply]
  by_cases hx : x ∈ j₂.source
  · rw [h3 hx]
    by_cases hy : j₂ x ∈ j.target
    · by_cases hyK : j.symm (j₂ x) ∈ K
      · have h5 := hsum (j₂ x)
        have h6 : χ' (j₂ x) = 1 := by
          rw [← hK _ hyK, ← h.apply_eq _ (j.map_target hy), j.right_inv hy]
        rw [h6, one_pow, add_eq_left, sq_eq_zero_iff, h₂.apply_eq x hx] at h5
        rw [h5, zero_smul]
      · rw [h4 hx hy hyK, smul_zero, smul_zero]
    · rw [h.symm.eq_zero hy, zero_smul, smul_zero]
  · rw [h₂.eq_zero hx, zero_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] in
/-- Where the cut-off is one near a point on one manifold, it is so on the other one. -/
theorem eventuallyEq_one (h : T'.IsSharedCutoff T j δ χ χ') {x : N}
    (hx : χ =ᶠ[𝓝 x] fun _ => 1) : x ∈ j.source ∧ χ' =ᶠ[𝓝 (j x)] fun _ => 1 := by
  have hxj : x ∈ j.source := by
    by_contra hxj
    exact one_ne_zero (hx.self_of_nhds.symm.trans (h.eq_zero hxj))
  refine ⟨hxj, ?_⟩
  have h1 := (j.symm.continuousAt (j.map_source hxj)).tendsto
  rw [j.left_inv hxj] at h1
  filter_upwards [h1.eventually hx, j.open_target.mem_nhds (j.map_source hxj)] with y hy hyt
  rw [← hy, ← h.apply_eq _ (j.map_target hyt), j.right_inv hyt]

private theorem jetValue_cutJets_symm (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : ∀ x ∈ K, χ x = 1) (J : F'.jets) :
    ∀ᵐ x ∂T'.volume, x ∈ K → F'.jetValue (h.cutJets hF (h.symm.cutJets hF.symm J)) x =
      F'.jetValue J x := by
  rw [h.jetValue_cutJets hF, h.symm.jetValue_cutJets hF.symm]
  filter_upwards [h.symm.coeFn_cutLp_symm_cutLp (F'.jetValue J)] with x h1 hx
  refine Eq.trans h1 ?_
  rw [hK x hx, one_pow, one_smul]

private theorem jetGradient_cutJets_symm (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (J : F'.jets) :
    ∀ᵐ x ∂T'.volume, x ∈ K → F'.jetGradient (h.cutJets hF (h.symm.cutJets hF.symm J)) x =
      F'.jetGradient J x := by
  filter_upwards [h.coeFn_jetGradient_cutJets hF (h.symm.cutJets hF.symm J),
    h.toIsIdentification.ae_comp (h.symm.coeFn_jetGradient_cutJets hF.symm J)] with x h1 h2 hx
  obtain ⟨hxj, hx2⟩ := h.eventuallyEq_one (hK x hx)
  rw [h1, h2 hxj, T'.tensorDeriv_eq_zero (hK x hx), T.tensorDeriv_eq_zero hx2,
    (hK x hx).self_of_nhds, hx2.self_of_nhds, j.left_inv hxj]
  simp

/-- Sections do not change where the cut-off is one when they are glued and cut off. -/
theorem cutJets_cutJets_symm_sub_mem (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (J : F'.jets) :
    h.cutJets hF (h.symm.cutJets hF.symm J) - J ∈ F'.supportedJets Kᶜ := by
  have h1 := h.jetValue_cutJets_symm hF (fun x hx => (hK x hx).self_of_nhds) J
  have h2 := h.jetGradient_cutJets_symm hF hK J
  generalize h.cutJets hF (h.symm.cutJets hF.symm J) = G at h1 h2 ⊢
  rw [MetricBundle.mem_supportedJets, map_sub, map_sub]
  filter_upwards [h1, h2, Lp.coeFn_sub (F'.jetValue G) (F'.jetValue J),
    Lp.coeFn_sub (F'.jetGradient G) (F'.jetGradient J)] with x h3 h4 h5 h6 hx
  rw [h5, h6, Pi.sub_apply, Pi.sub_apply, h3 (not_not.1 hx), h4 (not_not.1 hx), sub_self, sub_self]
  exact ⟨rfl, rfl⟩

omit [BoundarylessManifold I₂ N₂] [SigmaCompactSpace N₂] [T2Space N₂] in
/-- Sections of the other part vanish where the cut-off is one. -/
theorem cutJets_cutJets_symm_mem (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (h₂ : T₂.IsSharedCutoff T j₂ δ₂ χ₂ χ₂')
    (hF₂ : F₂.IsIdentification F j₂) (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1)
    (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (J : F₂.jets) :
    h.cutJets hF (h₂.symm.cutJets hF₂.symm J) ∈ F'.supportedJets Kᶜ := by
  rw [MetricBundle.mem_supportedJets, h.jetValue_cutJets hF, h₂.symm.jetValue_cutJets hF₂.symm]
  filter_upwards [h.coeFn_cutLp (h₂.symm.cutLp V (F₂.jetValue J)),
    h.toIsIdentification.ae_comp (h₂.symm.coeFn_cutLp (F₂.jetValue J)),
    h.coeFn_jetGradient_cutJets hF (h₂.symm.cutJets hF₂.symm J),
    h.toIsIdentification.ae_comp (h₂.symm.coeFn_jetGradient_cutJets hF₂.symm J)]
    with x h3 h4 h5 h6 hx
  have hx1 := hK x (not_not.1 hx)
  obtain ⟨hxj, hx2⟩ := h.eventuallyEq_one hx1
  have h7 : χ₂' =ᶠ[𝓝 (j x)] fun _ => 0 := by
    filter_upwards [hx2] with y hy
    have h8 := hsum y
    rwa [hy, one_pow, add_eq_left, sq_eq_zero_iff] at h8
  rw [h3, h4 hxj, h5, h6 hxj, T'.tensorDeriv_eq_zero hx1, T.tensorDeriv_eq_zero h7,
    hx1.self_of_nhds, h7.self_of_nhds]
  simp

end MetricFrame.IsSharedCutoff

namespace LongNeck

variable {s : N → ℝ} {s₂ : N₂ → ℝ}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ} (X : LongNeck T' s T₂ s₂ T r)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace N₂] [BorelSpace N₂]
  [BoundarylessManifold I₂ N₂] [SigmaCompactSpace N₂] [T2Space N₂] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include X in
/-- The cut-off of the left half is one before the neck. -/
theorem eventuallyEq_one {x : N} (hx : s x < r / 2) :
    (fun x => PropertyP.neckLeft (s x / r - 1)) =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds hx]
    with z hz
  have h3 : s z / r < 1 / 2 := by
    rw [div_lt_iff₀ X.pos]
    linarith [show s z < r / 2 from hz]
  exact PropertyP.neckLeft_eq_one (by linarith)

variable (W) in
/-- Cutting a glued function only changes the tails. -/
theorem norm_cutF_glueF_sub_le (hF' : F'.IsIdentification F X.left)
    (hF₂ : F₂.IsIdentification F X.right) (hr : neckSlope ≤ r) (hs : Measurable s)
    (hs₂ : Measurable s₂) (w : Lp W 2 T'.volume × Lp W 2 T₂.volume) :
    ‖(X.pieces W hF' hF₂).cutF ((X.pieces W hF' hF₂).glueF w) - w‖ ≤
      17 * (‖tailLp hs (r / 2) w.1‖ + ‖tailLp hs₂ (r / 2) w.2‖) := by
  set P := X.pieces W hF' hF₂
  have hP := X.isBoundedBy_pieces (W := W) (hF' := hF') (hF'' := hF₂) hr
  set t : Lp W 2 T'.volume × Lp W 2 T₂.volume := (tailLp hs (r / 2) w.1, tailLp hs₂ (r / 2) w.2)
  have h1 : ∀ᵐ x ∂T'.volume, x ∉ {x | s x < r / 2} → (w - t).1 x = 0 := by
    filter_upwards [Lp.coeFn_sub w.1 t.1, coeFn_tailLp hs (r / 2) w.1] with x h2 h3 hx
    refine h2.trans ?_
    rw [Pi.sub_apply, h3, indicator_of_mem (by exact not_lt.1 hx), sub_self]
  have h2 : ∀ᵐ x ∂T₂.volume, x ∉ {x | s₂ x < r / 2} → (w - t).2 x = 0 := by
    filter_upwards [Lp.coeFn_sub w.2 t.2, coeFn_tailLp hs₂ (r / 2) w.2] with x h2 h3 hx
    refine h2.trans ?_
    rw [Pi.sub_apply, h3, indicator_of_mem (by exact not_lt.1 hx), sub_self]
  have h3 : P.cutF (P.glueF (w - t)) = w - t := by
    refine Prod.ext ?_ ?_
    · refine (map_add (X.isSharedCutoff.cutLp W) _ _).trans ?_
      refine (congrArg₂ (· + ·) (X.isSharedCutoff.cutLp_cutLp_symm
        (fun x hx => (X.eventuallyEq_one hx).self_of_nhds) h1)
        (X.swap.isSharedCutoff.cutLp_cutLp_symm_eq_zero X.isSharedCutoff
          (fun y => (add_comm _ _).trans (X.neckLeft_sq_add y))
          (fun x hx => (X.swap.eventuallyEq_one hx).self_of_nhds) h2)).trans (add_zero _)
    · refine (map_add (X.swap.isSharedCutoff.cutLp W) _ _).trans ?_
      refine (congrArg₂ (· + ·) (X.isSharedCutoff.cutLp_cutLp_symm_eq_zero X.swap.isSharedCutoff
        X.neckLeft_sq_add (fun x hx => (X.eventuallyEq_one hx).self_of_nhds) h1)
        (X.swap.isSharedCutoff.cutLp_cutLp_symm
          (fun x hx => (X.swap.eventuallyEq_one hx).self_of_nhds) h2)).trans (zero_add _)
  have h4 : P.cutF (P.glueF w) - w = P.cutF (P.glueF t) - t := by
    rw [map_sub, map_sub, sub_eq_iff_eq_add] at h3
    rw [h3]
    abel
  have h5 : ‖t‖ ≤ ‖t.1‖ + ‖t.2‖ :=
    (Prod.norm_def t).trans_le (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
  have h6 := hP.norm_cutF (P.glueF t)
  have h7 := hP.norm_glueF t
  rw [h4]
  exact (norm_sub_le _ _).trans (by linarith)

omit [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] in
/-- Inner products with sections which live far out. -/
theorem abs_inner_le (hs : Measurable s) {a : ℝ} (J : F'.jets) {K : F'.jets}
    (hK : K ∈ F'.supportedJets {x | s x < a}ᶜ) :
    |⟪J, K⟫| ≤ (‖tailLp hs a (F'.jetValue J)‖ + ‖tailLp hs a (F'.jetGradient J)‖) * ‖K‖ := by
  have h1 : ⟪J, K⟫ = ⟪F'.jetValue J, F'.jetValue K⟫ + ⟪F'.jetGradient J, F'.jetGradient K⟫ :=
    WithLp.prod_inner_apply J.1 K.1
  have h2 := abs_inner_le_tailLp hs a (F'.jetValue J) (g := F'.jetValue K)
    ((MetricBundle.mem_supportedJets.1 hK).mono fun x hx h => (hx (not_not.2 h)).1)
  have h3 := abs_inner_le_tailLp hs a (F'.jetGradient J) (g := F'.jetGradient K)
    ((MetricBundle.mem_supportedJets.1 hK).mono fun x hx h => (hx (not_not.2 h)).2)
  have h4 : ‖F'.jetValue K‖ ≤ ‖K‖ := WithLp.norm_fst_le _ K.1
  have h5 : ‖F'.jetGradient K‖ ≤ ‖K‖ := WithLp.norm_snd_le _ K.1
  rw [h1, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h2.trans (by gcongr)) (h3.trans (by gcongr)))

variable (hF' : F'.IsIdentification F X.left) (hF₂ : F₂.IsIdentification F X.right)

/-- Cutting glued sections only changes their tails. -/
private theorem cut_glue_sub_mem (K : F'.jets × F₂.jets) :
    ((X.pieces W hF' hF₂).cut ((X.pieces W hF' hF₂).glue K)).1 - K.1 ∈
      F'.supportedJets {x | s x < r / 2}ᶜ := by
  have h1 : ((X.pieces W hF' hF₂).cut ((X.pieces W hF' hF₂).glue K)).1 =
      X.isSharedCutoff.cutJets hF' (X.isSharedCutoff.symm.cutJets hF'.symm K.1) +
        X.isSharedCutoff.cutJets hF' (X.swap.isSharedCutoff.symm.cutJets hF₂.symm K.2) :=
    map_add (X.isSharedCutoff.cutJets hF') _ _
  rw [h1, add_sub_right_comm]
  exact add_mem (X.isSharedCutoff.cutJets_cutJets_symm_sub_mem hF'
    (fun _ => X.eventuallyEq_one) K.1) (X.isSharedCutoff.cutJets_cutJets_symm_mem hF'
      X.swap.isSharedCutoff hF₂ X.neckLeft_sq_add (fun _ => X.eventuallyEq_one) K.2)

/-- Cutting glued sections only changes their tails. -/
theorem cut_glue_sub_mem' (K : F'.jets × F₂.jets) :
    ((X.pieces W hF' hF₂).cut ((X.pieces W hF' hF₂).glue K)).2 - K.2 ∈
      F₂.supportedJets {x | s₂ x < r / 2}ᶜ := by
  have h1 : ((X.pieces W hF' hF₂).cut ((X.pieces W hF' hF₂).glue K)).2 =
      X.swap.isSharedCutoff.cutJets hF₂ (X.isSharedCutoff.symm.cutJets hF'.symm K.1) +
        X.swap.isSharedCutoff.cutJets hF₂ (X.swap.isSharedCutoff.symm.cutJets hF₂.symm K.2) :=
    map_add (X.swap.isSharedCutoff.cutJets hF₂) _ _
  rw [h1, add_sub_assoc]
  exact add_mem (X.swap.isSharedCutoff.cutJets_cutJets_symm_mem hF₂ X.isSharedCutoff hF'
    (fun y => (add_comm _ _).trans (X.neckLeft_sq_add y)) (fun _ => X.swap.eventuallyEq_one) K.1)
      (X.swap.isSharedCutoff.cutJets_cutJets_symm_sub_mem hF₂
        (fun _ => X.swap.eventuallyEq_one) K.2)

/-- If the second half of a section is taken away, nothing is left behind the neck. -/
theorem jetValue_sub_glue_cut_snd (J : F.jets) : ∀ᵐ y ∂T.volume, r / 2 ≤ X.time y →
    F.jetValue (J - (X.pieces W hF' hF₂).glue (0, ((X.pieces W hF' hF₂).cut J).2)) y = 0 := by
  have h : F₂.IsIdentification F X.swap.left := hF₂
  have h1 : (X.pieces W hF' hF₂).glue (0, ((X.pieces W hF' hF₂).cut J).2) =
      X.isSharedCutoff.symm.cutJets hF'.symm 0 +
        X.swap.isSharedCutoff.symm.cutJets h.symm (X.swap.isSharedCutoff.cutJets h J) := rfl
  rw [h1, map_zero, zero_add, map_sub, MetricFrame.IsSharedCutoff.jetValue_cutJets,
    MetricFrame.IsSharedCutoff.jetValue_cutJets]
  filter_upwards [Lp.coeFn_sub (F.jetValue J) (X.swap.isSharedCutoff.symm.cutLp V
      (X.swap.isSharedCutoff.cutLp V (F.jetValue J))),
    X.swap.isSharedCutoff.coeFn_cutLp_symm_cutLp (F.jetValue J)] with y h2 h3 hy
  have h4 : PropertyP.neckLeft (X.swap.time y / r) = 1 :=
    PropertyP.neckLeft_eq_one <| (div_le_iff₀ X.pos).2 <| by
      rw [swap_time]
      linarith
  rw [h2, Pi.sub_apply, h3, h4, one_pow, one_smul, sub_self]

/-- A linear form on pairs of sections only sees the change of their tails. -/
private theorem abs_comp_sub_le (hr : neckSlope ≤ r) (hs : Measurable s) (hs₂ : Measurable s₂)
    {J : F'.jets} {J₂ : F₂.jets} {φ : F'.jets × F₂.jets →L[ℝ] ℝ}
    (hφ : ∀ K, φ K = ⟪J, K.1⟫ + ⟪J₂, K.2⟫) (K : F'.jets × F₂.jets) :
    |φ ((X.pieces W hF' hF₂).cut ((X.pieces W hF' hF₂).glue K)) - φ K| ≤
      17 * (‖tailLp hs (r / 2) (F'.jetValue J)‖ + ‖tailLp hs (r / 2) (F'.jetGradient J)‖ +
        (‖tailLp hs₂ (r / 2) (F₂.jetValue J₂)‖ + ‖tailLp hs₂ (r / 2) (F₂.jetGradient J₂)‖)) *
          ‖K‖ := by
  have hP := X.isBoundedBy_pieces (W := W) (hF' := hF') (hF'' := hF₂) hr
  have h2 := X.cut_glue_sub_mem (W := W) hF' hF₂ K
  have h3 := X.cut_glue_sub_mem' (W := W) hF' hF₂ K
  have h4 := (hP.norm_cut ((X.pieces W hF' hF₂).glue K)).trans
    (mul_le_mul_of_nonneg_left (hP.norm_glue K) (by norm_num))
  rw [← map_sub, hφ]
  generalize (X.pieces W hF' hF₂).cut ((X.pieces W hF' hF₂).glue K) = G at h2 h3 h4 ⊢
  have h7 : ‖G - K‖ ≤ 17 * ‖K‖ := (norm_sub_le _ _).trans (by linarith)
  have h5 := (abs_inner_le hs J h2).trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le (G - K)).trans h7) (by positivity))
  have h6 := (abs_inner_le hs₂ J₂ h3).trans (mul_le_mul_of_nonneg_left
    ((norm_snd_le (G - K)).trans h7) (by positivity))
  exact (abs_add_le _ _).trans ((add_le_add h5 h6).trans_eq (by ring))

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V} {r : ι → ℝ}

omit [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] [BoundarylessManifold I₂ N₂]
  [SigmaCompactSpace N₂] [T2Space N₂] in
/-- Linear forms on pairs of sections are inner products. -/
private theorem exists_inner (φ : F'.jets × F₂.jets →L[ℝ] ℝ) :
    ∃ (J : F'.jets) (J₂ : F₂.jets), ∀ K, φ K = ⟪J, K.1⟫ + ⟪J₂, K.2⟫ := by
  refine ⟨(InnerProductSpace.toDual ℝ F'.jets).symm (φ ∘L .inl ℝ _ _),
    (InnerProductSpace.toDual ℝ F₂.jets).symm (φ ∘L .inr ℝ _ _), fun K => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  refine (congrArg φ ?_).trans (map_add φ (K.1, 0) (0, K.2))
  rw [Prod.mk_add_mk, add_zero, zero_add]

variable (W) in
/-- **The places of the cuts move away** as the necks grow. -/
theorem isExhausting_pieces (X : ∀ i, LongNeck T' s T₂ s₂ (T i) (r i)) (hr : Tendsto r l atTop)
    (hs : Measurable s) (hs₂ : Measurable s₂)
    (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
    (hF₂ : ∀ i, F₂.IsIdentification (F i) (X i).right) :
    IsExhausting l fun i => (X i).pieces W (hF' i) (hF₂ i) := by
  have hr1 := hr.eventually_ge_atTop neckSlope
  have hr2 : Tendsto (fun i => r i / 2) l atTop := hr.atTop_div_const two_pos
  refine ⟨⟨4, hr1.mono fun i hi => (X i).isBoundedBy_pieces hi⟩, fun w => ?_, fun φ => ?_⟩
  · have h1 := (((tendsto_tailLp hs w.1).comp hr2).add
      ((tendsto_tailLp hs₂ w.2).comp hr2)).const_mul 17
    rw [add_zero, mul_zero] at h1
    exact tendsto_of_norm_sub_le (hr1.mono fun i hi =>
      (X i).norm_cutF_glueF_sub_le W (hF' i) (hF₂ i) hi hs hs₂ w) h1
  · obtain ⟨J, J₂, hφ⟩ := exists_inner φ
    have h1 := ((((tendsto_tailLp hs (F'.jetValue J)).comp hr2).add
      ((tendsto_tailLp hs (F'.jetGradient J)).comp hr2)).add
        (((tendsto_tailLp hs₂ (F₂.jetValue J₂)).comp hr2).add
          ((tendsto_tailLp hs₂ (F₂.jetGradient J₂)).comp hr2))).const_mul 17
    rw [add_zero, add_zero, mul_zero] at h1
    exact tendsto_of_le (fun i => by positivity) (hr1.mono fun i hi =>
      (X i).abs_comp_sub_le (hF' i) (hF₂ i) hi hs hs₂ hφ) h1

end LongNeck

end FurtherProofs.InstantonKnot
