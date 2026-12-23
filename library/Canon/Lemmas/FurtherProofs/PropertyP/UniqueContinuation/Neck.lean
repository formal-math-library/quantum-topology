/-
Unique continuation through necks of framed manifolds for operators with terms on the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckWeight

/-!
# Unique continuation through necks

A neck of a framed manifold is an open set which is a product with compact slices and a translation
invariant frame.  A jet in the kernel of an operator of Dirac type whose part of order zero is only
a bounded operator on the slices, not a local one, vanishes on the neck if it vanishes on some
slices.

## Main definitions

* `FurtherProofs.PropertyP.IsNeck he t N T`: the set `N` is a neck with the time `t` in `T`.
* `FurtherProofs.PropertyP.IsTimeBounded t N γ J C`: multiplied by functions of `t`, the principal
  part of the jet `J` is bounded by its value.

## Main results

* `FurtherProofs.PropertyP.isTimeBounded_of_commute`: this holds for operators which commute with
  functions of the time.
* `FurtherProofs.PropertyP.IsNeck.ae_eq_zero`: unique continuation.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- Functions which agree near a point have the same derivatives there. -/
theorem frameDeriv_eq_of_eventuallyEq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : M → V} {x : M} (h : f =ᶠ[𝓝 x] g) (i : ι) : frameDeriv e i f x = frameDeriv e i g x := by
  unfold frameDeriv
  rw [h.mfderiv_eq]
  rfl

variable [IsManifold I ∞ M] [Fintype ι]

/-- The open set `N` is a product with compact slices and a translation invariant frame, with the
time `t` in the open interval `T`. -/
structure IsNeck (he : IsLocalFrameOn I E ∞ e univ) (t : M → ℝ) (N : Set M) (T : Set ℝ) :
    Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) ∞ t N
  sum_sq (x : M) : x ∈ N → ∑ i, frameDeriv e i t x ^ 2 = 1
  frameDeriv_frameDeriv (x : M) (i k : ι) : x ∈ N →
    frameDeriv e i (frameDeriv e k t) x = ∑ j, frameDeriv e j t x * structureFunction he j i k x
  isOpen_times : IsOpen T
  ordConnected : T.OrdConnected
  mapsTo : MapsTo t N T
  isCompact_inter (K : Set ℝ) : IsCompact K → K ⊆ T → IsCompact (N ∩ t ⁻¹' K)

variable {he : IsLocalFrameOn I E ∞ e univ} {t : M → ℝ} {N : Set M} {T : Set ℝ}

section TimeBounded

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {J : ↥(frameSobolevJets V he)} {C : ℝ}

/-- On the set `N` the principal part of `J`, multiplied by any function of `t`, is bounded by the
value multiplied by the same function. -/
def IsTimeBounded (t : M → ℝ) (N : Set M) (γ : ι → V →L[ℝ] W) (J : ↥(frameSobolevJets V he))
    (C : ℝ) : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : IsBoundedCutoff e (N.indicator fun x => χ (t x))),
    ‖lpSmul W hχ (diracOperator he γ 0 J)‖ ≤ C * ‖lpSmul V hχ (jetValue he V J)‖

/-- The condition for the opposite time. -/
theorem IsTimeBounded.neg (hJ : IsTimeBounded t N γ J C) : IsTimeBounded (-t) N γ J C :=
  fun χ hχ => hJ (fun s => χ (-s)) hχ

/-- The condition holds for a jet in the kernel of an operator whose part of order zero commutes
with the functions of `t`. -/
theorem isTimeBounded_of_commute {B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)}
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ N → diracOperator he γ B J x = 0)
    (hB : ∀ (χ : ℝ → ℝ) (hχ : IsBoundedCutoff e (N.indicator fun x => χ (t x))),
      B (lpSmul V hχ (jetValue he V J)) = lpSmul W hχ (B (jetValue he V J))) :
    IsTimeBounded t N γ J ‖B‖ := fun χ hχ => by
  have h1 : lpSmul W hχ (diracOperator he γ 0 J) = -B (lpSmul V hχ (jetValue he V J)) := by
    rw [hB, ← map_neg]
    refine Lp.ext ?_
    have h2 := diracOperator_eq_add (γ := γ) (B := B) J
    filter_upwards [hJ, coeFn_lpSmul hχ (diracOperator he γ 0 J),
      coeFn_lpSmul hχ (-B (jetValue he V J)), Lp.coeFn_neg (B (jetValue he V J)),
      Lp.coeFn_add (diracOperator he γ 0 J) (B (jetValue he V J))] with x h3 h4 h5 h6 h7
    rw [h4, h5, h6, Pi.neg_apply]
    by_cases hx : x ∈ N
    · have h8 := h3 hx
      rw [h2, h7, Pi.add_apply] at h8
      rw [eq_neg_of_add_eq_zero_left h8]
    · simp [indicator_of_notMem hx]
  rw [h1, norm_neg]
  exact B.le_opNorm _

end TimeBounded

namespace IsNeck

/-- The neck with the opposite time. -/
theorem neg (h : IsNeck he t N T) : IsNeck he (-t) N (-T) := by
  have h1 : ∀ (f : M → ℝ) (i : ι), frameDeriv e i (-f) = -frameDeriv e i f := fun f i =>
    funext fun x => congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) mfderiv_neg
  refine ⟨h.isOpen, h.contMDiffOn.neg, fun x hx => ?_, fun x i k hx => ?_, h.isOpen_times.neg,
    ⟨fun a ha b hb c hc => h.ordConnected.out hb ha ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩⟩,
    fun x hx => ?_, fun K hK hKT => ?_⟩
  · simp only [h1, Pi.neg_apply, neg_sq, h.sum_sq x hx]
  · simp only [h1, Pi.neg_apply, h.frameDeriv_frameDeriv x i k hx, neg_mul,
      Finset.sum_neg_distrib]
  · simpa using h.mapsTo hx
  · have h2 := h.isCompact_inter (-K) hK.neg fun x hx => by simpa using hKT hx
    exact h2

/-- The symbol at the differential of a function of the time. -/
theorem norm_sum_indicator_comp [DecidableEq ι] {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : ι → V →L[ℝ] W}
    (h : IsNeck he t N T) (hγ : IsDiracSymbol γ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {x : M} (hx : x ∈ N) (v : V) :
    ‖∑ i, frameDeriv e i (N.indicator fun x => χ (t x)) x • γ i v‖ = |deriv χ (t x)| * ‖v‖ := by
  have h1 : ∀ i, frameDeriv e i (N.indicator fun x => χ (t x)) x =
      deriv χ (t x) * frameDeriv e i t x := fun i => by
    rw [frameDeriv_eq_of_eventuallyEq (g := fun x => χ (t x)) (by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy _) i]
    exact frameDeriv_comp_real (hχ.differentiable (by simp) _)
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) i
  have h2 := hγ.norm_sum_smul_sq (fun i => deriv χ (t x) * frameDeriv e i t x) v
  have h3 : ∑ i, (deriv χ (t x) * frameDeriv e i t x) ^ 2 = deriv χ (t x) ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, h.sum_sq x hx, mul_one]
  rw [h3, ← sq_abs (deriv χ (t x)), ← mul_pow] at h2
  simp only [h1]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

variable [T2Space M]

/-- The function `χ` of the time, extended by zero. -/
theorem indicator_comp (h : IsNeck he t N T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχT : tsupport χ ⊆ T) :
    ContMDiff I 𝓘(ℝ) ∞ (N.indicator fun x => χ (t x)) ∧
      HasCompactSupport (N.indicator fun x => χ (t x)) ∧
      tsupport (N.indicator fun x => χ (t x)) ⊆ N ∩ t ⁻¹' tsupport χ := by
  have hK := h.isCompact_inter _ hχc hχT
  have h0 : ∀ x ∉ N ∩ t ⁻¹' tsupport χ, N.indicator (fun x => χ (t x)) x = 0 := fun x hx => by
    by_cases hxN : x ∈ N
    · rw [indicator_of_mem hxN]
      exact image_eq_zero_of_notMem_tsupport fun h' => hx ⟨hxN, h'⟩
    · exact indicator_of_notMem hxN _
  refine ⟨fun x => ?_, HasCompactSupport.intro hK h0,
    closure_minimal (fun x hx => by_contra fun hx' => hx (h0 x hx')) hK.isClosed⟩
  by_cases hxN : x ∈ N
  · refine ((hχ.contMDiff.contMDiffAt (x := t x)).comp x
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hxN))).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hxN] with y hy using indicator_of_mem hy _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => hxN h'.1] with y hy using h0 y hy

/-- Over a compact set of times the time is the restriction of a function on the manifold. -/
theorem exists_isNeckTime (h : IsNeck he t N T) {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ T) :
    ∃ s : M → ℝ, IsNeckTime he s (N ∩ t ⁻¹' interior K) ∧ EqOn s t (N ∩ t ⁻¹' interior K) := by
  obtain ⟨L, hL, hKL, hLT⟩ := exists_compact_between hK h.isOpen_times hKT
  obtain ⟨η, hη1, hη0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  set ψ : ℝ → ℝ := fun r => η r * r
  have hψ : ContDiff ℝ ∞ ψ := (contMDiff_iff_contDiff.1 η.contMDiff).mul contDiff_id
  have hψ0 : ∀ r ∉ L, ψ r = 0 := fun r hr => by simp [ψ, hη0 r hr]
  have hψL : tsupport ψ ⊆ L :=
    closure_minimal (fun r hr => by_contra fun hr' => hr (hψ0 r hr')) hL.isClosed
  have h1 := (h.indicator_comp hψ (HasCompactSupport.intro hL hψ0) (hψL.trans hLT)).1
  set s : M → ℝ := N.indicator fun x => ψ (t x)
  have hO : IsOpen (N ∩ t ⁻¹' interior K) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen isOpen_interior
  have hst : EqOn s t (N ∩ t ⁻¹' interior K) := fun x hx => by
    have h2 : η (t x) = 1 :=
      (hη1.filter_mono (nhds_le_nhdsSet (interior_subset hx.2))).self_of_nhds
    simp [s, indicator_of_mem hx.1, ψ, h2]
  have hd : ∀ i, EqOn (frameDeriv e i s) (frameDeriv e i t) (N ∩ t ⁻¹' interior K) :=
    fun i x hx => frameDeriv_eq_of_eventuallyEq (hst.eventuallyEq_of_mem (hO.mem_nhds hx)) i
  refine ⟨s, ⟨h1, hO, fun x hx => ?_, fun x i k hx => ?_⟩, hst⟩
  · simp only [hd _ hx, h.sum_sq x hx.1]
  · rw [frameDeriv_eq_of_eventuallyEq ((hd k).eventuallyEq_of_mem (hO.mem_nhds hx)) i,
      h.frameDeriv_frameDeriv x i k hx.1]
    simp only [hd _ hx]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {J : ↥(frameSobolevJets V he)} {C : ℝ}

/-- Unique continuation in the direction of the time. -/
theorem ae_eq_zero_of_Icc (h : IsNeck he t N T) (hγ : IsDiracSymbol γ)
    (hJ : IsTimeBounded t N γ J C) {a₀ a b b₀ : ℝ} (ha : a₀ < a) (hb : b < b₀)
    (hT : Icc a₀ b₀ ⊆ T)
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ N → t x ∈ Ioo a₀ a → (J.1 x).1 = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ N → t x ∈ Icc a b → (J.1 x).1 = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain hab | hab := lt_or_ge b a
  · exact ae_of_all _ fun x _ hx => absurd (hx.1.trans hx.2) hab.not_ge
  -- the cut-off in the time
  obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ)
    (n := (⊤ : ℕ∞)) (isClosed_Icc (a := a) (b := b))
    (t := Icc ((a₀ + a) / 2) ((b + b₀) / 2)) (by
      rw [interior_Icc]
      exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hθs : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1 θ.contMDiff
  have hθt : tsupport θ ⊆ Icc ((a₀ + a) / 2) ((b + b₀) / 2) :=
    closure_minimal (fun s hs => by_contra fun hs' => hs (hθ0 s hs')) isClosed_Icc
  have hI : Icc ((a₀ + a) / 2) ((b + b₀) / 2) ⊆ Ioo a₀ b₀ :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hθc : HasCompactSupport θ := HasCompactSupport.intro isCompact_Icc hθ0
  have hIT : Icc ((a₀ + a) / 2) ((b + b₀) / 2) ⊆ T := (hI.trans Ioo_subset_Icc_self).trans hT
  obtain ⟨D, hD⟩ := hθc.deriv.exists_bound_of_continuous (hθs.continuous_deriv (by simp))
  obtain ⟨hκs, hκc, hκt⟩ := h.indicator_comp hθs hθc (hθt.trans hIT)
  set κ : M → ℝ := N.indicator fun x => θ (t x)
  have hκ : IsBoundedCutoff e κ := isBoundedCutoff_of_hasCompactSupport he hκs hκc
  -- the time near the support of the cut-off
  obtain ⟨s, hs, hst⟩ := h.exists_isNeckTime (isCompact_Icc (a := a₀) (b := b₀)) hT
  rw [interior_Icc] at hs hst
  have hK : IsCompact (N ∩ t ⁻¹' Icc ((a₀ + a) / 2) ((b + b₀) / 2)) :=
    h.isCompact_inter _ isCompact_Icc hIT
  obtain ⟨c, hc⟩ := hs.exists_forall_weight_le (he := he) hγ hK (inter_subset_inter_right N
    (preimage_mono hI))
  have hJκ := jetSmul_mem_supportedJets (he := he) (V := V) hκ (S := N ∩ t ⁻¹' Icc ((a₀ + a) / 2)
    ((b + b₀) / 2)) (fun x hx => notMem_tsupport_iff_eventuallyEq.1 fun hx' =>
      hx (inter_subset_inter_right N (preimage_mono hθt) (hκt hx'))) J
  have hR : ∀ l : ℝ, 0 ≤ l → ∀ x, (x ∈ N → t x ∈ Ioo a₀ a → (J.1 x).1 = 0) →
      ‖neckWeight l b₀ (s x) • ∑ i, frameDeriv e i κ x • γ i (J.1 x).1‖ ≤
        neckWeight l b₀ b * D * ‖(J.1 x).1‖ := fun l hl x h6 => by
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hp : 0 ≤ neckWeight l b₀ b * D * ‖(J.1 x).1‖ :=
      mul_nonneg (mul_nonneg (neckWeight_pos _ _ _).le hD0) (norm_nonneg _)
    by_cases hx : x ∈ N
    · have h7 := h.norm_sum_indicator_comp hγ hθs hx (J.1 x).1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (neckWeight_pos _ _ _), h7, ← mul_assoc]
      by_cases h8 : deriv θ (t x) = 0
      · simpa [h8] using hp
      by_cases h9 : t x ∈ Ioo a₀ a
      · simp [h6 hx h9]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hD _) (abs_nonneg _)
        (neckWeight_pos _ _ _).le) (norm_nonneg _)
      have h10 : t x ∈ Ioo a₀ b₀ := by_contra fun h' => h8 (by
        rw [((notMem_tsupport_iff_eventuallyEq.1 fun h'' => h' (hI (hθt h''))).deriv_eq)]
        simp)
      have h11 : t x ∉ Icc a b := fun h' => h8 (by
        have h'' : θ =ᶠ[𝓝 (t x)] fun _ => 1 := hθ1.filter_mono (nhds_le_nhdsSet h')
        rw [h''.deriv_eq]
        simp)
      have h12 : b < t x := not_le.1 fun h' => h11 ⟨not_lt.1 fun h'' => h9 ⟨h10.1, h''⟩, h'⟩
      rw [hst ⟨hx, h10⟩]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith [h10.2]
    · rw [Finset.sum_eq_zero fun i _ => ?_]
      · simpa using hp
      · rw [frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hx (hκt h').1, zero_smul]
  have i2 : Integrable (fun x => ‖(J.1 x).1‖ ^ 2) (frameVolume e) :=
    ((Lp.memLp (jetValue he V J)).ae_eq (coeFn_jetValue he J)).norm.integrable_sq
  have hm : MeasurableSet (N ∩ t ⁻¹' Icc a b) :=
    (h.isCompact_inter _ isCompact_Icc ((Icc_subset_Icc ha.le hb.le).trans hT)).measurableSet
  set A : ℝ := ∫ x in N ∩ t ⁻¹' Icc a b, ‖(J.1 x).1‖ ^ 2 ∂frameVolume e
  have key : ∀ l : ℝ, 0 ≤ l → c + 2 * C ^ 2 ≤ l →
      (l - (c + 2 * C ^ 2)) * A ≤ 2 * (D ^ 2 * ‖jetValue he V J‖ ^ 2) := fun l hl hlc => by
    have hχs : ContDiff ℝ ∞ fun r => neckWeight l b₀ r * θ r := (contDiff_neckWeight l b₀).mul hθs
    have hχc : HasCompactSupport fun r => neckWeight l b₀ r * θ r := hθc.mul_left
    have hχt : tsupport (fun r => neckWeight l b₀ r * θ r) ⊆ T :=
      (tsupport_mul_subset_right.trans hθt).trans hIT
    obtain ⟨hs1, hc1, -⟩ := h.indicator_comp hχs hχc hχt
    have hχ := isBoundedCutoff_of_hasCompactSupport he hs1 hc1
    have h1 := hc _ hJκ l b₀
    have h2 := hJ (fun r => neckWeight l b₀ r * θ r) hχ
    have e0 : ∀ x, neckWeight l b₀ (s x) * κ x =
        N.indicator (fun x => neckWeight l b₀ (t x) * θ (t x)) x := fun x => by
      by_cases hx : x ∈ N
      · simp only [κ, indicator_of_mem hx]
        by_cases hx' : t x ∈ Ioo a₀ b₀
        · rw [hst ⟨hx, hx'⟩]
        · rw [hθ0 _ fun h' => hx' (hI h'), mul_zero, mul_zero]
      · simp [κ, indicator_of_notMem hx]
    have e1 : ∫ x, ‖neckWeight l b₀ (s x) • ((jetSmul he hκ J).1 x).1‖ ^ 2 ∂frameVolume e =
        ‖lpSmul V hχ (jetValue he V J)‖ ^ 2 := by
      refine (norm_sq_eq_integral ?_).symm
      filter_upwards [coeFn_lpSmul hχ (jetValue he V J), coeFn_jetValue he J,
        coeFn_jetSmul he hκ J] with x h3 h4 h5
      rw [h3, h4, h5, smul_smul, e0]
    have i1 := (Lp.memLp (lpSmul W hχ (diracOperator he γ 0 J))).norm.integrable_sq
    have e2 : ∫ x, ‖neckWeight l b₀ (s x) • ∑ i, γ i (((jetSmul he hκ J).1 x).2 i)‖ ^ 2
        ∂frameVolume e ≤ 2 * ‖lpSmul W hχ (diracOperator he γ 0 J)‖ ^ 2 +
          2 * ((neckWeight l b₀ b * D) ^ 2 * ‖jetValue he V J‖ ^ 2) := by
      rw [norm_sq_eq_integral (ae_eq_refl (lpSmul W hχ (diracOperator he γ 0 J))),
        norm_sq_eq_integral (coeFn_jetValue he J), ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (i1.const_mul 2) ((i2.const_mul _).const_mul 2)]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        ((i1.const_mul 2).add ((i2.const_mul _).const_mul 2)) ?_
      filter_upwards [coeFn_lpSmul hχ (diracOperator he γ 0 J),
        coeFn_diracOperator_zero (γ := γ) J, coeFn_jetSmul he hκ J, h0] with x h3 h4 h5 h6
      have h7 : neckWeight l b₀ (s x) • ∑ i, γ i (((jetSmul he hκ J).1 x).2 i) =
          lpSmul W hχ (diracOperator he γ 0 J) x +
            neckWeight l b₀ (s x) • ∑ i, frameDeriv e i κ x • γ i (J.1 x).1 := by
        rw [h3, h4, h5, ← e0, ← smul_smul, ← smul_add]
        refine congrArg _ ?_
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_smul, map_smul]
      have h8 := hR l hl x h6
      have h9 := norm_add_le (lpSmul W hχ (diracOperator he γ 0 J) x)
        (neckWeight l b₀ (s x) • ∑ i, frameDeriv e i κ x • γ i (J.1 x).1)
      rw [← h7] at h9
      have h10 := pow_le_pow_left₀ (norm_nonneg _) (h9.trans (add_le_add le_rfl h8)) 2
      refine h10.trans ?_
      rw [← mul_pow]
      linarith [sq_nonneg (‖lpSmul W hχ (diracOperator he γ 0 J) x‖ -
        neckWeight l b₀ b * D * ‖(J.1 x).1‖)]
    have e3 : neckWeight l b₀ b ^ 2 * A ≤ ‖lpSmul V hχ (jetValue he V J)‖ ^ 2 := by
      have i3 := (Lp.memLp (lpSmul V hχ (jetValue he V J))).norm.integrable_sq
      rw [norm_sq_eq_integral (ae_eq_refl (lpSmul V hχ (jetValue he V J))), ← integral_const_mul]
      refine le_trans (setIntegral_mono_on_ae (i2.const_mul _).integrableOn i3.integrableOn hm ?_)
        (setIntegral_le_integral i3 (ae_of_all _ fun x => sq_nonneg _))
      filter_upwards [coeFn_lpSmul hχ (jetValue he V J), coeFn_jetValue he J] with x h3 h4 hx
      rw [h3, h4, indicator_of_mem hx.1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (neckWeight_pos _ _ _).le ?_ 2)
        (sq_nonneg _)
      have h5 : θ (t x) = 1 := (hθ1.filter_mono (nhds_le_nhdsSet
        (show t x ∈ Icc a b from hx.2))).self_of_nhds
      rw [h5, mul_one]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith [hx.2.1, hx.2.2]
    rw [e1] at h1
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 0 < neckWeight l b₀ b ^ 2 := pow_pos (neckWeight_pos _ _ _) 2
    have h5 := mul_le_mul_of_nonneg_left e3 (sub_nonneg.2 hlc)
    refine le_of_mul_le_mul_left ?_ h4
    rw [mul_pow] at h3 e2
    linarith
  have hA : A = 0 := by
    refine le_antisymm (not_lt.1 fun hA => ?_) (setIntegral_nonneg hm fun x _ => sq_nonneg _)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (D ^ 2 * ‖jetValue he V J‖ ^ 2) / A)
    have h1 := key (|c + 2 * C ^ 2| + n) (by positivity)
      ((le_abs_self _).trans (le_add_of_nonneg_right n.cast_nonneg))
    rw [div_lt_iff₀ hA] at hn
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self (c + 2 * C ^ 2))) hA.le]
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    i2.integrableOn).1 hA
  filter_upwards [(ae_restrict_iff' hm).1 h1] with x hx hxN hxt
  simpa using hx ⟨hxN, hxt⟩

/-- Unique continuation to later times. -/
theorem ae_eq_zero_of_le (h : IsNeck he t N T) (hγ : IsDiracSymbol γ)
    (hJ : IsTimeBounded t N γ J C) {a₀ a : ℝ} (ha : a₀ < a) (ha₀ : a₀ ∈ T)
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ N → t x ∈ Ioo a₀ a → (J.1 x).1 = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ N → a₀ < t x → (J.1 x).1 = 0 := by
  have h1 : ∀ q : ℚ, (q : ℝ) ∈ T →
      ∀ᵐ x ∂frameVolume e, x ∈ N → t x ∈ Icc a q → (J.1 x).1 = 0 := fun q hq => by
    obtain ⟨r, hr, hqr⟩ := Metric.isOpen_iff.1 h.isOpen_times q hq
    have hq' : (q : ℝ) + r / 2 ∈ T := hqr (by simp [abs_of_pos hr]; linarith)
    exact h.ae_eq_zero_of_Icc hγ hJ ha (lt_add_of_pos_right _ (half_pos hr))
      (h.ordConnected.out ha₀ hq') h0
  filter_upwards [h0, ae_all_iff.2 fun q => ae_all_iff.2 (h1 q)] with x h2 h3 hx hxa
  by_cases hxa' : t x < a
  · exact h2 hx ⟨hxa, hxa'⟩
  obtain ⟨r, hr, hqr⟩ := Metric.isOpen_iff.1 h.isOpen_times _ (h.mapsTo hx)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (t x) hr)
  refine h3 q (hqr ?_) hx ⟨not_lt.1 hxa', hq1.le⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]
  linarith

/-- **Unique continuation through a neck.** -/
theorem ae_eq_zero (h : IsNeck he t N T) (hγ : IsDiracSymbol γ) (hJ : IsTimeBounded t N γ J C)
    {O : Set ℝ} (hO : IsOpen O) (hTO : (T ∩ O).Nonempty)
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ N → t x ∈ O → (J.1 x).1 = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ N → (J.1 x).1 = 0 := by
  obtain ⟨a, ha⟩ := hTO
  obtain ⟨r, hr, har⟩ := Metric.isOpen_iff.1 (h.isOpen_times.inter hO) a ha
  have hb : ∀ s, |s - a| < r → s ∈ T ∩ O := fun s hs => har (by
    rwa [Metric.mem_ball, Real.dist_eq])
  have h1 := h.ae_eq_zero_of_le hγ hJ (a₀ := a - r / 2) (a := a) (by linarith)
    (hb _ (by rw [abs_lt]; constructor <;> linarith)).1 (by
      filter_upwards [h0] with x hx hxN hxt
      exact hx hxN (hb _ (by rw [abs_lt]; constructor <;> linarith [hxt.1, hxt.2])).2)
  have h2 := h.neg.ae_eq_zero_of_le hγ hJ.neg (a₀ := -(a + r / 2)) (a := -a) (by linarith)
    (by simpa using (hb (a + r / 2) (by rw [abs_lt]; constructor <;> linarith)).1) (by
      filter_upwards [h0] with x hx hxN hxt
      simp only [Pi.neg_apply, mem_Ioo] at hxt
      exact hx hxN (hb _ (by rw [abs_lt]; constructor <;> linarith [hxt.1, hxt.2])).2)
  filter_upwards [h1, h2] with x h1 h2 hx
  obtain hxa | hxa := lt_or_ge (a - r / 2) (t x)
  · exact h1 hx hxa
  · exact h2 hx (by simp only [Pi.neg_apply]; linarith)

end IsNeck

end FurtherProofs.PropertyP
