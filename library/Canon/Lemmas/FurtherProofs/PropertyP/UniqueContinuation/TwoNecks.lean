/-
Two products with compact slices on one framed manifold.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantCommutator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Neck
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Necks in another frame

Let an open part of a manifold be a product with compact slices, whose time `τ` is invariant for two
frames.  Inside, each other product with compact slices, which is invariant for one of these frames,
has the time `τ` up to the sign and a constant: where the angle between both times is constant, the
time `τ` has a maximum on a compact slice, and there the gradients are parallel.  Hence it is
invariant for the other frame too.

## Main result

* `FurtherProofs.PropertyP.IsNeck.change_frame`: necks in another frame.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x} {t τ : M → ℝ} {x : M}

/-- **Lagrange multipliers** on a manifold. -/
private theorem exists_multipliers [CompleteSpace E] [I.Boundaryless]
    (ht : ContMDiffAt I 𝓘(ℝ) ∞ t x) (hτ : ContMDiffAt I 𝓘(ℝ) ∞ τ x)
    (h : ∀ᶠ y in 𝓝 x, t y = t x → τ y ≤ τ x) : ∃ a b : ℝ, (a, b) ≠ 0 ∧
      ∀ i, a * frameDeriv e i t x + b * frameDeriv e i τ x = 0 := by
  have h0 : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h1 : ∀ {g : M → ℝ}, ContMDiffAt I 𝓘(ℝ) ∞ g x → ∃ g' : StrongDual ℝ E, HasStrictFDerivAt
      (g ∘ (extChartAt I x).symm) g' (extChartAt I x x) ∧
        ∀ i, frameDeriv e i g x = g' (e i x) := fun {g} hg => by
    have h2 := (contMDiffAt_iff.1 hg).2
    rw [I.range_eq_univ, contDiffWithinAt_univ] at h2
    refine ⟨_, h2.hasStrictFDerivAt (by simp), fun i => ?_⟩
    simp only [frameDeriv, mfderiv, hg.mdifferentiableAt (by simp), I.range_eq_univ,
      fderivWithin_univ]
    rfl
  obtain ⟨t', ht', h2⟩ := h1 ht
  obtain ⟨τ', hτ', h3⟩ := h1 hτ
  have h4 := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [h0] at h4
  have h5 : IsLocalMaxOn (τ ∘ (extChartAt I x).symm) {y | (t ∘ (extChartAt I x).symm) y =
      (t ∘ (extChartAt I x).symm) (extChartAt I x x)} (extChartAt I x x) := by
    filter_upwards [nhdsWithin_le_nhds (h4.eventually h), self_mem_nhdsWithin] with y hy hy'
    have h6 : t ((extChartAt I x).symm y) = t ((extChartAt I x).symm (extChartAt I x x)) := hy'
    rw [h0] at h6
    exact (hy h6).trans_eq (congrArg τ h0).symm
  obtain ⟨a, b, hab, h6⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (.inr h5)
    ht' hτ'
  refine ⟨a, b, hab, fun i => ?_⟩
  rw [h2, h3]
  exact DFunLike.congr_fun h6 (e i x)

variable [IsManifold I ∞ M] [Fintype ι] {he : IsLocalFrameOn I E ∞ e univ} {Z Z' : Set M}
  {T T' : Set ℝ}

/-- The derivatives of the time are smooth. -/
private theorem IsNeck.contMDiffAt (h : IsNeck he t Z T) (hx : x ∈ Z) (i : ι) :
    ContMDiffAt I 𝓘(ℝ) ∞ (frameDeriv e i t) x :=
  InstantonKnot.contMDiffAt_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).contMDiffAt
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx))

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The derivatives of the angle between the gradients of two times. -/
private theorem IsNeck.sum_add (h : IsNeck he t Z T) (h' : IsNeck he τ Z' T') (hx : x ∈ Z)
    (hx' : x ∈ Z') (i : ι) : ∑ k, frameDeriv e k τ x * frameDeriv e i (frameDeriv e k t) x +
        ∑ k, frameDeriv e k t x * frameDeriv e i (frameDeriv e k τ) x =
      ∑ k, frameDeriv e k τ x * frameDeriv e k (frameDeriv e i t) x := by
  have h1 := fun k => InstantonKnot.frameDeriv_frameDeriv_sub_of_contMDiffAt he
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)) i k
  have h2 : ∑ k, frameDeriv e k t x * frameDeriv e i (frameDeriv e k τ) x = -∑ k,
      frameDeriv e k τ x * ∑ j, structureFunction he i k j x • frameDeriv e j t x := by
    simp only [h'.frameDeriv_frameDeriv x i _ hx', Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [structureFunction_neg he i j, smul_eq_mul]
    ring
  simp only [h2, ← h1, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The angle between the gradients of two times is locally constant. -/
private theorem IsNeck.eventually_sum_eq (h : IsNeck he t Z T) (h' : IsNeck he τ Z' T')
    (hZ : Z ⊆ Z') (hx : x ∈ Z) : ∀ᶠ y in 𝓝 x, ∑ k, frameDeriv e k t y * frameDeriv e k τ y =
      ∑ k, frameDeriv e k t x * frameDeriv e k τ x := by
  refine eventually_eq_of_mfderiv_eq_zero (I := I) h.isOpen (fun y hy => ?_) (fun y hy =>
    ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ y)).ext fun i => ?_)) hx
  · exact (contMDiffAt_finsetSum fun k _ => (h.contMDiffAt hy k).mul
      (h'.contMDiffAt (hZ hy) k)).mdifferentiableAt (by simp)
  · rw [he.toBasisAt_coe]
    have h1 := fun k => (h.contMDiffAt hy k).mdifferentiableAt (by simp)
    have h2 := fun k => (h'.contMDiffAt (hZ hy) k).mdifferentiableAt (by simp)
    refine (frameDeriv_finsetSum e i Finset.univ fun k _ => (h1 k).mul (h2 k)).trans
      ((Finset.sum_congr rfl fun k _ => frameDeriv_fun_mul e i (h1 k) (h2 k)).trans ?_)
    have h3 := h.sum_add h' hy (hZ hy) i
    have h4 := h'.sum_add h (hZ hy) hy i
    have h5 : ∑ k, frameDeriv e k τ y * frameDeriv e k (frameDeriv e i t) y =
        -∑ k, frameDeriv e k t y * frameDeriv e k (frameDeriv e i τ) y := by
      simp only [h.frameDeriv_frameDeriv y _ i hy, h'.frameDeriv_frameDeriv y _ i (hZ hy),
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [structureFunction_neg he k j]
      ring
    show ∑ k, _ = (0 : ℝ)
    simp only [Finset.sum_add_distrib, mul_comm (frameDeriv e i _ y)]
    linarith

/-- The derivatives of two times agree up to the sign. -/
private theorem IsNeck.exists_eventually_eq [T2Space M] (h : IsNeck he t Z T)
    (h' : IsNeck he τ Z' T') (hZ : Z ⊆ Z') (hx : x ∈ Z) : ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ i,
      frameDeriv e i t y = c * frameDeriv e i τ y := by
  set F : M → ℝ := fun y => ∑ k, frameDeriv e k t y * frameDeriv e k τ y
  have hF : ContinuousOn F Z := fun y hy => (continuousAt_const.congr
    ((h.eventually_sum_eq h' hZ hy).mono fun _ => Eq.symm)).continuousWithinAt
  have h1 := h.isCompact_inter {t x} isCompact_singleton (singleton_subset_iff.2 (h.mapsTo hx))
  have h2 : IsCompact (Z ∩ t ⁻¹' {t x} ∩ F ⁻¹' {F x}) := h1.of_isClosed_subset
    ((hF.mono inter_subset_left).preimage_isClosed_of_isClosed h1.isClosed isClosed_singleton)
    inter_subset_left
  obtain ⟨y, hy, hmax⟩ := h2.exists_isMaxOn ⟨x, ⟨hx, rfl⟩, rfl⟩
    (h'.contMDiffOn.continuousOn.mono fun y hy => hZ hy.1.1)
  have hy' : F y = F x := hy.2
  obtain ⟨a, b, hab, h3⟩ := exists_multipliers (e := e)
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy.1.1))
    (h'.contMDiffOn.contMDiffAt (h'.isOpen.mem_nhds (hZ hy.1.1))) (by
      filter_upwards [h.eventually_sum_eq h' hZ hy.1.1, h.isOpen.mem_nhds hy.1.1] with z hz hz' h4
      exact hmax ⟨⟨hz', h4.trans hy.1.2⟩, Eq.trans hz hy'⟩)
  have h4 := h.sum_sq y hy.1.1
  have h5 := h'.sum_sq y (hZ hy.1.1)
  have h6 : a + b * F y = 0 := by
    have h8 : ∑ i, frameDeriv e i t y * (a * frameDeriv e i t y + b * frameDeriv e i τ y) =
        a * ∑ i, frameDeriv e i t y ^ 2 + b * F y := by
      simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa [h3, h4] using h8.symm
  have h7 : a * F y + b = 0 := by
    have h8 : ∑ i, frameDeriv e i τ y * (a * frameDeriv e i t y + b * frameDeriv e i τ y) =
        a * F y + b * ∑ i, frameDeriv e i τ y ^ 2 := by
      simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa [h3, h5] using h8.symm
  have h8 : F y ^ 2 = 1 := by
    have hb : b ≠ 0 := fun hb => hab (by simpa [hb] using h6)
    exact mul_left_cancel₀ hb (by linear_combination F y * h6 - h7)
  obtain ⟨c, hc⟩ : ∃ c, F y = c := ⟨_, rfl⟩
  rw [hc] at h8 hy'
  refine ⟨c, h8, ?_⟩
  filter_upwards [h.eventually_sum_eq h' hZ hx, h.isOpen.mem_nhds hx] with z hz hz' i
  have h9 : ∑ i, (frameDeriv e i t z - c * frameDeriv e i τ z) ^ 2 =
      ∑ i, frameDeriv e i t z ^ 2 - 2 * c * F z + c ^ 2 * ∑ i, frameDeriv e i τ z ^ 2 := by
    simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h.sum_sq z hz', h'.sum_sq z (hZ hz'), show F z = c from hz.trans hy'.symm] at h9
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => sq_nonneg _).1 (h9.trans (by linear_combination -h8)) i (Finset.mem_univ i)))

/-- **Necks in another frame**: if the time `τ` is that of a neck for two frames, then so is each
time `t` with compact slices in the neck. -/
theorem IsNeck.change_frame [T2Space M] (h : IsNeck he t Z T) (hτ : IsNeck he τ Z' T')
    (hZ : Z ⊆ Z') {e' : ι → (x : M) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
    (hτ' : IsNeck he' τ Z' T') : IsNeck he' t Z T := by
  have h1 : ∀ x ∈ Z, ∃ c : ℝ, c ^ 2 = 1 ∧ ∀ᶠ y in 𝓝 x, ∀ i, frameDeriv e' i t y =
      c * frameDeriv e' i τ y := fun x hx => by
    obtain ⟨c, hc, h2⟩ := h.exists_eventually_eq hτ hZ hx
    refine ⟨c, hc, h2.mono fun y hy i => ?_⟩
    have h3 : (mfderiv I 𝓘(ℝ) t y : TangentSpace I y →L[ℝ] ℝ) =
        c • (mfderiv I 𝓘(ℝ) τ y : TangentSpace I y →L[ℝ] ℝ) :=
      ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ y)).ext fun i => by
        rw [he.toBasisAt_coe]
        exact hy i)
    exact DFunLike.congr_fun h3 (e' i y)
  refine ⟨h.isOpen, h.contMDiffOn, fun x hx => ?_, fun x i k hx => ?_, h.isOpen_times,
    h.ordConnected, h.mapsTo, h.isCompact_inter⟩
  · obtain ⟨c, hc, h2⟩ := h1 x hx
    simp only [h2.self_of_nhds, mul_pow, hc, one_mul, hτ'.sum_sq x (hZ hx)]
  · obtain ⟨c, hc, h2⟩ := h1 x hx
    have h3 : MDifferentiableAt I 𝓘(ℝ) (frameDeriv e' k τ) x :=
      (hτ'.contMDiffAt (hZ hx) k).mdifferentiableAt (by simp)
    refine (frameDeriv_eq_of_eventuallyEq (h2.mono fun y hy => hy k) i).trans
      ((frameDeriv_clm_apply e' i (ContinuousLinearMap.mul ℝ ℝ c) h3).trans ?_)
    simp only [h2.self_of_nhds, hτ'.frameDeriv_frameDeriv x i k (hZ hx),
      ContinuousLinearMap.mul_apply', Finset.mul_sum, mul_assoc]

end FurtherProofs.PropertyP
