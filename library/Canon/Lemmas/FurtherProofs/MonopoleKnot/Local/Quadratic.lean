/-
Sequences of solutions of a quadratic equation of Dirac type on framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Elliptic

/-!
# Quadratic equations of Dirac type

Let functions `v n` solve a quadratic equation of Dirac type with right sides `s n`, on a framed
manifold of dimension four, bounded in `L²_1` and small in `L⁴` near each point, all at once.  If
they converge in `L²`, and the right sides converge in each order in which the functions do, then
they converge in every order, over the compact parts of an open set.

## Main results

* `FurtherProofs.MonopoleKnot.tendsto_sobolevSize_succ_of_quadratic`: one derivative more.
* `FurtherProofs.MonopoleKnot.tendsto_sobolevSize_of_quadratic`: convergence in higher orders.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Pointwise
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [T2Space M] in
/-- Sums of functions which are small in `L⁴` near each point. -/
theorem IsEquiSmall.add {S T : Set (M → V')} (hS : IsEquiSmall e K S) (hT : IsEquiSmall e K T)
    (hS' : ∀ f ∈ S, Continuous f) (hT' : ∀ f ∈ T, Continuous f) : IsEquiSmall e K (S + T) :=
  fun x hx ε hε ↦ by
    obtain ⟨U, hU, hf⟩ := hS x hx (ε / 2) (half_pos hε)
    obtain ⟨U', hU', hg⟩ := hT x hx (ε / 2) (half_pos hε)
    refine ⟨U ∩ U', inter_mem hU hU', ?_⟩
    rintro _ ⟨f, hfS, g, hgT, rfl⟩
    refine (eLpNorm_add_le (hS' f hfS).aestronglyMeasurable (hT' g hgT).aestronglyMeasurable
      (by norm_num)).trans ((add_le_add ((eLpNorm_mono_measure f (Measure.restrict_mono
        inter_subset_left le_rfl)).trans (hf f hfS)) ((eLpNorm_mono_measure g
          (Measure.restrict_mono inter_subset_right le_rfl)).trans (hg g hgT))).trans_eq ?_)
    rw [← ENNReal.coe_add, add_halves]

/-- A Cauchy sequence of smooth functions is bounded. -/
theorem exists_sobolevSize_le_of_tendsto (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K)
    {k : ℕ} {s : ℕ → M → V'} (hs : ∀ n, ContMDiff I 𝓘(ℝ, V') ∞ (s n))
    (h : Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (s p.1 - s p.2)) atTop (𝓝 0)) :
    ∃ D : ℝ≥0, ∀ n, sobolevSize e K k (s n) ≤ D := by
  obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds zero_lt_one))
  set m := max N N'
  lift (∑ n ∈ Finset.range (m + 1), sobolevSize e K k (s n)) to ℝ≥0 using
    (ENNReal.sum_lt_top.2 fun n _ ↦ sobolevSize_lt_top he hK (hs n)).ne with C hC
  refine ⟨1 + C, fun n ↦ ?_⟩
  push_cast
  have h1 : ∀ n ≤ m, sobolevSize e K k (s n) ≤ C := fun n hn ↦ hC ▸
    Finset.single_le_sum (f := fun n ↦ sobolevSize e K k (s n)) (fun _ _ ↦ zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  rcases le_total n m with hn | hn
  · exact (h1 n hn).trans le_add_self
  · have h2 : s n = fun x ↦ (s n - s m) x + s m x := funext fun x ↦ (sub_add_cancel _ _).symm
    rw [h2]
    exact (sobolevSize_add_le he ((hs n).sub (hs m)) (hs m)).trans (add_le_add
      (hN (n, m) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩) (h1 m le_rfl))

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [DecidableEq ι] {γ : ι → V →L[ℝ] W}

section Sequence

variable (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ)
  {Z : M → V →L[ℝ] W} (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
  {q : M → V →L[ℝ] V →L[ℝ] W} (hq : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ q) {U : Set M}
  (hU : IsOpen U) {v : ℕ → M → V} {s : ℕ → M → W} (hv : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (v n))
  (hs : ∀ n x, s n x = ∑ i, γ i (frameDeriv e i (v n) x) + Z x (v n x) + q x (v n x) (v n x))
  (hsmall : ∀ K ⊆ U, IsCompact K → IsEquiSmall e K (range v))
  (h1 : ∀ K ⊆ U, IsCompact K → ∃ D : ℝ≥0, ∀ n, sobolevSize e K 1 (v n) ≤ D)
  (hv0 : ∀ K ⊆ U, IsCompact K →
    Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K 0 (v p.1 - v p.2)) atTop (𝓝 0))
include hE he hγ hZ hq hU hv hs hsmall h1 hv0

set_option maxSynthPendingDepth 3 in
/-- **Solutions of a quadratic equation converge with one derivative more than the right sides**, if
they are bounded in `L²_1`, small in `L⁴` near each point and converge in `L²`. -/
theorem tendsto_sobolevSize_succ_of_quadratic {m : ℕ} (hsm : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K m (s p.1 - s p.2)) atTop (𝓝 0))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K (m + 1) (v p.1 - v p.2)) atTop (𝓝 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hfl := ((ContinuousLinearMap.flipₗᵢ ℝ V V W).toContinuousLinearEquiv.contDiff
    (n := ∞)).contMDiff
  have hq' : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ fun x ↦ (q x).flip := hfl.comp hq
  have hs' (n : ℕ) : ContMDiff I 𝓘(ℝ, W) ∞ (s n) := by
    rw [funext (hs n)]
    exact ((contMDiff_finsetSum fun i _ ↦ (γ i).contMDiff.comp (contMDiff_frameDeriv (hei i)
      (hv n))).add (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ (hv n))).add
        (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq
          (hv n)) (hv n))
  have hsc (k : ℕ) (hk : k ≤ m) (K : Set M) (hKU : K ⊆ U) (hK : IsCompact K) :
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (s p.1 - s p.2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsm K hKU hK) (fun _ ↦ zero_le)
      fun p ↦ monotone_nat_of_le_succ (f := fun j ↦ sobolevSize e K j (s p.1 - s p.2))
        (fun _ ↦ sobolevSize_le_succ) hk
  suffices key : ∀ k ≤ m + 1, (∀ K ⊆ U, IsCompact K →
        Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (v p.1 - v p.2)) atTop (𝓝 0)) ∧
      (k ≤ m → ∀ K ⊆ U, IsCompact K → ∃ D : ℝ≥0, ∀ n, sobolevSize e K (k + 1) (v n) ≤ D) from
    (key (m + 1) le_rfl).1 K hKU hK
  intro k hkm
  induction k with
  | zero => exact ⟨hv0, fun _ ↦ h1⟩
  | succ k ih =>
    have hk : k ≤ m := Nat.le_of_succ_le_succ hkm
    obtain ⟨ihc, ihb⟩ := ih (hk.trans m.le_succ)
    replace ihb := ihb hk
    have hc : ∀ K ⊆ U, IsCompact K →
        Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K (k + 1) (v p.1 - v p.2)) atTop (𝓝 0) := by
      intro K hKU hK
      obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
      obtain ⟨D, hD⟩ := ihb K' hK'U hK'
      obtain ⟨a, ha⟩ := exists_sobolevSize_apply_le he hK' hq' (k + 1)
      obtain ⟨b, hb⟩ := exists_sobolevSize_apply_le he hK' hq (k + 1)
      have hl (n : ℕ) := contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq' (hv n)
      have hr (n : ℕ) := contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq (hv n)
      obtain ⟨C, hC⟩ := exists_sobolevSize_succ_le hE he hγ hZ (.id ℝ (V →L[ℝ] W)) hK hK' hKK'
        (S := (fun f x ↦ (q x).flip (f x)) '' range v + (fun f x ↦ q x (f x)) '' range v) (by
          rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, _, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
          exact (hl m).add (hr n))
        (((hsmall K' hK'U hK').apply hq'.continuous).add ((hsmall K' hK'U hK').apply hq.continuous)
          (by
            rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
            exact (hl m).continuous) (by
            rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
            exact (hr n).continuous)) k (D := a * D + b * D) (by
          rintro _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, _, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
          refine (sobolevSize_add_le he (hl m) (hr n)).trans ?_
          push_cast
          exact add_le_add ((ha _ (hv m)).trans (mul_le_mul' le_rfl (hD m)))
            ((hb _ (hv n)).trans (mul_le_mul' le_rfl (hD n))))
      have h0 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) ((ihc K' hK'U hK').add
        (hsc k hk K' hK'U hK')) (.inr ENNReal.coe_ne_top)
      rw [add_zero, mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
        fun ⟨m, n⟩ ↦ ?_
      refine (hC _ ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, _, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩ _
        ((hv m).sub (hv n))).trans_eq ?_
      congr 3
      funext x
      have h2 (i : ι) : frameDeriv e i (fun x ↦ v m x - v n x) x =
          frameDeriv e i (v m) x - frameDeriv e i (v n) x :=
        congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L (e i x))
          (mfderiv_sub ((hv m).mdifferentiableAt (by simp)) ((hv n).mdifferentiableAt (by simp)))
      simp only [h2, Pi.sub_apply, Pi.add_apply, hs, map_sub, Finset.sum_sub_distrib,
        ContinuousLinearMap.id_apply, _root_.add_apply, ContinuousLinearMap.flip_apply]
      abel
    refine ⟨hc, fun hk' K hKU hK ↦ ?_⟩
    obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
    obtain ⟨D, hD⟩ := ihb K' hK'U hK'
    obtain ⟨D', hD'⟩ := exists_sobolevSize_le_of_tendsto he hK' hs' (hsc (k + 1) hk' K' hK'U hK')
    obtain ⟨C, hC⟩ := exists_sobolevSize_succ_le_of_quadratic hE he hγ hZ hq hK hK' hKK'
      (forall_mem_range.2 hv) (hsmall K' hK'U hK') k (D := max D D') (by
        rintro _ ⟨n, rfl⟩
        simp only [← hs n]
        push_cast
        exact ⟨(hD n).trans (le_max_left _ _), (hD' n).trans (le_max_right _ _)⟩)
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩

/-- **Solutions of a quadratic equation converge in the order `k`**, if they are bounded in `L²_1`,
small in `L⁴` near each point and converge in `L²`, and the right sides converge in each order below
`k` in which the solutions do. -/
theorem tendsto_sobolevSize_of_quadratic (hs0 : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K 0 (s p.1 - s p.2)) atTop (𝓝 0)) (k : ℕ)
    (hsk : ∀ j, 1 ≤ j → j < k → (∀ K ⊆ U, IsCompact K →
        Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K j (v p.1 - v p.2)) atTop (𝓝 0)) →
      ∀ K ⊆ U, IsCompact K →
        Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K j (s p.1 - s p.2)) atTop (𝓝 0))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (v p.1 - v p.2)) atTop (𝓝 0) := by
  induction k generalizing K with
  | zero => exact hv0 K hKU hK
  | succ k ih =>
    refine tendsto_sobolevSize_succ_of_quadratic hE he hγ hZ hq hU hv hs hsmall h1 hv0
      (fun K hKU hK ↦ ?_) hK hKU
    rcases k.eq_zero_or_pos with rfl | hk
    · exact hs0 K hKU hK
    · exact hsk k hk k.lt_succ_self
        (fun K hKU hK ↦ ih (fun j hj hjk ↦ hsk j hj (hjk.trans k.lt_succ_self)) hK hKU) K hKU hK

end Sequence

end FurtherProofs.MonopoleKnot
