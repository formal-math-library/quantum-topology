/-
Smooth curves through convergent sequences of functions on framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupLimits
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth curves through convergent sequences

A sequence of functions on a framed manifold that converges with all derivatives on compact sets has
a subsequence on a smooth curve through the limit.  Therefore what depends continuously on the
functions of smooth curves is continuous.

## Main results

* `FurtherProofs.MonopoleKnot.exists_smoothCurve`: the smooth curve.
* `FurtherProofs.MonopoleKnot.tendsto_of_continuousAt_smoothCurve`: continuity along smooth curves
  is enough.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (cylinderFrame isLocalFrameOn_cylinderFrame
  frameDeriv_cylinderFrame_zero frameDeriv_cylinderFrame_succ)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Bumps at the times `2⁻ᵐ`, which are one there and vanish at the other times and at zero. -/
theorem exists_dyadicBumps : ∃ χ : ℕ → ℝ → ℝ, (∀ m, ContDiff ℝ ∞ (χ m)) ∧ (∀ m, χ m 0 = 0) ∧
    (∀ m k, χ m ((1 / 2) ^ k) = if m = k then 1 else 0) ∧
      ∀ m, ∃ D : ℝ, 0 < D ∧ ∀ j ≤ m, ∀ s, ‖iteratedDeriv j (χ m) s‖ ≤ D := by
  set φ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩ with hφ
  have h0 {s : ℝ} (hs : 1 / 3 ≤ |s|) : φ s = 0 :=
    φ.zero_of_le_dist (by simpa [hφ, Real.dist_eq] using hs)
  have hχ (m : ℕ) : ContDiff ℝ ∞ fun s : ℝ => φ (2 ^ m * s - 1) :=
    φ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun m s => φ (2 ^ m * s - 1), hχ, fun m => h0 (by norm_num), fun m k => ?_, fun m => ?_⟩
  · have h1 (k : ℕ) : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    show φ (2 ^ m * (1 / 2) ^ k - 1) = _
    split_ifs with h
    · rw [h, h1, sub_self]
      exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    · refine h0 (le_abs.2 ?_)
      rcases lt_or_gt_of_ne h with h | h
      · have h2 : (2 : ℝ) ^ (m + 1) * (1 / 2) ^ k ≤ 2 ^ k * (1 / 2) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
        rw [h1, pow_succ] at h2
        right
        linarith
      · have h2 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ k ≤ 2 ^ m * (1 / 2) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
        rw [pow_succ, mul_right_comm, h1] at h2
        left
        linarith
  · have hc : HasCompactSupport fun s : ℝ => φ (2 ^ m * s - 1) := by
      refine HasCompactSupport.intro (K := Icc 0 2) isCompact_Icc fun s hs => h0 ?_
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rcases lt_or_ge s 0 with h | h
      · rw [abs_of_neg (by nlinarith)]
        nlinarith
      · have h2 : 2 < s := by
          by_contra h3
          exact hs ⟨h, not_lt.1 h3⟩
        rw [abs_of_pos (by nlinarith)]
        nlinarith
    have hb (j : ℕ) : ∃ D, ∀ s, ‖iteratedDeriv j (fun s : ℝ => φ (2 ^ m * s - 1)) s‖ ≤ D := by
      obtain ⟨D, hD⟩ := ((hχ m).continuous_iteratedFDeriv
        (m := j) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv j)
      exact ⟨D, fun s => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hD s⟩
    choose D hD using hb
    refine ⟨∑ j ∈ Finset.range (m + 1), |D j| + 1, by positivity, fun j hj s => ?_⟩
    exact ((hD j s).trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun j => |D j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range_succ_iff.2 hj)).trans (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {e : Fin n → (y : N) → TangentSpace I y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives on the cylinder of the product of a function of the time with a function of the
point. -/
private theorem exists_foldr_frameDeriv_smul (he : IsLocalFrameOn I E ∞ e univ)
    (l : List (Fin (n + 1))) : ∃ j ≤ l.length, ∃ w : List (Fin n), w.length ≤ l.length ∧
      ∀ {a : ℝ → ℝ} {h : N → V}, ContDiff ℝ ∞ a → ContMDiff I 𝓘(ℝ, V) ∞ h →
        l.foldr (frameDeriv (cylinderFrame e)) (fun p : ℝ × N => a p.1 • h p.2) =
          fun p => iteratedDeriv j a p.1 • w.foldr (frameDeriv e) h p.2 := by
  induction l with
  | nil => exact ⟨0, le_rfl, [], le_rfl, fun _ _ => by simp⟩
  | cons i l ih =>
    obtain ⟨j, hj, w, hw, hl⟩ := ih
    have hd {a : ℝ → ℝ} {h : N → V} (ha : ContDiff ℝ ∞ a) (hh : ContMDiff I 𝓘(ℝ, V) ∞ h) :
        ContDiff ℝ ∞ (iteratedDeriv j a) ∧ ContMDiff I 𝓘(ℝ, V) ∞ (w.foldr (frameDeriv e) h) ∧
        ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
          (fun p : ℝ × N => iteratedDeriv j a p.1 • w.foldr (frameDeriv e) h p.2) p := by
      have h1 : ContDiff ℝ ∞ (iteratedDeriv j a) := by
        rw [iteratedDeriv_eq_iterate]
        exact ha.iterate_deriv j
      have h2 := contMDiff_foldr_frameDeriv he hh w
      exact ⟨h1, h2, fun p => ((h1.contMDiff.comp contMDiff_fst).smul
        (h2.comp contMDiff_snd)).mdifferentiableAt (by simp)⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ⟨j + 1, Nat.succ_le_succ hj, w, hw.trans (Nat.le_succ _), fun {a h} ha hh => ?_⟩
      rw [List.foldr_cons, hl ha hh]
      funext p
      rw [frameDeriv_cylinderFrame_zero ((hd ha hh).2.2 p), iteratedDeriv_succ]
      exact deriv_smul_const ((hd ha hh).1.differentiable (by simp) p.1)
        (w.foldr (frameDeriv e) h p.2)
    · refine ⟨j, hj.trans (Nat.le_succ _), i :: w, Nat.succ_le_succ hw, fun {a h} ha hh => ?_⟩
      rw [List.foldr_cons, hl ha hh]
      funext p
      rw [frameDeriv_cylinderFrame_succ ((hd ha hh).2.2 p)]
      exact frameDeriv_clm_apply e i (iteratedDeriv j a p.1 • ContinuousLinearMap.id ℝ V)
        ((hd ha hh).2.1.mdifferentiableAt (by simp))

/-- **A convergent sequence on a smooth curve.**  A sequence of functions that converges with all
derivatives on compact sets has a subsequence, with a given property that holds often, whose members
lie on a smooth curve through the limit. -/
theorem exists_smoothCurve [FiniteDimensional ℝ E] [BoundarylessManifold I N] [SigmaCompactSpace N]
    [CompleteSpace V] (he : IsLocalFrameOn I E ∞ e univ) {f : ℕ → N → V} {g : N → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (h : ∀ K, IsCompact K → ∀ k, IsSupClose e K k atTop f fun _ => g) {p : ℕ → Prop}
    (hp : ∃ᶠ n in atTop, p n) :
    ∃ (k : ℕ → ℕ) (G : ℝ × N → V), ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ G ∧
      (∀ m, m ≤ k m ∧ p (k m)) ∧ (∀ m y, G ((1 / 2) ^ m, y) = f (k m) y) ∧ ∀ y, G (0, y) = g y := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := N)
  let C : CompactExhaustion N := default
  obtain ⟨χ, hχ, hχ0, hχ1, hD⟩ := exists_dyadicBumps
  choose D hD0 hD using hD
  have h0 (m : ℕ) : 0 < (1 / 2) ^ m / D m := div_pos (by positivity) (hD0 m)
  have hk (m : ℕ) : ∃ n, m ≤ n ∧ p n ∧
      supSize e (C m) m (f n - g) ≤ ENNReal.ofReal ((1 / 2) ^ m / D m) := by
    obtain ⟨n, hn, hn', hmn⟩ := (hp.and_eventually (((h _ (C.isCompact m) m).eventually_le_const
      (ENNReal.ofReal_pos.2 (h0 m))).and (eventually_ge_atTop m))).exists
    exact ⟨n, hmn, hn, hn'⟩
  choose k hmk hpk hk using hk
  have hT : IsLocalFrameOn (𝓘(ℝ, ℝ).prod I) (ℝ × E) ∞ (cylinderFrame e) univ :=
    isLocalFrameOn_cylinderFrame he
  have hfg (m : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ (f (k m) - g) := (hf _).sub hg
  have hs (m : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      fun p : ℝ × N => χ m p.1 • (f (k m) - g) p.2 :=
    ((hχ m).contMDiff.comp contMDiff_fst).smul ((hfg m).comp contMDiff_snd)
  obtain ⟨G, hG, hlim⟩ := exists_limit_of_uniformCauchySeqOn hT
    (f := fun N p => ∑ m ∈ Finset.range N, χ m p.1 • (f (k m) - g) p.2)
    (fun N => ContMDiff.sum fun m _ => hs m) fun K hK l => by
      obtain ⟨j, hj, w, hw, hl⟩ := exists_foldr_frameDeriv_smul (V := V) he l
      obtain ⟨r, hr⟩ := C.exists_superset_of_isCompact (hK.image continuous_snd)
      have h1 (N : ℕ) : l.foldr (frameDeriv (cylinderFrame e))
          (fun p => ∑ m ∈ Finset.range N, χ m p.1 • (f (k m) - g) p.2) =
          fun p => ∑ m ∈ Finset.range N,
            iteratedDeriv j (χ m) p.1 • w.foldr (frameDeriv e) (f (k m) - g) p.2 := funext fun p =>
        (foldr_frameDeriv_sum hT _ (fun m _ => hs m) l p).trans
          (Finset.sum_congr rfl fun m _ => congrFun (hl (hχ m) (hfg m)) p)
      simp only [h1]
      refine (tendstoUniformlyOn_tsum_nat_eventually summable_geometric_two ?_).uniformCauchySeqOn
      filter_upwards [eventually_ge_atTop l.length, eventually_ge_atTop r] with m hm hm' p hp
      have h2 := (enorm_le_supSize (C.subset hm' (hr (mem_image_of_mem _ hp)))).trans
        ((supSize_foldr_le 0 w (f (k m) - g)).trans ((monotone_nat_of_le_succ
          (f := fun j => supSize e (C m) j (f (k m) - g)) (fun _ => supSize_le_succ)
            (show 0 + w.length ≤ m by omega)).trans (hk m)))
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (h0 m).le] at h2
      rw [norm_smul]
      exact (mul_le_mul (hD m j (hj.trans hm) p.1) h2 (norm_nonneg _)
        (hD0 m).le).trans_eq (mul_div_cancel₀ _ (hD0 m).ne')
  have hv {p : ℝ × N} {v : V} (hp : ∀ᶠ N in atTop,
      ∑ m ∈ Finset.range N, χ m p.1 • (f (k m) - g) p.2 = v) : G p = v :=
    tendsto_nhds_unique ((hlim {p} isCompact_singleton []).tendsto_at rfl)
      (tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm))
  refine ⟨k, fun p => g p.2 + G p, (hg.comp contMDiff_snd).add hG, fun m => ⟨hmk m, hpk m⟩,
    fun m y => (congrArg (g y + ·) (hv ?_)).trans (add_sub_cancel (g y) (f (k m) y)),
    fun y => (congrArg (g y + ·) (hv ?_)).trans (add_zero _)⟩
  · filter_upwards [eventually_gt_atTop m] with N hN
    simp only [hχ1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range, hN,
      if_true, Pi.sub_apply]
  · exact Eventually.of_forall fun N => by simp [hχ0]

/-- **Maps which are continuous along smooth curves** are continuous along sequences of functions
which converge with all derivatives. -/
theorem tendsto_of_continuousAt_smoothCurve [FiniteDimensional ℝ E] [BoundarylessManifold I N]
    [SigmaCompactSpace N] [CompleteSpace V] (he : IsLocalFrameOn I E ∞ e univ) {Z : Type*}
    [TopologicalSpace Z] {S : (N → V) → Z} {f : ℕ → N → V} {g : N → V}
    (hS : ∀ G : ℝ × N → V, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ G → (∀ y, G (0, y) = g y) →
      ContinuousAt (fun s => S fun y => G (s, y)) 0)
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (h : ∀ K, IsCompact K → ∀ k, IsSupClose e K k atTop f fun _ => g) :
    Tendsto (fun n => S (f n)) atTop (𝓝 (S g)) := by
  refine tendsto_def.2 fun W hW => ?_
  by_contra hn
  obtain ⟨k, G, hG, hk, hGk, hG0⟩ := exists_smoothCurve he hf hg h (not_eventually.1 hn)
  have h1 := (hS G hG hG0).tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one)
  simp only [hG0] at h1
  obtain ⟨m, hm⟩ := (h1.eventually_mem hW).exists
  refine (hk m).2 ?_
  simpa only [Function.comp_apply, hGk] using hm

end FurtherProofs.MonopoleKnot
