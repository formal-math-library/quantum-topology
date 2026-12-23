/-
Monopoles of dimension one lose at most one trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Dimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Even
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Near
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearOnto

/-!
# Sequences which lose at most one trajectory

Let the parameters of a sequence of monopoles of dimension `d` converge.  If no monopole at the
limit has a dimension smaller than `d - 1`, then a subsequence converges after gauge
transformations, or it loses exactly one trajectory at one end.  So this is true for monopoles of
dimension one, if the problem is regular up to dimension one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_tendsto_or_loss`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.breaksAtMostOnce`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ}

open Classical in
/-- **Monopoles of dimension `d`**, whose parameters converge to `l`, converge or lose exactly one
trajectory, if the dimension of monopoles at `l` is not less than `d - 1`. -/
theorem Family.HasRegularEnds.exists_tendsto_or_loss [Finite κ] (hP : P.HasRegularEnds W C)
    {x : ∀ k, (N k).CriticalClass} {d : ℤ} {l : Λ}
    (hr : ∀ s v d', (l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s d') →
      d - 1 ≤ d') {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v,
      ((l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧
        S.TendsToPair (z ∘ φ) (l, v) ∧ ∀ δ > 0, ∃ R, ∀ᶠ n in atTop, ∀ k,
          W.IsNearAfter (z (φ n)).2 k (x k) δ R) ∨
      ∃ (k : κ) (s : (N k).CriticalClass) (τ : ℕ → ℝ), s ≠ x k ∧
        (l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) (d - 1)) ∧
        Tendsto τ atTop atTop ∧ ∀ δ > 0, ∃ R, ∀ᶠ n in atTop,
          (∀ j ≠ k, W.IsNearAfter (z (φ n)).2 j (x j) δ R) ∧
          W.IsNearAfter (z (φ n)).2 k (x k) δ (τ n + R) ∧
            ∀ t, R ≤ ε k * t → ε k * t ≤ τ n - R →
              (N k).IsNear δ ((W.toEnd k).slice (z (φ n)).2 t) s := by
  have := Fintype.ofFinite κ
  obtain ⟨φ, l₀, g, a, t₀, m, hφ, hl₀, hg, h⟩ := hP.exists_isBrokenLimit
    hl.isCompact_insert_range fun n => ⟨hz n, .inr ⟨n, rfl⟩⟩
  obtain rfl := tendsto_nhds_unique hl₀ (hl.comp hφ.tendsto_atTop)
  obtain ⟨s, p, hs, hp⟩ := h.exists_classes hP (fun n => hz (φ n)) hl₀ hg
  choose hp hps hpx using hp
  choose y τ w hp using hp
  have hzs (n : ℕ) : S.pairs.IsSmooth (z (φ n)).2 := (hz (φ n)).1.isField.1
  set u : ℕ → M → PairSpace := fun n => gauge T (g n) (z (φ n)).2 with hu
  have hus (n : ℕ) : S.pairs.IsSmooth (u n) :=
    isSmooth_gauge (hzs _) (hg.contMDiff n) (hg.norm_eq_one n)
  -- the flows of the lost trajectories
  set f : κ → ℤ := fun k => (W.toEnd k).flow (p k 1) (p k (Fin.last _))
  have hm (k : κ) : (m k : ℤ) ≤ f k := (hp k).le_flow (hP.isRegular k)
    ((hp k).isGenerator (hP.isRegular k) (fun _ => (hps k).isGenerator.mem_allowed)
      fun _ => (hpx k).isGenerator.mem_allowed) (Fin.last _)
  have hf (k : κ) : (W.toEnd k).flow (p k (Fin.last _)) (p k 1) = -f k := by
    have h1 := End.flow_add (e := W.toEnd k) ((hp k).isSmoothField (Fin.last _))
      ((hp k).isSmoothField 1) ((hp k).isSmoothField (Fin.last _))
    rw [End.flow_self ((hp k).isSmoothField _)] at h1
    exact eq_neg_of_add_eq_zero_left h1
  simp only [hf, finsum_eq_sum_of_fintype, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hs
  have hf0 (k : κ) : 0 ≤ f k := (Nat.cast_nonneg _).trans (hm k)
  have h1 : ∑ k, f k ≤ 1 := by linarith [hr _ _ _ hs]
  have hsx {k : κ} (hk : m k = 0) : s k = x k ∧ f k = 0 := by
    have h2 : Fin.last (m k + 1) = 1 := Fin.ext (by simp [hk])
    exact ⟨(hps k).eq (h2 ▸ hpx k),
      (congrArg _ (congrArg _ h2)).trans (End.flow_self ((hp k).isSmoothField _))⟩
  have hzu (n : ℕ) : IsGaugeEquivalent T (z (φ n)).2 (u n) :=
    ⟨g n, hg.contMDiff n, hg.norm_eq_one n, rfl⟩
  have hnear {δ : ℝ} (hδ : 0 < δ) : ∃ R, ∀ᶠ n in atTop,
      (∀ k, m k = 0 → W.IsNearAfter (z (φ n)).2 k (x k) δ R) ∧
        ∀ k, m k = 1 → W.IsNearAfter (z (φ n)).2 k (x k) δ (τ k (Fin.last _) n + R) ∧
          ∀ t, R ≤ ε k * t → ε k * t ≤ τ k (Fin.last _) n - R →
            (N k).IsNear δ ((W.toEnd k).slice (z (φ n)).2 t) (s k) := by
    choose R hR using fun k => (hp k).exists_isNear h.pos hδ
    obtain ⟨R', hR'⟩ := (finite_range fun k => t₀ + |R k|).bddAbove
    have h2 (k : κ) : t₀ + R k ≤ R' ∧ R k ≤ R' := by
      have h3 : t₀ + |R k| ≤ R' := hR' ⟨k, rfl⟩
      exact ⟨by linarith [le_abs_self (R k)], by linarith [le_abs_self (R k), h.pos]⟩
    refine ⟨R', (eventually_all.2 hR).mono fun n hn => ?_⟩
    have hn (k) := hn k _ (hzs n) (hzu n)
    have h3 (k t) (ht : τ k (Fin.last _) n + R k ≤ ε k * t) :=
      hn k (Fin.last _) (x k) (hpx k) t ht fun j hj => absurd hj (Fin.le_last j).not_gt
    refine ⟨fun k hk t ht => h3 k t ?_, fun k hk => ⟨fun t ht => h3 k t (by linarith [h2 k]),
      fun t ht ht' => hn k 0 (s k) (hps k) t ?_ fun j hj => ?_⟩⟩
    · rw [show Fin.last (m k) = 0 from Fin.ext hk, (hp k).first]
      linarith [h2 k]
    · rw [(hp k).first]
      change _ ≤ ε k * t
      linarith [h2 k]
    · have h4 : j = Fin.last (m k) := Fin.ext (by
        have := Fin.lt_def.1 hj
        simp only [Fin.val_last, Fin.val_zero] at this ⊢
        omega)
      rw [h4]
      change ε k * t ≤ _
      linarith [h2 k]
  refine ⟨φ, hφ, a, ?_⟩
  by_cases h0 : ∀ k, m k = 0
  · left
    have hsx' : s = x := funext fun k => (hsx (h0 k)).1
    refine ⟨?_, ⟨hl₀, fun δ hδ => ?_⟩, fun δ hδ => ?_⟩
    · rw [← hsx']
      simpa only [(hsx (h0 _)).2, Finset.sum_const_zero, sub_zero] using hs
    · filter_upwards [h.eventually_exists_distance_le hP.isRegular hus
        (fun n => (hzu n).mem_withLimits (hz (φ n)).2.1) h0 hδ] with n ⟨v, hv, hvδ⟩
      exact ⟨v, (equivalence_isGaugeEquivalent T).trans (hzu n) hv, hvδ⟩
    · exact (hnear hδ).imp fun R hR => hR.mono fun n hn k => hn.1 k (h0 k)
  · right
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    have h2 : f k ≤ 1 := (Finset.single_le_sum (fun j _ => hf0 j) (Finset.mem_univ k)).trans h1
    have h3 : m k = 1 ∧ f k = 1 := by have := hm k; omega
    have h4 {j : κ} (hj : j ≠ k) : m j = 0 := by
      have h5 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, k})
        fun i _ _ => hf0 i).trans h1
      rw [Finset.sum_pair hj] at h5
      have := hm j
      omega
    have h5 : update x k (s k) = s := funext fun j => by
      rcases eq_or_ne j k with rfl | hj
      · exact update_self ..
      · rw [update_of_ne hj, (hsx (h4 hj)).1]
    refine ⟨k, s k, τ k (Fin.last _), fun h6 => ?_, ?_, ?_, fun δ hδ => ?_⟩
    · have h7 := (W.toEnd k).even_flow (hps k) (h6 ▸ hpx k)
      rw [show (W.toEnd k).flow (p k 1) (p k (Fin.last _)) = 1 from h3.2] at h7
      exact absurd h7 (by decide)
    · have h6 : ∑ j, f j = 1 :=
        (Finset.sum_eq_single k (fun j _ hj => (hsx (h4 hj)).2) (by simp)).trans h3.2
      rw [h5]
      rwa [h6] at hs
    · exact (hp k).tendsto_time fun h6 => hk (congrArg Fin.val h6)
    · exact (hnear hδ).imp fun R hR => hR.mono fun n hn =>
        ⟨fun j hj => hn.1 j (h4 hj), hn.2 k h3.1⟩

/-- **Monopoles of dimension one** lose at most one trajectory. -/
theorem Family.HasRegularEnds.breaksAtMostOnce [Finite κ] (hP : P.HasRegularEnds W C) {K : Set Λ}
    (hK : IsCompact K)
    (hr : ∀ s, (P.problem C).IsRegularTo {z | z.2 ∈ withLimits W.toEnd s ∧ z.1 ∈ K} 1)
    (x : ∀ k, (N k).CriticalClass) : W.BreaksAtMostOnce (P.problem C) K x := by
  intro z hz
  obtain ⟨l, hl, φ, hφ, hφl⟩ := hK.tendsto_subseq fun n => (hz n).2
  obtain ⟨ψ, hψ, v, h⟩ := hP.exists_tendsto_or_loss (l := l) (fun s v d hv => by
    by_contra! hd
    linarith [(hr s).nonneg ⟨hv.1, hv.2.1, hl⟩ hv.2.2 (by linarith)]) (fun n => (hz (φ n)).1) hφl
  refine ⟨φ ∘ ψ, hφ.comp hψ, (l, v), hφl.comp hψ.tendsto_atTop, h.imp
    (fun h => ⟨h.1, fun hδ => h.2.1.2 _ hδ, fun hδ => h.2.2 _ hδ⟩) ?_⟩
  rintro ⟨k, s, τ, h1, h2, h3, h4⟩
  rw [sub_self] at h2
  exact ⟨k, s, τ, h1, h2, h3, fun hδ => h4 _ hδ⟩

end FurtherProofs.MonopoleKnot.SpincBundle
