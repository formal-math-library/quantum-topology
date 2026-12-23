/-
Exponentially small paths of pairs on a bifold.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Exponentially small paths of pairs

Exponential smallness of a path of pairs depends on the path near the times and the chart domains
in question, passes to multiples of its two components, and holds on the whole line for a smooth
path which has it on two half lines.

## Main results

* `GaugeAnalysis.WebProductCylinder.isExpSmall_congr`: locality.
* `GaugeAnalysis.WebProductCylinder.isExpSmall_smul`: multiples.
* `GaugeAnalysis.WebProductCylinder.isExpSmall_univ`: from two half lines to the line.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

/-- A path with smooth components on a set of times times each chart domain. -/
def IsSmoothPath (O : Set ℝ) (u : ℝ → FramePair A) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (O ×ˢ A.domain i) ∧
    ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (O ×ˢ A.domain i)

/-- Exponential smallness sees the path only near the times and domains in question. -/
theorem isExpSmall_congr {O T : Set ℝ} {u v : ℝ → FramePair A} (hO : IsOpen O) (hT : T ⊆ O)
    (h : ∀ t ∈ O, ∀ i, ∀ x ∈ A.domain i, (u t).1 i x = (v t).1 i x ∧
      ∀ μ, (u t).2 i x μ = (v t).2 i x μ) (hu : IsExpSmall T u) : IsExpSmall T v := by
  obtain ⟨δ, hδ, hb⟩ := hu
  refine ⟨δ, hδ, fun i C hC hCd k => ?_⟩
  obtain ⟨c, hc⟩ := hb i C hC hCd k
  refine ⟨c, fun t ht x hx => ?_⟩
  have hn : O ×ˢ A.domain i ∈ 𝓝 (t, x) :=
    (hO.prod (A.isOpen_domain i)).mem_nhds ⟨hT ht, hCd hx⟩
  obtain ⟨h1, h2⟩ := hc t ht x hx
  refine ⟨?_, fun μ => ?_⟩
  · have e : (fun p : ℝ × Coord 3 => (v p.1).1 i p.2) =ᶠ[𝓝 (t, x)]
        fun p => (u p.1).1 i p.2 := by
      filter_upwards [hn] with p hp using ((h p.1 hp.1 i p.2 hp.2).1).symm
    rwa [(e.iteratedFDeriv ℝ k).eq_of_nhds]
  · have e : (fun p : ℝ × Coord 3 => (v p.1).2 i p.2 μ) =ᶠ[𝓝 (t, x)]
        fun p => (u p.1).2 i p.2 μ := by
      filter_upwards [hn] with p hp using ((h p.1 hp.1 i p.2 hp.2).2 μ).symm
    rw [(e.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h2 μ

/-- Exponential smallness passes to fewer times. -/
theorem isExpSmall_mono {T T' : Set ℝ} {u : ℝ → FramePair A} (h : T' ⊆ T)
    (hu : IsExpSmall T u) : IsExpSmall T' u := by
  obtain ⟨δ, hδ, hb⟩ := hu
  exact ⟨δ, hδ, fun i C hC hCd k =>
    (hb i C hC hCd k).imp fun c hc t ht => hc t (h ht)⟩

/-- Multiples of the two components of an exponentially small smooth path are exponentially
small. -/
theorem isExpSmall_smul {O T : Set ℝ} {u : ℝ → FramePair A} (hO : IsOpen O) (hT : T ⊆ O)
    (hs : IsSmoothPath O u) (hu : IsExpSmall T u) (a b : ℝ) :
    IsExpSmall T fun t => (a • (u t).1, b • (u t).2) := by
  obtain ⟨δ, hδ, hb⟩ := hu
  refine ⟨δ, hδ, fun i C hC hCd k => ?_⟩
  obtain ⟨c, hc⟩ := hb i C hC hCd k
  refine ⟨(|a| + |b|) * c, fun t ht x hx => ?_⟩
  have hn : O ×ˢ A.domain i ∈ 𝓝 (t, x) :=
    (hO.prod (A.isOpen_domain i)).mem_nhds ⟨hT ht, hCd hx⟩
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have key : ∀ (r : ℝ) (f : ℝ × Coord 3 → End3), |r| ≤ |a| + |b| →
      ContDiffOn ℝ ∞ f (O ×ˢ A.domain i) →
      ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-δ * |t|) →
      ‖iteratedFDeriv ℝ k (r • f) (t, x)‖ ≤ (|a| + |b|) * c * Real.exp (-δ * |t|) := by
    intro r f hr hf hle
    rw [iteratedFDeriv_const_smul_apply ((hf.contDiffAt hn).of_le hk), norm_smul,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hr hle (norm_nonneg _) (by positivity)
  refine ⟨key a _ (le_add_of_nonneg_right (abs_nonneg b)) (hs i).1 (hc t ht x hx).1, fun μ => ?_⟩
  exact key b _ (le_add_of_nonneg_left (abs_nonneg a)) ((hs i).2 μ) ((hc t ht x hx).2 μ)

/-- A smooth path that is exponentially small for very negative and for very positive times is
exponentially small on the line. -/
theorem isExpSmall_univ {u : ℝ → FramePair A} (hs : IsSmoothPath univ u) {a b : ℝ}
    (hl : IsExpSmall (Iic a) u) (hr : IsExpSmall (Ici b) u) : IsExpSmall univ u := by
  obtain ⟨δ₁, h₁, hb₁⟩ := hl
  obtain ⟨δ₂, h₂, hb₂⟩ := hr
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun i C hC hCd k => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hb₁ i C hC hCd k
  obtain ⟨c₂, hc₂⟩ := hb₂ i C hC hCd k
  have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ A.domain i) := isOpen_univ.prod (A.isOpen_domain i)
  have hcont : ∀ f : ℝ × Coord 3 → End3, ContDiffOn ℝ ∞ f (univ ×ˢ A.domain i) →
      ∃ D, ∀ t ∈ Icc a b, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k f (t, x)‖ * Real.exp (min δ₁ δ₂ * |t|) ≤ D := by
    intro f hf
    have hcd : ContinuousOn (iteratedFDeriv ℝ k f) (univ ×ˢ A.domain i) :=
      (hf.continuousOn_iteratedFDerivWithin hk hopen.uniqueDiffOn).congr
        fun p hp => (iteratedFDerivWithin_of_isOpen k hopen hp).symm
    have hsub : Icc a b ×ˢ C ⊆ univ ×ˢ A.domain i := fun p hp => ⟨trivial, hCd hp.2⟩
    obtain ⟨D, hD⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn
      (f := fun p : ℝ × Coord 3 => ‖iteratedFDeriv ℝ k f p‖ * Real.exp (min δ₁ δ₂ * |p.1|))
      (((hcd.mono hsub).norm).mul
        (Continuous.continuousOn (Real.continuous_exp.comp
          (continuous_const.mul (continuous_abs.comp continuous_fst)))))
    exact ⟨D, fun t ht x hx => (le_abs_self _).trans (hD (t, x) ⟨ht, hx⟩)⟩
  obtain ⟨D₀, hD₀⟩ := hcont _ (hs i).1
  choose D hD using fun μ => hcont _ ((hs i).2 μ)
  set K : ℝ := |c₁| + |c₂| + |D₀| + ∑ μ, |D μ| with hK
  refine ⟨K, fun t _ x hx => ?_⟩
  have hsum : ∀ μ, |D μ| ≤ ∑ ν, |D ν| := fun μ =>
    Finset.single_le_sum (f := fun ν => |D ν|) (fun ν _ => abs_nonneg _)
      (Finset.mem_univ μ)
  have hnn : 0 ≤ ∑ ν, |D ν| := Finset.sum_nonneg fun ν _ => abs_nonneg _
  have hmid : ∀ (r : ℝ) (N : ℝ), N * Real.exp (min δ₁ δ₂ * |t|) ≤ r → r ≤ K →
      N ≤ K * Real.exp (-min δ₁ δ₂ * |t|) := by
    intro r N h hrK
    have := mul_le_mul_of_nonneg_right (h.trans hrK) (Real.exp_pos (-min δ₁ δ₂ * |t|)).le
    rwa [mul_assoc, ← Real.exp_add, show min δ₁ δ₂ * |t| + -min δ₁ δ₂ * |t| = 0 by ring,
      Real.exp_zero, mul_one] at this
  have hend : ∀ (c δ N : ℝ), min δ₁ δ₂ ≤ δ → |c| ≤ K → N ≤ c * Real.exp (-δ * |t|) →
      N ≤ K * Real.exp (-min δ₁ δ₂ * |t|) := by
    intro c δ N hδ hc h
    refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le).trans ?_)
    refine mul_le_mul hc (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      ((abs_nonneg c).trans hc)
    nlinarith [abs_nonneg t]
  by_cases hta : t ≤ a
  · obtain ⟨e1, e2⟩ := hc₁ t hta x hx
    have hc : |c₁| ≤ K := by rw [hK]; linarith [abs_nonneg c₂, abs_nonneg D₀]
    exact ⟨hend c₁ δ₁ _ (min_le_left _ _) hc e1,
      fun μ => hend c₁ δ₁ _ (min_le_left _ _) hc (e2 μ)⟩
  by_cases htb : b ≤ t
  · obtain ⟨e1, e2⟩ := hc₂ t htb x hx
    have hc : |c₂| ≤ K := by rw [hK]; linarith [abs_nonneg c₁, abs_nonneg D₀]
    exact ⟨hend c₂ δ₂ _ (min_le_right _ _) hc e1,
      fun μ => hend c₂ δ₂ _ (min_le_right _ _) hc (e2 μ)⟩
  have ht : t ∈ Icc a b := ⟨(not_le.1 hta).le, (not_le.1 htb).le⟩
  refine ⟨hmid _ _ (hD₀ t ht x hx) ?_, fun μ => hmid _ _ (hD μ t ht x hx) ?_⟩
  · rw [hK]; linarith [le_abs_self D₀, abs_nonneg c₁, abs_nonneg c₂]
  · rw [hK]; linarith [le_abs_self (D μ), hsum μ, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg D₀]

end GaugeAnalysis.WebProductCylinder

end
