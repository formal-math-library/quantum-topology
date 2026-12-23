/-
Limits of trajectories after translations, near nondegenerate stationary pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Returning
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits after translations

Let trajectories for perturbations that converge be near finitely many nondegenerate stationary
pairs at all times which are far from finitely many.  Then their limits after translations, up to
gauge transformations, are flow lines between these pairs.

## Main result

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_isFlowLine`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FarTopology.InstantonClosed (exists_subseq_forall)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Sequences of times have a subsequence such that, for each of finitely many other sequences, the
distances are bounded or tend to infinity. -/
theorem exists_subseq_forall_le_abs {ι : Type*} [Finite ι] (σ : ℕ → ℝ) (τ : ι → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R, ∃ T, ∀ t, T ≤ |t| →
      ∀ᶠ n in atTop, ∀ i, R ≤ |σ (φ n) + t - τ i (φ n)| := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_forall (p := fun i φ =>
      (∃ S, ∀ᶠ n in atTop, |σ (φ n) - τ i (φ n)| ≤ S) ∨
        Tendsto (fun n => |σ (φ n) - τ i (φ n)|) atTop atTop)
    (fun i φ Φ ψ h hψ hΦ => h.imp
      (fun ⟨S, hS⟩ => ⟨S, by
        filter_upwards [hψ.eventually hS, hΦ] with n h1 h2
        rwa [h2]⟩)
      fun h => (h.comp hψ).congr' (hΦ.mono fun n hn => by simp only [Function.comp_apply, hn]))
    fun i φ hφ => by
      by_cases H : ∃ S, ∃ᶠ n in atTop, |σ (φ n) - τ i (φ n)| ≤ S
      · obtain ⟨S, hS⟩ := H
        obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop hS
        exact ⟨ψ, hψ, .inl ⟨S, .of_forall h⟩⟩
      · push Not at H
        exact ⟨id, strictMono_id, .inr (tendsto_atTop.2 fun S => (H S).mono fun n hn => hn.le)⟩
  refine ⟨φ, hφ, fun R => ?_⟩
  have h1 (i : ι) : ∃ T, ∀ t, T ≤ |t| → ∀ᶠ n in atTop, R ≤ |σ (φ n) + t - τ i (φ n)| := by
    rcases h i with ⟨S, hS⟩ | h
    · refine ⟨S + R, fun t ht => hS.mono fun n hn => ?_⟩
      have h2 := abs_sub_abs_le_abs_sub t (τ i (φ n) - σ (φ n))
      rw [abs_sub_comm (τ i (φ n))] at h2
      rw [show σ (φ n) + t - τ i (φ n) = t - (τ i (φ n) - σ (φ n)) by ring]
      linarith
    · refine ⟨0, fun t _ => (h.eventually_ge_atTop (R + |t|)).mono fun n hn => ?_⟩
      have h2 := abs_sub_abs_le_abs_sub (σ (φ n) - τ i (φ n)) (-t)
      rw [abs_neg, sub_neg_eq_add] at h2
      rw [show σ (φ n) + t - τ i (φ n) = σ (φ n) - τ i (φ n) + t by ring]
      exact (le_sub_iff_add_le.2 hn).trans h2
  choose T hT using h1
  cases nonempty_fintype ι
  refine ⟨∑ i, |T i|, fun t ht => eventually_all.2 fun i => hT i t ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |T i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ht))⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTame he u q)
  (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
  {G : Type*} {x : G → MonopoleFloer.Field Y} (hx : ∀ m, IsSmoothField (x m)) {ρ₀ : ℝ}
  (hρ₀ : ∀ y, IsStationary he u q y → ∀ m,
    IsNearPair he u 0 ρ₀ y (x m) → ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x m) {ρ : ℝ}
  (hρ : ρ < ρ₀) (hM : IsMorse he u q (nearPairs he u x ρ))
include hu hu0 hp hq hpq hx hρ₀ hρ hM

/-- **Limits after translations** of trajectories which are near nondegenerate stationary pairs at
all times far from finitely many are flow lines between these pairs. -/
theorem IsTameFamily.exists_subseq_isFlowLine {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsFlowOn he u (fun _ => p n) univ (z n)) {E : ℝ} (hE : ∀ n a b, a ≤ b →
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) {ι : Type*} [Finite ι]
    {τ : ι → ℕ → ℝ} {R : ℝ} (hR : ∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) →
      ∃ m, IsNearPair he u 0 ρ (z n s) (x m)) (σ : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ (m m' : G) (g₁ g₂ : Y → ℂ) (w : ℝ → MonopoleFloer.Field Y), g₁ ∈ gaugeGroup Y ∧
        g₂ ∈ gaugeGroup Y ∧
        IsFlowLine he u q (gaugeField he u g₁ (x m)) (gaugeField he u g₂ (x m')) w ∧
        TendsToPath e univ (fun n t => gaugeField he u (g n) (z (φ n) (σ (φ n) + t))) w := by
  obtain ⟨φ, hφ, hσ⟩ := exists_subseq_forall_le_abs σ τ
  obtain ⟨ψ, hψ, g, hg, w, hw, hwE, hlim⟩ := hp.exists_isFlowOn_univ hu hu0 hq hpq
    (l := φ) hφ.tendsto_atTop (E := E) (fun n => (hz (φ n)).1) (τ := fun n => σ (φ n))
    fun R hR => .of_forall fun n => ⟨(hz (φ n)).mono (subset_univ _), hE _ _ _
        (le_add_of_le_of_nonneg (sub_le_self _ hR) hR)⟩
  have hφψ := hφ.comp hψ
  obtain ⟨T, hT⟩ := hσ R
  have hzs (n : ℕ) : IsSmoothFamily (z (φ (ψ n))) := (hz (φ (ψ n))).1
  have hmem (t : ℝ) (ht : T ≤ |t|) : w t ∈ nearPairs he u x ρ := fun ρ' hρ' => by
    have h1 := TendsToPath.eventually_isNearPair hu hu0 (σ := fun n => σ (φ (ψ n)))
      (z := fun n => z (φ (ψ n))) hg hlim hzs hw.1 0 (sub_pos.2 hρ') t
    obtain ⟨n, h1, h2, h3⟩ := (h1.and ((hψ.tendsto_atTop.eventually (hT t ht)).and
      (hφψ.tendsto_atTop.eventually hR))).exists
    obtain ⟨m, hm⟩ := h3 _ h2
    have hs := isSmoothField_slice (hzs n) (σ (φ (ψ n)) + t)
    have hws := isSmoothField_slice hw.1 t
    exact ⟨m, (h1.trans hu hu0 hm hs hws (hx m)).mono le_rfl (le_sub_iff_add_le.1 le_rfl)⟩
  obtain ⟨m, g₁, hg₁, h1⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 hq hρ₀ hρ hM hw hwE
    (.inl rfl) univ_mem ((eventually_le_atBot (-|T|)).mono fun t ht => hmem t (by
      linarith [le_abs_self T, neg_abs_le t]))
  obtain ⟨m', g₂, hg₂, h2⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 hq hρ₀ hρ hM hw hwE
    (.inr rfl) univ_mem ((eventually_ge_atTop |T|).mono fun t ht => hmem t (
      (le_abs_self T).trans (ht.trans (le_abs_self t))))
  exact ⟨φ ∘ ψ, hφψ, g, hg, m, m', g₁, g₂, w, hg₁, hg₂,
    ⟨hw.1, fun t => hw.2 t (mem_univ t), h1, h2⟩, hlim⟩

end FurtherProofs.MonopoleKnot
