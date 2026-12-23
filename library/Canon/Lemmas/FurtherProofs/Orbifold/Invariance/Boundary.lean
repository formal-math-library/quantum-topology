/-
The points at the boundary of a family of dimension one cancel, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.LevelNumber

/-!
# The boundary of a family of dimension one over orbifolds

Let the solutions of a problem form a curve, and let finitely many conditions `b i` be such that at
most one of them comes near its value `r i` at a time.  If the part of the curve on which no
condition exceeds its value is compact, the signed numbers of its boundary points add up to zero.

## Main result

* `FurtherProofs.Orbifold.Problem.HasSlices.sum_number_level_eq_zero`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (Invariance.IsRegular)

noncomputable section

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {P : Problem 𝒯 Λ Φ} {X Y S G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : SliceSpaces 𝒯 Λ X Y} [PseudoEMetricSpace S]
  [Group G] [MulAction G S] {f : S → Λ × (M → V)} {K : Set (Λ × (M → V))}
  {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ) → ℤ}

namespace HasSlices

variable (h : P.HasSlices W K G f)
include h

omit [I.Boundaryless] in
/-- Equivalent solutions on a level of a condition have the same sign. -/
theorem sgn_eq {u : Λ → (M → V) → ℝ} (hu : 𝒯.IsCondition u)
    (hG : ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f sgn g a b r) {e : ℝ}
    {z z' : Λ × (M → V)} (hz : z ∈ (P.level u e).solutions K)
    (hz' : z' ∈ (P.level u e).solutions K) (h1 : z.1 = z'.1) (h2 : 𝒯.IsGaugeEquivalent z.2 z'.2)
    (he : (P.level u e).IsRegular z) :
    sgn z ((P.level u e).linearization z) = sgn z' ((P.level u e).linearization z') := by
  obtain ⟨l, hl⟩ := h.exists_isLinearization hu
  have hmem {z} (hz : z ∈ (P.level u e).solutions K) : ∃ y, f y = z := by
    have h3 := (mem_solutions_level.1 hz).1
    rw [← h.range_eq] at h3
    exact h3
  obtain ⟨y, rfl⟩ := hmem hz
  obtain ⟨y', rfl⟩ := hmem hz'
  obtain ⟨g, rfl⟩ := h.exists_smul_eq_iff.2 ⟨h1, h2⟩
  obtain ⟨L, hL, hi⟩ := he
  rw [← (hl y e).eq hL] at hi
  rw [(hl y e).linearization_eq, (hl _ e).linearization_eq]
  obtain ⟨a, b, r, h'⟩ := hG g
  exact (h'.sgn_eq (hl y 0) hi (fun _ => rfl) (h'.withCondition_apply (fun y => hl y 0) y)).symm

variable [FiniteDimensional ℝ Λ] [CompleteSpace Φ] [SigmaCompactSpace M] [T2Space M]
  [IsIsometricSMul G S] [CompleteSpace X] [CompleteSpace Y] {ι : Type*} [Fintype ι]
  {b : ι → Λ → (M → V) → ℝ} {r : ι → ℝ}

omit [SigmaCompactSpace M] [T2Space M] in
/-- **The points at the boundary of a family of dimension one cancel.**  At most one of the
conditions `b i` comes near its value `r i` at a time.  The solutions at which no condition exceeds
its value are compact modulo the group, and there the linearised problem is onto with a kernel of
dimension one. -/
theorem sum_number_level_eq_zero (hb : ∀ i, 𝒯.IsCondition (b i))
    (hd : ∀ z ∈ P.solutions K, ∀ i, r i - 1 ≤ b i z.1 z.2 → ∀ j ≠ i, b j z.1 z.2 < r j - 1)
    (hsgn : ∀ u, 𝒯.IsCondition u → (P.level u 0).IsSign f sgn)
    (hG : ∀ u, 𝒯.IsCondition u → ∀ g : G, ∃ a b r, (P.level u 0).IsEquivariant W f sgn g a b r)
    (hreg : ∀ y, (∀ i, b i (f y).1 (f y).2 ≤ r i) → Invariance.IsRegular (P.linearization (f y)))
    (hcompact : ∀ y : ℕ → S, (∀ n i, b i (f (y n)).1 (f (y n)).2 ≤ r i) →
      ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hr : ∀ i, ∀ z ∈ (P.level (b i) (r i)).solutions K, (P.level (b i) (r i)).IsRegular z) :
    ∑ i, (P.level (b i) (r i)).number K sgn = 0 := by
  have hmem {z} (hz : z ∈ P.solutions K) : ∃ y, f y = z := by
    rwa [← h.range_eq] at hz
  refine Problem.sum_number_level_eq_zero hb hd
    (C := fun z => (∀ n, Invariance.IsRegular (P.linearization (z n))) ∧
      ∀ y : ℕ → S, (∀ n, f (y n) = z n) →
        ∃ (z₀ : S) (g : ℕ → G), Tendsto (fun n => g n • y n) atTop (𝓝 z₀))
    (fun u hu hu0 hC hu1 => ?_) (fun z hz => ?_) hr
    (fun i z hz z' hz' h1 h2 => h.sgn_eq (hb i) (hG _ (hb i)) hz hz' h1 h2 (hr i z hz))
    fun i => h.finite_quotient_level (hb i) (fun y hy => hcompact y fun n j => ?_) (hr i)
  · have h0 (z) : z ∉ (P.level u (-1)).solutions K := fun hz => by
      linarith [(mem_solutions_level.1 hz).2, hu0 z.1 z.2]
    rw [← h.number_level_eq hu (hsgn u hu) (hG u hu) (by norm_num : (-1 : ℝ) ≤ 1) (fun y hy => ?_)
      (fun y hy => ?_) (fun z hz => absurd hz (h0 z)) hu1]
    · have : IsEmpty (Quotient ((P.level u (-1)).setoid K)) := ⟨fun c => h0 _ c.out.2⟩
      exact finsum_of_isEmpty _
    · obtain ⟨ψ, -, h1, -⟩ := hC (fun _ => f y) fun _ => ⟨h.mem_solutions y, hy.2⟩
      exact h1 0
    · obtain ⟨ψ, hψ, -, h1⟩ := hC (fun n => f (y n)) fun n => ⟨h.mem_solutions _, (hy n).2⟩
      obtain ⟨z₀, g, h2⟩ := h1 (y ∘ ψ) fun _ => rfl
      exact ⟨z₀, ψ, g, hψ, h2⟩
  · choose y hy using fun n => hmem (hz n).1
    have h1 (n i) : b i (f (y n)).1 (f (y n)).2 ≤ r i := by
      rw [hy]
      exact (hz n).2 i
    obtain ⟨z₀, φ, g, hφ, h2⟩ := hcompact y h1
    refine ⟨φ, hφ, fun n => ?_, fun x hx => ?_⟩
    · rw [Function.comp_apply, ← hy]
      exact hreg _ (h1 _)
    · choose g' hg' using fun n => h.exists_smul_eq ((hx n).trans (hy (φ n)).symm)
      exact ⟨z₀, fun n => g n * g' n, by simpa only [mul_smul, hg'] using h2⟩
  · rcases eq_or_ne j i with rfl | hj
    · exact (hy n).le
    · linarith [hd _ (h.mem_solutions (y n)) i (by linarith [hy n]) j hj]

end HasSlices

end FurtherProofs.Orbifold.Problem
