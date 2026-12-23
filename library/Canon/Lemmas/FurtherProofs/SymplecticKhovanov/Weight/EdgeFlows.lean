/-
The flows of the necks at the two points of the edges of the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EdgeValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFlow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalRegular

/-!
# The flows at the edges

The discs over the bigon along which the degree falls by little take, at a point of an edge, values
on countably many curves.  So the function and the flow of a neck at this point can be chosen with
larger values at all critical points but one.  The flow does not move the planes near a point
between the shifted cross and the line `x + y = 0`.

## Main results

* `SymplecticKhovanov.IsShiftedPair.exists_isNeckFlow`: the flows at the two points.
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer Metric FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- The shifted cross and the line `x + y = 0` do not pass near a point between them. -/
theorem quarter_lt_dist {ζ : ℂ} (h : ζ ∈ diagonalShift 1 '' cross ∨ ζ.re + ζ.im = 0) :
    1 / 4 < dist ζ (-((1 / 4 : ℝ) * (1 + Complex.I))) := by
  have key : 1 / 16 < (ζ.re + 1 / 4) ^ 2 + (ζ.im + 1 / 4) ^ 2 := by
    rcases h with ⟨w, hw, rfl⟩ | h
    · rw [re_diagonalShift, im_diagonalShift]
      have h0 := Real.smoothTransition.nonneg (9 - (w.re - w.im) ^ 2)
      have h1 := Real.smoothTransition.le_one (9 - (w.re - w.im) ^ 2)
      have h2 : (w.re - w.im) ^ 2 ≤ 8 → Real.smoothTransition (9 - (w.re - w.im) ^ 2) = 1 :=
        fun h => Real.smoothTransition.one_of_one_le (by linarith)
      rcases mul_eq_zero_or_of_mem_cross hw with h3 | h3
      · rcases le_or_gt ((w.re - w.im) ^ 2) 8 with h4 | h4
        · rw [h2 h4]
          nlinarith [sq_nonneg (w.re + w.im - 3 / 2), sq_nonneg (w.re + w.im)]
        · generalize Real.smoothTransition (9 - (w.re - w.im) ^ 2) = g at h0 h1
          nlinarith [sq_nonneg (w.re + w.im - 2 * g + 1 / 2)]
      · rw [h2 (by nlinarith [sq_nonneg (w.re + w.im)])]
        nlinarith [sq_nonneg (w.re - 1 / 2), sq_nonneg w.im, sq_nonneg (w.im - 1 / 2)]
    · nlinarith [sq_nonneg (ζ.re - ζ.im)]
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num
  nlinarith

variable {n N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] {ι : M → Slice n} {s : ℝ}

/-- **The flows of the two necks**, for the values of the discs over the bigon at the points of the
edges. -/
theorem IsShiftedPair.exists_isNeckFlow (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    {hι : IsKahlerEmbedding (d := 2 * n) ι} (hY : range ι = fibre n μ) {hs : 0 < s} {L₀ : Set M}
    {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg) {r₁ : ℝ}
    (hV : IsEvenLagrangian (range ι) (fibreVolume n) (planesEmbedding s N ι '' V) 1 r₁)
    (hL : IsEvenLagrangian (range ι) (fibreVolume n)
      (planesEmbedding s N ι '' (L₀ ×ˢ antidiagonal N)) Complex.I r₁)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((M × (Fin N → ℂ)) × PlanePair)}
    (hC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg) A)
    {ν : Type} [Finite ν]
    {H : ν → PointCondition (2 * n + N + (1 + 1)) ((M × (Fin N → ℂ)) × PlanePair)} {c : ν → ℂ}
    (hcl : ∀ k, IsClosed ((H k).fibre (c k)))
    (hc : ∀ k, (H k).IsRegularValue 4 (restingSet (L₀ ×ˢ antidiagonal N))
      (movingSet (fun _ => id) V) A (c k)) :
    (∀ x y u k s, IsDiscBetween (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V) A
      x y u → stripForm u (1 / 2, s) ∈ (H k).fibre (c k) →
        2 ≤ suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y) ∧
    ∀ b : Bool, IsCompact (edgeValues (restingSet (L₀ ×ˢ antidiagonal N))
        (movingSet (fun _ => id) V) A (suspendedDegree fun _ => deg) (⋃ k, (H k).fibre (c k))
          (if b then 1 else 0, 0)) ∧
      ∃ (H' : PlaneSpace (Slice n) N → ℝ) (P : Set (PlaneSpace (Slice n) N))
        (k : PlaneSpace (Slice n) N → ℕ) (C : Set M) (R : ℝ)
        (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)) (Y : M × (Fin N → ℂ) → Fin (2 * n + N) → ℂ)
        (q₀ : M × (Fin N → ℂ)) (m δ : ℝ), r₁ ≤ s * R ∧
          IsNeckFlow μ ι s (if b then L₀ ×ˢ antidiagonal N else V)
            (edgeValues (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V) A
              (suspendedDegree fun _ => deg) (⋃ k, (H k).fibre (c k)) (if b then 1 else 0, 0))
            (ball (-((1 / 4 : ℝ) * (1 + Complex.I))) (1 / 8)) H' P k C R F Y q₀ m δ := by
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have := hι'.1.isEmbedding.secondCountableTopology
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K, hK⟩ := hC.exists_isConfinedPair
  have hreg := hC.hasIndices.hasRegularDiscs (p := 4)
    (isAlmostComplexPath_complexStructurePath_suspension hι')
      (isStraightPair_planes hP.isStraightPair) hC.isTamedPath (by norm_num) (by norm_num)
  have key (b : Bool) := hK.edgeValues (by norm_num) (by norm_num) hreg hcl hc
    (b := (if b then 1 else 0, 0)) (by cases b <;> simp [HeegaardFloer.strip])
    (hι'.1.contMDiff.comp (contMDiff_fst.comp contMDiff_ofJoined))
  refine ⟨(key false).2.2, fun b => ⟨(key b).1, ?_⟩⟩
  obtain ⟨hG, ⟨γ, hγ, hγG⟩, -⟩ := key b
  have h1 : IsEvenLagrangian (range ι) (fibreVolume n)
      (planesEmbedding s N ι '' if b then L₀ ×ˢ antidiagonal N else V) (if b then Complex.I else 1)
        r₁ := by
    cases b
    exacts [hV, hL]
  obtain ⟨H', P, k, C, R, F, Y, q₀, m, δ, hR, hF⟩ := h1.exists_isNeckFlow hn hμ hι hY hs hG
    (by
      rintro _ ⟨x, y, u, hu, -, rfl, -⟩
      cases b
      · obtain ⟨-, -, m, hm, hmu⟩ := StripDisc.stripForm_mem_of_zero hu.isWhitneyDisk 0
        exact hmu ▸ hm
      · exact (StripDisc.stripForm_mem_of_one hu.isWhitneyDisk 0).1) hγ (by
      rintro _ ⟨x, y, u, hu, hu0, rfl, hN⟩
      exact hγG x y u hu hu0 (by simpa using hN)) (c := -((1 / 4 : ℝ) * (1 + Complex.I)))
    (ρ := 1 / 8) (by norm_num) (fun p hp k =>
      (by norm_num : 2 * (1 / 8 : ℝ) = 1 / 4).trans_lt (quarter_lt_dist (by
        cases b
        exacts [.inl (hP.mem_cross p hp k), .inr (hp.2 k)]))) (r₁ / s)
  exact ⟨H', P, k, C, R, F, Y, q₀, m, δ, (div_le_iff₀' hs).1 hR, hF⟩

end SymplecticKhovanov
