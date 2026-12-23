/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FockGoncharov.Lamination.Coordinates
import Canon.Lemmas.Surface.IdealTriangulation.SmoothFlips
import Canon.Lemmas.Surface.NormalCurve.Flip.EdgeNumbers
import Canon.Lemmas.Surface.NormalSign.FaceSign

/-!
# The coordinates of a lamination under a diagonal exchange

The coordinates of a rational `A`-lamination depend on the ideal triangulation. When the diagonal of
a square is replaced by the other one, the coordinates of the other edges do not change. The sum of
the coordinates of the two diagonals is the maximum of the two sums of the coordinates of opposite
sides of the square. This is the tropical form of the exchange relation of the lambda lengths.

## Main statements

* `FockGoncharov.ALamination.coord_eq_of_edgeSet_eq`: the coordinates at common edges of two ideal
  triangulations.
* `FockGoncharov.ALamination.coord_diagonalExchange`: the coordinate of the new diagonal.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam lam' : Surface.IdealTriangulation S F E}
  [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The curves of a normal curve system are homotopic to the curves of a normal curve system of any
other ideal triangulation. -/
theorem _root_.Surface.IdealTriangulation.IsNormalSystem.exists_loopHomotopic
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : lam.IsNormalSystem γ) : ∃ γ' : Fin n → ℝ → S, lam'.IsNormalSystem γ' ∧
      ∀ i, Surface.LoopHomotopic (γ i) (γ' i) := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  exact exists_isNormalSystem_loopHomotopic h' hγ.toIsCurveSystem <|
    hγ.toIsCurveSystem.not_nullHomotopic o ⟨n, fun i => range (γ i), fun i =>
      ⟨hγ.isSmoothSimpleClosedCurve i, hγ.not_boundsSmoothDisk_range h i⟩,
      hγ.pairwise_disjoint_range, rfl⟩

/-- The edge numbers of a curve at common edges of two ideal triangulations. -/
theorem edgeNumber_eq_of_edgeSet_eq (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    {C : Set E} (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (hC' : ∀ g l l', lam'.side g l ∉ C → lam'.side g l' ∉ C → l = l')
    (hl : ∀ e ∈ C, lam'.edgeSet e = lam.edgeSet e) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : lam.IsNormalSystem γ) (i : Fin n) {e : E} (he : e ∈ C) :
    edgeNumber lam' (γ i) e = edgeNumber lam (γ i) e := by
  obtain ⟨γ', hγ', hH⟩ := hγ.exists_loopHomotopic h h'
  obtain ⟨m, t, f, a, b, y, hc⟩ := (hγ.isEdgeTransverse i).exists_isCutStructure h
    (hγ.contMDiff i) (hγ.periodic i) (hγ.exists_mem_edgeSet i)
  obtain ⟨m', t', f', a', b', y', hc'⟩ := (hγ'.isEdgeTransverse i).exists_isCutStructure h'
    (hγ'.contMDiff i) (hγ'.periodic i) (hγ'.exists_mem_edgeSet i)
  rw [edgeNumber_congr h' (hH i).unorientedHomotopic, edgeNumber_eq_ncard h' hγ',
    edgeNumber_eq_ncard h hγ]
  exact hc.ncard_inter_edgeSet_eq (hc.a_ne_b (hγ.hasNoReturn i)) hC
    (fun p _ => lam.exists_isMate_of_boundaryless p) (hγ.contMDiff i).continuous (hγ.periodic i)
    (fun s s' hs => (hγ.eq_imp i i s s' hs).2) hl hc' (hc'.a_ne_b (hγ'.hasNoReturn i)) hC'
    (hγ'.contMDiff i).continuous (hγ'.periodic i) (fun s s' hs => (hγ'.eq_imp i i s s' hs).2)
    (hH i) he

section Exchange

variable [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The edge numbers of a normal curve system at the two diagonals of a square.** -/
theorem sum_edgeNumber_eq (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (hx : lam.IsDiagonalExchange lam' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : lam.IsNormalSystem γ) :
    ∑ i, edgeNumber lam (γ i) (lam.side f₁ k₁) + ∑ i, edgeNumber lam' (γ i) (lam.side f₁ k₁) =
      max (∑ i, edgeNumber lam (γ i) (lam.side f₁ (k₁ + 1)) +
          ∑ i, edgeNumber lam (γ i) (lam.side f₂ (k₂ + 1)))
        (∑ i, edgeNumber lam (γ i) (lam.side f₁ (k₁ + 2)) +
          ∑ i, edgeNumber lam (γ i) (lam.side f₂ (k₂ + 2))) := by
  obtain ⟨γ', hγ', hH⟩ := hγ.exists_loopHomotopic h h'
  choose m t f a b y hcs using fun i =>
    (hγ.isEdgeTransverse i).exists_isCutStructure h (hγ.contMDiff i) (hγ.periodic i)
      (hγ.exists_mem_edgeSet i)
  choose m' t' f' a' b' y' hcs' using fun i =>
    (hγ'.isEdgeTransverse i).exists_isCutStructure h' (hγ'.contMDiff i) (hγ'.periodic i)
      (hγ'.exists_mem_edgeSet i)
  have h1 (i : Fin n) := hx.exists_ncard_eq hf (fun p _ => lam.exists_isMate_of_boundaryless p)
    (hcs i) ((hcs i).a_ne_b (hγ.hasNoReturn i)) (hγ.contMDiff i).continuous (hγ.periodic i)
    (fun s s' hs => (hγ.eq_imp i i s s' hs).2) (hcs' i) ((hcs' i).a_ne_b (hγ'.hasNoReturn i))
    (hγ'.contMDiff i).continuous (hγ'.periodic i) (fun s s' hs => (hγ'.eq_imp i i s s' hs).2) (hH i)
  simp only [← edgeNumber_eq_ncard h hγ, ← edgeNumber_eq_ncard h' hγ',
    ← edgeNumber_congr h' (hH _).unorientedHomotopic] at h1
  choose A B hA hB hA' hB' using h1
  have hA := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hA i
  have hB := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hB i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hA hB
  -- the square is not crossed in both directions
  have hcut (i : Fin n) (j : ℤ) := hγ.ncard_add_ncard_le hcs hf hx.2.1 (i := i) (j := j)
  have hcut' (i : Fin n) (j : ℤ) := hγ.ncard_add_ncard_le hcs hf.symm hx.2.1.symm (i := i) (j := j)
  simp only [hγ.ncard_eq_sum h] at hcut hcut'
  by_cases h4 : ∑ i, A i = 0
  · rw [hA, h4, mul_zero, add_zero, max_eq_left (by omega)]
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
    have h5 : ∑ i, edgeNumber lam (γ i) (lam.side f₁ (k₁ + 1)) +
          ∑ i, edgeNumber lam (γ i) (lam.side f₂ (k₂ + 1)) ≤
        ∑ i, edgeNumber lam (γ i) (lam.side f₁ (k₁ + 2)) +
          ∑ i, edgeNumber lam (γ i) (lam.side f₂ (k₂ + 2)) := by
      obtain ⟨j, hj, h5 | h5⟩ := hA' i hi
      · exact (hcut i j hj).1 h5
      · have := (hcut' i j (hj.trans hx.2.1)).1 h5
        omega
    have h6 : ∑ i, B i = 0 := by
      by_contra h6
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h6
      obtain ⟨j, hj, h7 | h7⟩ := hB' i hi
      · exact ((hcut i j hj).2 h7).not_ge h5
      · have := (hcut' i j (hj.trans hx.2.1)).2 h7
        omega
    rw [hB, h6, mul_zero, add_zero, max_eq_right h5]

end Exchange

namespace ALamination

open WeightedCurves

/-- **The coordinates at common edges.** The coordinates of a lamination at the edges in `C` are the
same for any two ideal triangulations that have these edges in common, if every face has at most one
side off `C`. -/
theorem coord_eq_of_edgeSet_eq (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    {C : Set E} (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (hC' : ∀ g l l', lam'.side g l ∉ C → lam'.side g l' ∉ C → l = l')
    (hl : ∀ e ∈ C, lam'.edgeSet e = lam.edgeSet e) {L L' : WeightedCurves S} (hL : L.IsTaut lam)
    (hL' : L'.IsTaut lam') (he : mk L = mk L') {e : E} (hC'' : e ∈ C) :
    L'.coord lam' e = L.coord lam e := by
  rw [hL.coord_eq h, hL'.coord_eq h', ← sum_eq_of_mk_eq he fun γ γ' hγ =>
    congrArg Nat.cast (edgeNumber_congr h' hγ e)]
  simp only [edgeNumber_eq_of_edgeSet_eq h h' hC hC' hl (hL.isNormalSystem o) _ hC'']

variable [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The coordinates of a lamination under a diagonal exchange.** The sum of the coordinates of the
two diagonals of a square is the greater of the two sums of the coordinates of opposite sides. -/
theorem coord_diagonalExchange [ConnectedSpace S] (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (hx : lam.IsDiagonalExchange lam' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    {L L' : WeightedCurves S} (hL : L.IsTaut lam) (hL' : L'.IsTaut lam') (he : mk L = mk L') :
    L'.coord lam' (lam.side f₁ k₁) =
      max (L.coord lam (lam.side f₁ (k₁ + 1)) + L.coord lam (lam.side f₂ (k₂ + 1)))
        (L.coord lam (lam.side f₁ (k₁ + 2)) + L.coord lam (lam.side f₂ (k₂ + 2))) -
      L.coord lam (lam.side f₁ k₁) := by
  have := lam.finite_faces
  have : Finite lam.Vertex := inferInstanceAs (Finite (Quot _))
  have := Fintype.ofFinite lam.Vertex
  obtain ⟨ℓ, hℓ, hper, hloops⟩ := exists_holeLoops h
  obtain ⟨d, hd, hz⟩ := exists_nat_mul_eq_int L.weight
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  choose z hz using hz
  obtain ⟨n₀, hn⟩ := (L.scale d hd').exists_isNormalSystem_add h hper hloops z hz
  let N (e : E) (γ : ℝ → S) : ℚ := edgeNumber lam γ e
  let N' (γ : ℝ → S) : ℚ := edgeNumber lam' γ (lam.side f₁ k₁)
  have hN (e : E) (γ γ' : ℝ → S) (hγ : UnorientedHomotopic γ γ') : N e γ = N e γ' :=
    congrArg Nat.cast (edgeNumber_congr h hγ e)
  have hN' (γ γ' : ℝ → S) (hγ : UnorientedHomotopic γ γ') : N' γ = N' γ' :=
    congrArg Nat.cast (edgeNumber_congr h' hγ _)
  -- the curves together with `n` loops around every hole
  have key (n : ℕ) (hn₀ : n₀ ≤ n) :
      2 * d * L'.coord lam' (lam.side f₁ k₁) + n * ∑ v, N' (ℓ v) +
          (2 * d * L.coord lam (lam.side f₁ k₁) + 2 * n) =
        2 * d * max (L.coord lam (lam.side f₁ (k₁ + 1)) + L.coord lam (lam.side f₂ (k₂ + 1)))
          (L.coord lam (lam.side f₁ (k₁ + 2)) + L.coord lam (lam.side f₂ (k₂ + 2))) + 4 * n := by
    obtain ⟨m, η, hη, hs⟩ := hn n hn₀
    have hscale (N : (ℝ → S) → ℚ) : ∑ i, (L.scale d hd').weight i * N ((L.scale d hd').curve i) =
        d * ∑ i, L.weight i * N (L.curve i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have h₁ (e : E) : ∑ j, N e (η j) = 2 * d * L.coord lam e + 2 * n := by
      have h2 : ∑ v, N e (ℓ v) = 2 := by
        dsimp only [N]
        exact_mod_cast hℓ e
      rw [hs _ (hN e), hscale, hL.coord_eq h, h2]
      ring
    have h₂ : ∑ j, N' (η j) = 2 * d * L'.coord lam' (lam.side f₁ k₁) + n * ∑ v, N' (ℓ v) := by
      rw [hs _ hN', hscale, hL'.coord_eq h', sum_eq_of_mk_eq he hN']
      ring
    have h₅ : ∑ j, N (lam.side f₁ k₁) (η j) + ∑ j, N' (η j) =
        max (∑ j, N (lam.side f₁ (k₁ + 1)) (η j) + ∑ j, N (lam.side f₂ (k₂ + 1)) (η j))
          (∑ j, N (lam.side f₁ (k₁ + 2)) (η j) + ∑ j, N (lam.side f₂ (k₂ + 2)) (η j)) := by
      dsimp only [N, N']
      exact_mod_cast sum_edgeNumber_eq h h' hx hf hη
    rw [← h₁, ← h₂, add_comm, h₅, h₁, h₁, h₁, h₁, mul_max_of_nonneg _ _ (by positivity),
      ← max_add_add_right]
    congr 1 <;> ring
  have h₁ := key n₀ le_rfl
  have h₂ := key (n₀ + 1) n₀.le_succ
  push_cast at h₂
  have h₄ : ∑ v, N' (ℓ v) = 2 := by linear_combination h₂ - h₁
  rw [h₄] at h₁
  exact mul_left_cancel₀ (mul_pos two_pos hd').ne' (by linear_combination h₁)

end ALamination

end FockGoncharov
