/-
Sequences of a truncated tetrahedron converge or escape along an edge.
-/
import Canon.Lemmas.Hyperbolic.Turnover.ModelBody
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Escaping to an edge

In a truncated tetrahedron near the regular ideal octahedron a sequence has a subsequence that
converges, or along which the level of one pair of faces tends to zero.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_pair_faceCoord_le`.
* `UpperHalfSpace.TruncatedTetrahedron.exists_subseq_tendsto_or_pairLevel`.
-/

open Matrix Real Metric Filter
open scoped Topology

noncomputable section

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

variable (T : TruncatedTetrahedron) (hV : IsNearRegular T.vertexGram)
include hV

/-- Far out two of the face coordinates are small. -/
theorem exists_pair_faceCoord_le {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ T.body)
    (hS : 0 < ∑ i, T.faceCoord X i) :
    ∃ k l, k ≠ l ∧ T.faceCoord X k ≤ 25 / ∑ i, T.faceCoord X i ∧
      T.faceCoord X l ≤ 25 / ∑ i, T.faceCoord X i := by
  set u := T.faceCoord X with hu
  set S := ∑ i, u i with hSdef
  have hsmall : ∀ i, u i ≤ 25 / S ∨ 2 / 5 * S < u i := fun i => by
    refine or_iff_not_imp_right.2 fun h => ?_
    rw [not_lt] at h
    have h1 : 24 / 100 * (S - u i) - 26 / 100 * u i ≤ (T.vertexGram *ᵥ u) i := by
      rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hSdef,
        ← Finset.add_sum_erase _ u (Finset.mem_univ i), add_sub_cancel_left, Finset.mul_sum]
      have h2 : ∑ j ∈ Finset.univ.erase i, 24 / 100 * u j ≤
          ∑ j ∈ Finset.univ.erase i, T.vertexGram i j * u j :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hV.off (Finset.ne_of_mem_erase hj).symm).1 (hX j).1
      linarith [mul_le_mul_of_nonneg_right (hV.diag i).1 (hX i).1]
    have h3 : u i * (T.vertexGram *ᵥ u) i ≤ 1 := by
      rw [← T.faceCoord_quadratic X, dotProduct]
      exact Finset.single_le_sum (f := fun j => u j * (T.vertexGram *ᵥ u) j)
        (fun j _ => mul_nonneg (hX j).1 (hX j).2) (Finset.mem_univ i)
    rw [le_div_iff₀ hS]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hX i).1]
  have h4 : u 0 + u 1 + u 2 + u 3 = S := by rw [hSdef, Fin.sum_univ_four]
  rcases hsmall 0 with a | a <;> rcases hsmall 1 with b | b <;>
    rcases hsmall 2 with c | c <;> rcases hsmall 3 with d | d <;>
    first
      | exact ⟨0, 1, by decide, a, b⟩ | exact ⟨0, 2, by decide, a, c⟩
      | exact ⟨0, 3, by decide, a, d⟩ | exact ⟨1, 2, by decide, b, c⟩
      | exact ⟨1, 3, by decide, b, d⟩ | exact ⟨2, 3, by decide, c, d⟩
      | linarith [(hX 0).1, (hX 1).1, (hX 2).1, (hX 3).1]

/-- **A sequence converges or escapes along an edge.** -/
theorem exists_subseq_tendsto_or_pairLevel (X : ℕ → Hyperbolic.UpperHalfSpace)
    (hX : ∀ n, X n ∈ T.body) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∃ X₀ ∈ T.body, Tendsto (X ∘ φ) atTop (𝓝 X₀)) ∨
      ∃ k l, k ≠ l ∧ Tendsto (fun n => pairLevel (T.unitNormal k) (T.unitNormal l)
        (sheetVector (X (φ n)))) atTop (𝓝 0)) := by
  set S := fun n => ∑ i, T.faceCoord (X n) i with hSdef
  by_cases hb : Tendsto S atTop atTop
  · -- far out: one pair of faces infinitely often
    have hev : ∀ n, ∃ p : Fin 4 × Fin 4, p.1 ≠ p.2 ∧ (0 < S n →
        T.faceCoord (X n) p.1 ≤ 25 / S n ∧ T.faceCoord (X n) p.2 ≤ 25 / S n) := fun n => by
      by_cases h : 0 < S n
      · obtain ⟨k, l, hkl, hk, hl⟩ := T.exists_pair_faceCoord_le hV (hX n) h
        exact ⟨(k, l), hkl, fun _ => ⟨hk, hl⟩⟩
      · exact ⟨(0, 1), by decide, fun h' => absurd h' h⟩
    choose p hp hple using hev
    obtain ⟨⟨k, l⟩, hkl⟩ := Finite.exists_infinite_fiber p
    obtain ⟨φ, hφ, hφp⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, p (φ n) = (k, l) :=
      extraction_of_frequently_atTop
        (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hkl))
    refine ⟨φ, hφ, Or.inr ⟨k, l, by have := hp (φ 0); rwa [hφp] at this, ?_⟩⟩
    have hS' : Tendsto (fun n => S (φ n)) atTop atTop := hb.comp hφ.tendsto_atTop
    have h0 : Tendsto (fun n => 25 / S (φ n)) atTop (𝓝 0) := hS'.const_div_atTop 25
    have hev : ∀ᶠ n in atTop, 0 < S (φ n) := hS'.eventually_gt_atTop 0
    have hlim : ∀ i, i = k ∨ i = l →
        Tendsto (fun n => T.faceCoord (X (φ n)) i) atTop (𝓝 0) := fun i hi => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun n => (hX _ i).1) (hev.mono fun n hn => ?_)
      have h := hple (φ n) hn
      rw [hφp] at h
      rcases hi with rfl | rfl
      exacts [h.1, h.2]
    have hk := hlim k (Or.inl rfl)
    have hl := hlim l (Or.inr rfl)
    have h := ((hk.pow 2).add (hl.pow 2)).add
      (((hk.const_mul (2 * minkowskiPairing (T.unitNormal k) (T.unitNormal l))).mul hl))
    simpa [pairLevel, faceCoord] using h
  · -- bounded infinitely often
    rw [Filter.tendsto_atTop] at hb
    push Not at hb
    obtain ⟨M, hM⟩ := hb
    obtain ⟨φ₀, hφ₀, hφ₀M⟩ := extraction_of_frequently_atTop hM
    obtain ⟨o, s, hs0, hs, -, ho, -⟩ := T.exists_centre hV
    have hbd : ∀ n, X (φ₀ n) ∈ closedBall o (arcosh (max 1 (M * (3 / 4 * (54 / 100))))) := fun n => by
      rw [mem_closedBall, dist_comm, ← arcosh_cosh (dist_nonneg (x := o) (y := X (φ₀ n)))]
      refine (arcosh_le_arcosh (cosh_pos _) (by positivity)).2 (le_max_of_le_right ?_)
      rw [T.cosh_dist_eq_sum ho]
      refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul hs (T.row_sum_bounds hV i).2 (by linarith [(T.row_sum_bounds hV i).1])
          (by norm_num)) (hX _ i).1) ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hφ₀M n).le (by norm_num)
    obtain ⟨X₀, -, ψ, hψ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hbd
    exact ⟨φ₀ ∘ ψ, hφ₀.comp hψ, Or.inl ⟨X₀,
      T.isClosed_body.mem_of_tendsto hlim (Eventually.of_forall fun n => hX _), hlim⟩⟩

end UpperHalfSpace.TruncatedTetrahedron
