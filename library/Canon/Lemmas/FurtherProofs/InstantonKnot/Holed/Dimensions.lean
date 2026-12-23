/-
The dimensions of solutions over four-manifolds with flat slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FlatFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral

/-!
# Dimensions over four-manifolds with flat slices

Let the slices of a four-manifold with ends have parallel frames and no perturbation.  The
dimensions of all solutions with limits are the same modulo four.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.four_dvd_sub`: the theorem.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {A B : M → FormSpace} {d e : ℤ}

/-- **Over four-manifolds with flat slices** the dimensions are the same modulo four. -/
theorem QuaternionBundle.Ends.four_dvd_sub (hP : (P.family Unit).IsAdapted W)
    (hN : ∀ k, (N k).term.IsRegular) (h0 : ∀ k, (N k).term = 0) (hT : ∀ k, (N k).frame.IsParallel)
    (hA : A ∈ W.solutions P) (hB : B ∈ W.solutions P) (hd : P.problem.HasDimension ((), A) d)
    (he : P.problem.HasDimension ((), B) e) : 4 ∣ d - e := by
  have := Fintype.ofFinite κ
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨R', hR'⟩ := hP
  have key {A : M → FormSpace} {d : ℤ} (hA : A ∈ W.solutions P)
      (hd : P.problem.HasDimension ((), A) d) :
      ∃ (A₀ : M → FormSpace) (hA₀ : F.IsConnection A₀) (hb : ∃ K, ∀ x, ‖A₀ x‖ ≤ K)
        (a : ∀ k, {b // (N k).term.IsCritical b}) (R : ℝ), (∀ k t y, R < ε k * t →
          A₀ ((W.toEnd k).toEnd.map (t, y)) = liftForm ((a k).1 y)) ∧
            d = (P.sliceDeriv hA₀ hb hC 0).toLinearMap.index := by
    obtain ⟨x, hA, A₀, R, hA₀, hn, h⟩ := hA
    have hb := W.exists_norm_le hA₀ h
    have h0 : MemLp (P.problem.equation ((), A)) 2 T.volume := hA.equation_eq_zero ▸ .zero
    have h1 := W.hasDimension_of_memLp (P := P.family Unit) ⟨R', hR'⟩ hN hA₀ h hb hC hA.isField hn
      (fun _ => Matrix.PosDef.one) (F.theory.isCondition_of_subsingleton fun _ _ => ()) h0
    choose a ha hAa using h
    rw [add_sub_cancel_right] at h1
    exact ⟨A₀, hA₀, hb, a, R, hAa, hasDimension_eq hd h1⟩
  obtain ⟨A₀, hA₀, hb, a, r, ha, rfl⟩ := key hA hd
  obtain ⟨B₀, hB₀, hb', b, s, hs, rfl⟩ := key hB he
  have hm : max R' (max r s) ≤ max 1 (max R' (max r s)) := le_max_right _ _
  have h1 := W.isEndSystem.index_sliceDeriv_sub_eq_sum (Φ := W.toEnd) (P := P) (Q := P)
    (R := max 1 (max R' (max r s))) (by positivity)
    (fun k A hA t y ht => hR' k A hA t y (((le_max_left _ _).trans hm).trans_lt ht))
    (fun k A hA t y ht => hR' k A hA t y (((le_max_left _ _).trans hm).trans_lt ht)) hB₀ hA₀ hb' hb
    hC hC (fun k => (b k).2.1) (fun k => (a k).2.1)
    (fun k t y ht => hs k t y
      ((((le_max_right _ _).trans (le_max_right _ _)).trans hm).trans_lt ht))
    (fun k t y ht => ha k t y
      ((((le_max_left _ _).trans (le_max_right _ _)).trans hm).trans_lt ht))
    (fun k => hN k _ (b k).2) fun k => hN k _ (a k).2
  have h2 (k : κ) (S : SliceTerm (N k).bundle) (hS : S = 0) {X Y} (hX : (N k).bundle.IsConnection X)
      (hY : (N k).bundle.IsConnection Y) : ∃ m : ℤ, ε k * S.hessianFlow hX hY = 4 * m := by
    obtain ⟨m, hm⟩ := (hT k).four_dvd_hessianFlow hX hY
    rw [hS, hm]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
    · exact ⟨m, by simp [h]⟩
    · exact ⟨-m, by simp [h]⟩
  choose m hm using fun k => h2 k _ (h0 k) (b k).2.1 (a k).2.1
  refine ⟨∑ k, m k, Int.cast_injective (α := ℝ) ?_⟩
  push_cast
  rw [Finset.mul_sum]
  exact h1.trans (Finset.sum_congr rfl fun k _ => hm k)

end FurtherProofs.InstantonKnot
