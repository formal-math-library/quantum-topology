/-
Holes of a cylinder which the loops of a slice term avoid.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopSum
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapEnergy

/-!
# Holes off the loops

A sum of terms of layers of loops off `V` only depends on the connection off `V`.  So a set of
points of the cylinder whose projection lies well inside `V` is a hole for this term.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.toFun_congr`
* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.isHole`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm.IsLoopSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {G : Type*} [Group G] [Finite G] [MulAction G N]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {ht : IsTwist f q} {V : Set N} {S : SliceTerm hf q}

/-- **The term only depends on the connection off `V`.** -/
theorem toFun_congr (hS : S.IsLoopSum ht V) {A A' : Fin 3 → N → ℍ[ℝ]}
    (h : ∀ i, ∀ y ∉ V, A i y = A' i y) : S.toFun A = S.toFun A' := by
  induction hS with
  | @loops F _ _ c D K b k r W f' hf' hT hc hW hV v S hS =>
    set L := hc.loopLayer hf' (ht.of_frameMatrix hT) hW
    funext i y
    rw [hS.toFun_eq, hS.toFun_eq, LoopLayer.term, LoopLayer.term, if_pos rfl, if_pos rfl]
    by_cases hy : L.weight y = 0
    · rw [hy, zero_smul, zero_smul]
    · have hy' : y ∈ L.region := by_contra fun h => hy (L.weight_eq_zero h)
      have h1 : L.along (fun i y => ∑ m, frameMatrix hf f' y i m • A m y) y =
          L.along (fun i y => ∑ m, frameMatrix hf f' y i m • A' m y) y := funext fun s => by
        have h2 : L.flow s y ∉ V := fun h2 => hy ((L.weight_flow s hy').symm.trans (hV _ h2))
        simp only [LoopLayer.along, h _ _ h2]
      rw [LoopLayer.holonomy, LoopLayer.holonomy, h1]
  | zero => rfl
  | add _ _ h1 h2 => exact congrArg₂ (· + ·) h1 h2
  | congr _ h1 _ h2 => rw [h1, h2]

/-- **Holes off the loops.** -/
theorem isHole (hS : S.IsLoopSum ht V) (hV : IsOpen V) (hVG : ∀ (g : G), ∀ y ∈ V, g • y ∈ V)
    {W : Set N} (hW : closure W ⊆ V) (hWG : ∀ (g : G), ∀ y ∈ W, g • y ∈ W) {O : Set (ℝ × N)}
    (hO : MeasurableSet O) (h : ∀ p ∈ O, |p.1| ≤ 1 / 2 ∧ p.2 ∈ W) : S.IsHole O where
  measurableSet := hO
  abs_le p hp := (h p hp).1
  toFun_eq_zero A p hp i := hS.toFun_eq_zero A i (hW (subset_closure (h p hp).2))
  exists_cutoff := by
    cases nonempty_fintype G
    obtain ⟨χ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) J isClosed_closure
      hV.isClosed_compl (disjoint_compl_right.mono_left hW)
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine ⟨fun y => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, χ (g • y),
      contMDiff_const.mul (ContMDiff.sum fun g _ => χ.contMDiff.comp (ht.contMDiff_smul g)),
      fun g y => ?_, fun y => ⟨?_, ?_⟩, fun p hp => ?_, fun A A' hA => hS.toFun_congr fun i y hy =>
        hA i y ?_⟩
    · simp only [← mul_smul]
      rw [Fintype.sum_equiv (Equiv.mulRight g) (fun k => χ ((k * g) • y)) (fun k => χ (k • y))
        fun k => rfl]
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => (h01 _).1)
    · rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun g _ => (h01 _).2).trans_eq (by simp)
    · beta_reduce
      rw [Finset.sum_eq_zero fun g _ => h0 (subset_closure (hWG g _ (h p hp).2)), mul_zero]
    · have h2 : ∀ g : G, χ (g • y) = 1 := fun g =>
        h1 fun h2 => hy (by simpa using hVG g⁻¹ _ h2)
      simp [h2, hG]

end FurtherProofs.PropertyP.SliceTerm.IsLoopSum
