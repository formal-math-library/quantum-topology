/-
Solutions in a slice of an orbifold with ends are near the critical connections of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Inequality

/-!
# Solutions in a slice and their limits

On a four-orbifold with cylindrical ends let a connection be equal to critical connections of the
slices far out.  The solutions in the slice through it which differ from it by a form in `L²` and in
`L⁴` are near these critical connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.add_mem_constant`: forms with compact support do
  not change the limits.
* `FurtherProofs.Orbifold.Perturbation.add_mem_near`: **the limits of solutions in a slice.**
-/

open scoped Topology
open Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace norm_le_sum_norm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {B : ∀ k, {B // (N k).term.IsCritical B}} {A a : M → FormSpace}

/-- **Forms with compact support** do not change the limits of a connection. -/
theorem QuaternionBundle.Ends.add_mem_constant (hA : A ∈ W.constant B) (ha : F.IsConnection a)
    (hc : HasCompactSupport a) : A + a ∈ W.constant B := by
  obtain ⟨hA, R, h⟩ := hA
  obtain ⟨S, hS⟩ := (hc.isCompact.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨hA.add ha, max R (max S 0), fun k t y ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ : R < ε k * t ∧ S < ε k * t ∧ 0 < ε k * t := by
    simpa only [max_lt_iff] using ht
  have h4 := W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map _).2 h3)
  have h5 : a ((W.endAt k).map (t, y)) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    ((hS (Set.mem_image_of_mem _ h)).trans_lt h2).ne h4
  rw [Pi.add_apply, h5, add_zero, h k t y h1]

variable [J.Boundaryless] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [Finite κ]

/-- **The limits of solutions in a slice.** -/
theorem Perturbation.add_mem_near (P : Perturbation F) (hA : A ∈ W.constant B) {L : ℝ}
    (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L) (ha : F.IsConnection a)
    (ha2 : MemLp a 2 T.volume) (ha4 : MemLp a 4 T.volume) (h : P.equation (A + a) = 0)
    (hc : F.IsCoclosed A a) : A + a ∈ W.near B := by
  have h1 : Tendsto a (cocompact M) (𝓝 0) := by
    obtain ⟨K, hK⟩ := (QuaternionBundle.Ends.isField_of_mem_constant hA).2
    refine W.isEndSystem.tendsto_cocompact_of_memLp (fun k => (W.endAt k).isIdentification) ha.1 ha4
      (R := 0) (B := 32 * K + 2 + (P.bound + 3 * L)) fun x _ =>
        (QuaternionBundle.norm_sum_valueSymbol_le hA.1 ha ((F.isCoclosed_iff hA.1 ha).1 hc x) (hK x)
          (L := P.bound + 3 * L) ?_).trans ?_
    · rw [eq_neg_of_add_eq_zero_left (congrFun h x)]
      refine norm_sub_le_of_le ((norm_neg _).trans_le
        (NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x (hA.1.add ha)))))
          ((norm_le_sum_norm _).trans ?_)
      rw [Fin.sum_univ_succ]
      refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => hL i x)).trans_eq ?_
      simp
    · have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 x)
      rw [add_mul _ (P.bound + 3 * L : ℝ)]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
        (by linarith [norm_nonneg (a x), sq_nonneg ‖a x‖]))
  obtain ⟨K, hK, h2⟩ := mem_cocompact.1 (h1.norm.eventually_lt_const (norm_zero.trans_lt one_pos))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  obtain ⟨hA, R, hAB⟩ := hA
  refine ⟨A, R, hA, ⟨?_, max 1 C, fun x => ?_⟩, hAB⟩
  · simpa only [Pi.add_apply, add_sub_cancel_left] using ha2
  · rw [Pi.add_apply, add_sub_cancel_left]
    by_cases hx : x ∈ K
    · exact (le_abs_self _).trans ((hC x hx).trans (le_max_right _ _))
    · exact (h2 hx : ‖a x‖ < 1).le.trans (le_max_left _ _)

end FurtherProofs.Orbifold
