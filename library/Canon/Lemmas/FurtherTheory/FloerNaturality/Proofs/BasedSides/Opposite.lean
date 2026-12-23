/-
Lemmas only: the opposite field of a height upside down.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node

/-!
# Fields upside down

The opposite of a pseudo-gradient is one of the negative height, cuts turn into their negatives,
and a linear zero of index `i` into one of index `n - i`.

## Main results

* `Canon.IsPseudoGradient.opposite`, `Canon.IsFlowCut.opposite`: the opposite field.
* `Canon.isLinearZero_opposite_iff`: its zeros.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The rate of the negative function along the opposite vector. -/
theorem differential_opposite (f : M → ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x (-v) = differential (𝓡 n) 𝓘(ℝ, ℝ) f x v := by
  have hd : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) f x := mfderiv_neg
  rw [hd, neg_apply, map_neg, neg_neg]

/-- The opposite field is a pseudo-gradient of the negative function. -/
theorem IsPseudoGradient.opposite (hX : IsPseudoGradient f X) :
    IsPseudoGradient (fun x => -f x) fun x => -X x where
  contMDiff_field := hX.contMDiff_field.neg_section
  eq_zero p hp := by rw [hX.eq_zero p (isCriticalPoint_neg_iff.1 hp), neg_zero]
  pos x hx := by
    rw [differential_opposite]
    exact hX.pos x fun hc => hx (isCriticalPoint_neg_iff.2 hc)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The opposite cut is crossed upwards by the opposite field. -/
theorem IsFlowCut.opposite (hh : IsFlowCut X h) : IsFlowCut (fun x => -X x) fun x => -h x where
  contMDiff := hh.contMDiff.neg
  pos x hx := by
    rw [differential_opposite]
    exact hh.pos x (neg_eq_zero.1 hx)

/-- A linear zero of the opposite field is one of the field, with complementary index. -/
theorem isLinearZero_opposite_iff {p : M} {i : ℕ} (hi : i ≤ n) :
    IsLinearZero (fun x => -X x) p i ↔ IsLinearZero X p (n - i) :=
  ⟨fun h => by simpa using h.neg, fun h => by simpa [Nat.sub_sub_self hi] using h.neg⟩

end Canon

end
