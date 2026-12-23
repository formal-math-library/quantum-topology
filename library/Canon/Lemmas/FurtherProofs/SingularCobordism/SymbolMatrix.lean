/-
The symbol of the linearised equations over a cobordism on the differential of the time.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# The symbol on the differential of the time

An almost complex structure acts on the values of the linearised equations over a cobordism by the
symbol of these equations on the differential of the time.  The symbol is invertible, and its
coefficients are smooth where the metric is.  So the action has smooth coefficients.

## Main results

* `SingularInstanton.det_symbolMatrix_ne_zero`: **the symbol is invertible**.
* `FurtherProofs.Orbifold.IsCobordism.isSmoothOver_valueStructure`: the matrices of the action.
-/

open scoped ContDiff Quaternion Matrix
open Matrix

noncomputable section

namespace SingularInstanton

/-- **The symbol** of the linearised equations on the differential of the time is invertible. -/
theorem det_symbolMatrix_ne_zero {G R : Matrix (Fin 4) (Fin 4) ℝ} (h : Rᵀ * R = G⁻¹)
    (hR : R.det ≠ 0) : (symbolMatrix G).det ≠ 0 := by
  have hpos {w : Fin 4 → ℝ} (hw : w ⬝ᵥ (G⁻¹ *ᵥ w) = 0) : w = 0 := by
    rw [← h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_self_eq_zero] at hw
    exact eq_zero_of_mulVec_eq_zero hR hw
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  let y (k : Fin 3) : ℝ := ∑ l : Fin 3, G⁻¹ k.succ l.succ * v l.succ
  -- the components of the electric part differ from those of `v` by a cross product with `y`
  have e (k : Fin 3) : v k.succ + √G.det * (G⁻¹ (k + 1).succ 0 * y (k + 2) -
      y (k + 1) * G⁻¹ (k + 2).succ 0) = 0 := by
    have h1 : 0 * v 0 + ∑ l : Fin 3, ((if k = l then 1 else 0) + √G.det * (G⁻¹ (k + 1).succ 0 *
        G⁻¹ (k + 2).succ l.succ - G⁻¹ (k + 1).succ l.succ * G⁻¹ (k + 2).succ 0)) * v l.succ = 0 :=
      (Fin.sum_univ_succ _).symm.trans (congrFun hv0 k.succ)
    simp only [add_mul, ite_mul, one_mul, zero_mul, zero_add, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    rw [← h1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have h1 : (Fin.cons 0 fun k : Fin 3 => v k.succ : Fin 4 → ℝ) = 0 := by
    refine hpos ?_
    have h2 : ∑ k : Fin 3, v k.succ * y k = 0 := by
      have e := And.intro (e 0) (And.intro (e 1) (e 2))
      simp only [zero_add, Fin.reduceAdd] at e
      rw [Fin.sum_univ_three]
      linear_combination y 0 * e.1 + y 1 * e.2.1 + y 2 * e.2.2
    simpa [dotProduct, mulVec, Fin.sum_univ_succ (n := 3)] using h2
  have h2 (k : Fin 3) : v k.succ = 0 := congrFun h1 k.succ
  have h3 : (G⁻¹ *ᵥ v) 0 = 0 := congrFun hv0 0
  exact hv (hpos (by simp [dotProduct, Fin.sum_univ_succ (n := 3), h2, h3]))

end SingularInstanton

namespace FurtherProofs.Orbifold

open SingularInstanton
open InstantonKnot (IsSmoothOver)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R J : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- The matrices with which an almost complex structure acts on the values are smooth. -/
theorem IsCobordism.isSmoothOver_valueStructure (h : IsCobordism V G A₀ R F r)
    (hJ : ∀ i j, IsSmoothOver V fun t x => J t x i j) (i j : Fin 4) : IsSmoothOver V fun t x =>
      (symbolMatrix (G t x) * -(J t x)ᵀ * (symbolMatrix (G t x))⁻¹) i j := by
  have h1 (i j : Fin 4) : IsSmoothOver V fun t x => (G t x)⁻¹ i j :=
    (ContDiffOn.sum (s := Finset.univ) fun k _ => (h.isReading.isSmoothOver k i).mul
      (h.isReading.isSmoothOver k j)).congr fun q hq =>
        congrFun (congrFun (h.isReading.transpose_mul_self hq).symm i) j
  have h2 (i j : Fin 4) : IsSmoothOver V fun t x => symbolMatrix (G t x) i j := by
    refine Fin.cases (h1 0 j) (fun k => Fin.cases contDiffOn_const (fun l => ?_) j) i
    exact contDiffOn_const.add (h.isSmoothPart.isSmoothOver_density.mul
      (((h1 _ _).mul (h1 _ _)).sub ((h1 _ _).mul (h1 _ _))))
  have h3 := IsSmoothOver.matrix_inv (M := fun t x => symbolMatrix (G t x)) h2 fun hx =>
    det_symbolMatrix_ne_zero (h.isReading.transpose_mul_self hx) (h.isReading.det_pos hx).ne'
  exact ContDiffOn.sum (s := Finset.univ) fun k _ => (ContDiffOn.sum (s := Finset.univ) fun l _ =>
    (h2 i l).mul (hJ k l).neg).mul (h3 k j)

end FurtherProofs.Orbifold
