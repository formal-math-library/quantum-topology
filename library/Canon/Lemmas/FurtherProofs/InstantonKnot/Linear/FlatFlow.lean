/-
Spectral flows over flat three-manifolds are multiples of four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HessianFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceFlow

/-!
# Spectral flows over flat three-manifolds

Over a three-manifold with a parallel frame, pairs of a function and a one-form are functions with
values in the quaternions.  The symbol of the extended Hessian consists of the products with `i`,
`j` and `k` from the left, so the Hessian at every connection commutes with the products from the
right.  The spectral flow between any two connections is a multiple of four.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.four_dvd_hessianFlow`: the theorem.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The change of the sign of the function in a pair. -/
private def flipMap : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) where
  toFun p := WithLp.toLp 2 (-p.fst, p.snd)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (neg_add _ _) rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext (smul_neg _ _).symm rfl)

/-- The product with a unit of the quaternions from the right. -/
private def turnMap (i : Fin 3) : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) :=
  flipMap ∘ₗ hessianMap i ∘ₗ flipMap

private theorem flipMap_flipMap (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    flipMap (flipMap p) = p :=
  WithLp.ofLp_injective 2 (Prod.ext (neg_neg _) rfl)

private theorem turnMap_turnMap (i j : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    turnMap i (turnMap j p) + turnMap j (turnMap i p) = (if i = j then (-2 : ℝ) else 0) • p := by
  simp only [turnMap, LinearMap.comp_apply, flipMap_flipMap]
  rw [← map_add, hessianMap_hessianMap, map_smul, flipMap_flipMap]

private theorem inner_turnMap (i : Fin 3) (p q : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    ⟪turnMap i p, q⟫ = -⟪p, turnMap i q⟫ := by
  have h (p q : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) : ⟪flipMap p, q⟫ = ⟪p, flipMap q⟫ := by
    show ⟪-p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ = ⟪p.fst, -q.fst⟫ + ⟪p.snd, q.snd⟫
    rw [inner_neg_left, inner_neg_right]
  simp only [turnMap, LinearMap.comp_apply, h, inner_hessianMap]

private theorem turnMap_fst (i : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    (turnMap i p).fst = -p.snd i := rfl

private theorem turnMap_snd (i j : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    (turnMap i p).snd j =
      if j = i then p.fst else if j = i + 1 then -p.snd (i + 2) else p.snd (i + 1) :=
  (hessianMap_snd i j (flipMap p)).trans (if_congr Iff.rfl (neg_neg _) rfl)

/-- The products from the two sides commute. -/
private theorem hessianMap_turnMap (i j : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    hessianMap i (turnMap j p) = turnMap j (hessianMap i p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun l => ?_))
  · show (hessianMap i (turnMap j p)).fst = (turnMap j (hessianMap i p)).fst
    simp only [hessianMap_fst, turnMap_fst, hessianMap_snd, turnMap_snd]
    fin_cases i <;> fin_cases j <;> simp
  · show (hessianMap i (turnMap j p)).snd l = (turnMap j (hessianMap i p)).snd l
    simp only [hessianMap_fst, turnMap_fst, hessianMap_snd, turnMap_snd]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp

/-- The part of order zero, too, is a product from the left. -/
private theorem hessianBracket_turnMap (a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (j : Fin 3)
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    hessianBracket a (turnMap j p) = turnMap j (hessianBracket a p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun l => ?_))
  · show (hessianBracket a (turnMap j p)).fst = (turnMap j (hessianBracket a p)).fst
    simp only [hessianBracket_fst, turnMap_fst, hessianBracket_snd, turnMap_snd, Fin.sum_univ_three]
    fin_cases j <;> simp [Ring.lie_def] <;> abel
  · show (hessianBracket a (turnMap j p)).snd l = (turnMap j (hessianBracket a p)).snd l
    simp only [hessianBracket_fst, turnMap_fst, hessianBracket_snd, turnMap_snd, Fin.sum_univ_three]
    fin_cases j <;> fin_cases l <;> simp [Ring.lie_def] <;> abel

private theorem turnMap_mem (i : Fin 3) {p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hp : p ∈ pairsIn imaginary (valuesIn 3 imaginary)) :
    turnMap i p ∈ pairsIn imaginary (valuesIn 3 imaginary) := by
  have h {p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
      (hp : p ∈ pairsIn imaginary (valuesIn 3 imaginary)) :
      flipMap p ∈ pairsIn imaginary (valuesIn 3 imaginary) := ⟨neg_mem hp.1, hp.2⟩
  exact h (QuaternionBundle.hessianSymbol_mem i _ (h hp))

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The products from the right are parallel. -/
private theorem MetricFrame.IsParallel.isParallel_turnMap (hT : T.IsParallel)
    (F : QuaternionBundle T) (i : Fin 3) :
    InstantonKnot.IsParallel (F.prod F.forms) (F.prod F.forms) (turnMap i) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := isParallelSymbol_hessianSymbol F.toMetricBundle
  have h1 : InstantonKnot.IsParallel (F.prod F.forms) (F.prod F.forms)
      (hessianSymbol ℍ[ℝ] i).toLinearMap :=
    ⟨fun hk p => by simpa [hT.turn hk, Matrix.one_apply] using h.turn hk i p,
      fun hk j p => by simpa [hT.connection hk] using h.form hk j i p⟩
  have h2 : InstantonKnot.IsParallel (F.prod F.forms) (F.prod F.forms) flipMap :=
    ⟨fun {k x} _ p => WithLp.ofLp_injective 2 (Prod.ext (map_neg (F.turn k x) p.fst) rfl),
      fun {k x} _ i p => WithLp.ofLp_injective 2 (Prod.ext (map_neg (F.form k i x) p.fst) rfl)⟩
  exact h2.comp (h1.comp h2)

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N]

/-- The product of a smooth pair from the right. -/
private def turnSection (hT : T.IsParallel) (F : QuaternionBundle T) (i : Fin 3) :
    End ℝ (SmoothSection F.imaginaryPairs) where
  toFun u := .mk F.imaginaryPairs (fun x => ⟨turnMap i (u x).1, turnMap_mem i (u x).2⟩)
    ((MetricBundle.isSmooth_restrict _).2 ((hT.isParallel_turnMap F i).isSmooth
      ((MetricBundle.isSmooth_restrict _).1 u.isSmooth)))
  map_add' u v := DFunLike.ext _ _ fun x => Subtype.ext (map_add (turnMap i) (u x).1 (v x).1)
  map_smul' c u := DFunLike.ext _ _ fun x => Subtype.ext (map_smul (turnMap i) c (u x).1)

variable [MeasurableSpace N] [BorelSpace N] {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Spectral flows over flat three-manifolds** are multiples of four. -/
theorem MetricFrame.IsParallel.four_dvd_hessianFlow (hT : T.IsParallel) (hA : F.IsConnection A)
    (hB : F.IsConnection B) : 4 ∣ (0 : SliceTerm F).hessianFlow hA hB := by
  have h1 {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (i : Fin 3)
      (u : SmoothSection F.imaginaryPairs) : (0 : SliceTerm F).hessian hA (turnSection hT F i u) =
        turnSection hT F i ((0 : SliceTerm F).hessian hA u) := by
    have h0 : (0 : SliceTerm F).hessian hA = F.hessian hA.1 :=
      add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [h0]
    refine (QuaternionBundle.coe_hessian hA.1 (turnSection hT F i u) x).trans ?_
    refine Eq.trans ?_ (congrArg (turnMap i) (QuaternionBundle.coe_hessian hA.1 u x)).symm
    rw [map_add, map_sum, ← hessianBracket_turnMap]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← hessianMap_turnMap]
    exact congrArg _ ((hT.isParallel_turnMap F i).deriv
      (((MetricBundle.isSmooth_restrict _).1 u.isSmooth).isDiffAt x) j)
  have h2 (i j : Fin 3) (u : SmoothSection F.imaginaryPairs) :
      turnSection hT F i (turnSection hT F j u) + turnSection hT F j (turnSection hT F i u) =
        (if i = j then (-2 : ℝ) else 0) • u :=
    DFunLike.ext _ _ fun x => Subtype.ext (turnMap_turnMap i j (u x).1)
  have h3 (i : Fin 3) (u v : SmoothSection F.imaginaryPairs) :
      ⟪turnSection hT F i u, v⟫ = -⟪u, turnSection hT F i v⟫ := by
    rw [SmoothSection.inner_def, SmoothSection.inner_def, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => inner_turnMap i (u x).1 (v x).1)
  have h4 (i : Fin 3) (u : SmoothSection F.imaginaryPairs) :
      turnSection hT F i (turnSection hT F i u) = -u := by
    have h5 := h2 i i u
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h5
    exact smul_right_injective _ (two_ne_zero' ℝ) h5
  exact IsSliceFlow.four_dvd F.isParallelSymbol_imaginaryPairs inner_pairSymbol
    isDiracSymbol_pairSymbol (SliceTerm.isSymmetric_hessian hA) (SliceTerm.isSymmetric_hessian hB)
    ⟨_, _, ((0 : SliceTerm F).exists_isExtension_hessian hA).choose_spec,
      ((0 : SliceTerm F).exists_isExtension_hessian hB).choose_spec, rfl⟩ (h4 0) (h3 0) (h4 1)
    (h3 1) (fun u => eq_neg_of_add_eq_zero_left ((h2 1 0 u).trans (by simp))) (h1 hA 0) (h1 hA 1)
    (h1 hB 0) (h1 hB 1)

end FurtherProofs.InstantonKnot
