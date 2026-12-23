/-
The symbol of the extended Hessian of the Chern-Simons function on a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# The symbol of the extended Hessian

The extended Hessian of the Chern-Simons function on a three-manifold is the operator
`(f, a) ↦ (div a, curl a - grad f)` on pairs of a function and a one-form with values in a bundle.
Its symbol is skew, has the Clifford relations and is parallel.

## Main definitions

* `FurtherProofs.InstantonKnot.hessianMap`, `FurtherProofs.InstantonKnot.hessianSymbol`: the
  symbol.

## Main results

* `FurtherProofs.InstantonKnot.inner_hessianMap`,
  `FurtherProofs.InstantonKnot.hessianMap_hessianMap`: it is skew, with the Clifford relations.
* `FurtherProofs.InstantonKnot.isParallelSymbol_hessianSymbol`: it is parallel.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The value on the `i`-th vector of the symbol of `(f, a) ↦ (div a, curl a - grad f)`. -/
def hessianMap (i : Fin 3) : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) where
  toFun p := WithLp.toLp 2 (p.snd i, WithLp.toLp 2 fun j =>
    if j = i then -p.fst else if j = i + 1 then -p.snd (i + 2) else p.snd (i + 1))
  map_add' p q := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun j => ?_))
    simp only [WithLp.ofLp_add, Prod.snd_add, PiLp.add_apply, WithLp.add_fst, WithLp.add_snd]
    split_ifs <;> simp [add_comm]
  map_smul' c p := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun j => ?_))
    simp only [WithLp.ofLp_smul, Prod.smul_snd, PiLp.smul_apply, WithLp.smul_fst, WithLp.smul_snd]
    split_ifs <;> simp

theorem hessianMap_fst (i : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    (hessianMap i p).fst = p.snd i := rfl

theorem hessianMap_snd (i j : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    (hessianMap i p).snd j =
      if j = i then -p.fst else if j = i + 1 then -p.snd (i + 2) else p.snd (i + 1) := rfl

/-- **The Clifford relations.** -/
theorem hessianMap_hessianMap (i j : Fin 3) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    hessianMap i (hessianMap j p) + hessianMap j (hessianMap i p) =
      (if i = j then (-2 : ℝ) else 0) • p := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun l => ?_))
  · show (hessianMap i (hessianMap j p)).fst + (hessianMap j (hessianMap i p)).fst =
      (if i = j then (-2 : ℝ) else 0) • p.fst
    simp only [hessianMap_fst, hessianMap_snd]
    fin_cases i <;> fin_cases j <;> simp <;> module
  · show (hessianMap i (hessianMap j p)).snd l + (hessianMap j (hessianMap i p)).snd l =
      (if i = j then (-2 : ℝ) else 0) • p.snd l
    simp only [hessianMap_fst, hessianMap_snd]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp <;> module

/-- The symbol is skew. -/
theorem inner_hessianMap (i : Fin 3) (p q : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    ⟪hessianMap i p, q⟫ = -⟪p, hessianMap i q⟫ := by
  show ⟪(hessianMap i p).fst, q.fst⟫ + ⟪(hessianMap i p).snd, q.snd⟫ =
    -(⟪p.fst, (hessianMap i q).fst⟫ + ⟪p.snd, (hessianMap i q).snd⟫)
  simp only [PiLp.inner_apply, hessianMap_fst, hessianMap_snd, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable [FiniteDimensional ℝ V]

/-- The symbol of `(f, a) ↦ (div a, curl a - grad f)`. -/
def hessianSymbol (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (i : Fin 3) : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →L[ℝ]
      WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) :=
  (hessianMap i).toContinuousLinearMap

/-- **The symbol is parallel.** -/
theorem isParallelSymbol_hessianSymbol [CompleteSpace E] {T : MetricFrame I M 3}
    (F : MetricBundle T V) :
    IsParallelSymbol (F.prod F.forms) (F.prod F.forms) (hessianSymbol V) := by
  have h1 : IsParallel (F.prod F.forms).forms F.forms.forms (mapForm 3 _) :=
    (isParallel_sndL (F := F) (F' := F.forms)).forms
  have h2 : IsParallel (F.prod F.forms).forms F.forms (mapForm 3 _) :=
    (isParallel_fstL (F := F) (F' := F.forms)).forms
  have h := (F.isParallel_traceForm.comp h1).toLp_prod ((F.isParallel_curlForm.comp h1).sub h2)
  refine isParallelSymbol_iff.2 ?_
  convert h using 1
  refine LinearMap.ext fun c => WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · exact (congrArg WithLp.fst (symbolMap_apply (hessianSymbol V) c)).trans
      (map_sum (WithLp.fstL 2 ℝ V (PiLp 2 fun _ : Fin 3 => V)) (fun i => hessianMap i (c i)) .univ)
  · have e : (symbolMap (hessianSymbol V) c).snd j = ∑ i, (hessianMap i (c i)).snd j := by
      rw [symbolMap_apply]
      exact map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) j ∘ₗ
        (WithLp.sndL 2 ℝ V (PiLp 2 fun _ : Fin 3 => V)).toLinearMap) (fun i => hessianMap i (c i))
          .univ
    refine Eq.trans e ?_
    show _ = (c (j + 1)).snd (j + 2) - (c (j + 2)).snd (j + 1) - (c j).fst
    simp only [hessianMap_snd, Fin.sum_univ_three]
    fin_cases j <;> simp <;> abel

end FurtherProofs.InstantonKnot
