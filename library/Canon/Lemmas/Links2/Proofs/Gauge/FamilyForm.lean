import Canon.Lemmas.Gauge.KirkKlassen.Family
import Canon.Published2.ChernSimonsVariation

/-!
# The two-form of a family of connections

The two-form `trace (A ∧ Ȧ)` of a family of connections `A t`, `0 ≤ t ≤ 1`,
`Gauge.transgressionForm`, is the two-form `Published2.ChernSimonsVariation.pathForm` of the path of
their one-forms, for the bilinear form `trace (X Y)`: at the times `0 < t < 1` for every family, and
at the ends for every path that prolongs the family and is differentiable there.
-/

open Set Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

namespace Published2.Links.Gauge

open _root_.Gauge ChernSimonsVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- At the inner times the two-form of a family of connections is the two-form of the path of its
one-forms, whether the family is differentiable or not. -/
theorem transgressionForm_eq_pathForm (A : Icc (0 : ℝ) 1 → Connection I M G) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    transgressionForm A t =
      pathForm (mulForm (traceCLM n)) (fun s => (A (projIcc 0 1 zero_le_one s)).toFun) t :=
  congrArg (wedgeOne I (mulForm (traceCLM n)) (A (projIcc 0 1 zero_le_one t)).toFun) <|
    funext fun x => derivWithin_of_mem_nhds (F := E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (f := fun s => (A (projIcc 0 1 zero_le_one s)).toFun x) (Icc_mem_nhds ht.1 ht.2)

/-- At every time the two-form of a family of connections is the two-form of each path of one-forms
that prolongs the family and is differentiable at that time. -/
theorem transgressionForm_eq_pathForm_of_eqOn {A : Icc (0 : ℝ) 1 → Connection I M G}
    {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : ∀ s : Icc (0 : ℝ) 1, η s = (A s).toFun) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ x, DifferentiableAt ℝ
      (fun s => (η s x : E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)) t) :
    transgressionForm A t = pathForm (mulForm (traceCLM n)) η t := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (A (projIcc 0 1 zero_le_one s)).toFun = η s := fun s hs => by
    rw [projIcc_of_mem zero_le_one hs, ← hη]
  have h : velocity A t = fun x => deriv (fun s => η s x) t := funext fun x =>
    (derivWithin_congr (F := E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (fun s h => congrFun (hs s h) x) (congrFun (hs t ht) x)).trans
      ((hd x).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
  unfold transgressionForm pathForm
  rw [h, hs t ht]

end Published2.Links.Gauge
