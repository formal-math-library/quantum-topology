/-
The Pontryagin integrand and the Chern–Simons terms of the proofs as differential forms.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.WedgePairing
import Canon.Lemmas.Links2.ChernWeil
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons
import Canon.Published2.ChernWeil

/-!
# The Pontryagin integrand and the Chern–Simons terms

For a connection form `A`, given by linear maps on the model space, the proofs about Pontryagin
numbers use the alternating sum `Manifold.pontryaginDensity` of the traces of `F F`, with
`F = dA + A ∧ A`, and the summands `Manifold.chernSimonsTerm` of its primitive.  The official
notions are the four-form `τ (F ∧ F)` and the three-form `τ (A ∧ dA + ⅔ A ∧ A ∧ A)` on a manifold.
At every point of a manifold and for every one-form, read in the chart at the point, the alternating
sums of the proofs are four times the official forms; so it is on a normed space for the form
itself.

## Main results

* `Published2.Links.Manifold.pontryaginDensity_chartConnection`,
  `Published2.Links.Manifold.pontryaginDensity_eq`: the Pontryagin integrand, on a manifold and on a
  normed space.
* `Published2.Links.Manifold.sum_chernSimonsTerm_chartConnection`,
  `Published2.Links.Manifold.sum_chernSimonsTerm`: the same for the Chern–Simons terms.
-/

open Gauge.EnergyQuantization Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.Manifold

/-- The signed sum over the permutations of four letters. -/
theorem altSum_eq_alt4 (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    Manifold.altSum (fun σ => G (σ 0) (σ 1) (σ 2) (σ 3)) = alt4 G := by
  apply Complex.ofReal_injective
  simp only [Manifold.altSum, alt4, alt3]
  push_cast
  refine (Manifold.sum_perm_four fun t => ((G (t 0) (t 1) (t 2) (t 3) : ℝ) : ℂ)).trans ?_
  simp only [Matrix.cons_val]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- An alternating one-form as a linear map. -/
def toLinear : (E [⋀^Fin 1]→L[ℝ] R) ≃L[ℝ] (E →L[ℝ] R) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.toContinuousLinearEquiv

/-- The value of a one-form on a vector. -/
theorem toLinear_apply (f : E [⋀^Fin 1]→L[ℝ] R) (v : E) : toLinear f v = f ![v] :=
  congrArg f (funext fun i => by fin_cases i; rfl)

/-- The exterior derivative of a one-form within a set, on two vectors. -/
theorem extDerivWithin_apply_pair (η : E → E [⋀^Fin 1]→L[ℝ] R) {S : Set E} {z : E}
    (hS : UniqueDiffWithinAt ℝ S z) (u w : E) :
    extDerivWithin η S z ![u, w] =
      fderivWithin ℝ (fun y => toLinear (η y)) S z u w -
        fderivWithin ℝ (fun y => toLinear (η y)) S z w u := by
  have h : fderivWithin ℝ (fun y => toLinear (η y)) S z =
      (toLinear (E := E) (R := R) : _ →L[ℝ] _) ∘L fderivWithin ℝ η S z :=
    ContinuousLinearEquiv.comp_fderivWithin (E := E [⋀^Fin 1]→L[ℝ] R) (F := E →L[ℝ] R) toLinear hS
  rw [h, extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth ![u, w] = ![w] := by funext i; fin_cases i; rfl
  have e1 : (1 : Fin 2).removeNth ![u, w] = ![u] := by funext i; fin_cases i; rfl
  rw [e0, e1]
  simp [toLinear_apply, sub_eq_add_neg]

section ChernWeil

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : {T : R →L[ℝ] ℝ // ∀ a b, T (a * b) = T (b * a)})
  (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] R)

/-- The one-form `A` in the chart at `x`, with linear maps as values. -/
abbrev chartConnection (x : M) (z : E) : E →L[ℝ] R :=
  toLinear (Manifold.formInChartB I x A z)

/-- The curvature of the proofs in a chart is the official one. -/
theorem curvature_apply (x : M) (u w : E) :
    (Manifold.extDeriv I A + Manifold.wedgeOne I (.mul ℝ R) A A) x ![u, w] =
      Manifold.localCurvature (chartConnection A x) (range I) (extChartAt I x x) u w := by
  have h (v : E) : chartConnection A x (extChartAt I x x) v = A x ![v] :=
    (toLinear_apply _ v).trans (Manifold.formInChart_self x A ![v])
  rw [Manifold.localCurvature, h, h]
  exact congrArg₂ (· + ·)
    (extDerivWithin_apply_pair _ (I.uniqueDiffOn _ (mem_range_self _)) u w)
    (Manifold.wedgeOne_apply_one (.mul ℝ R) A A x u w)

/-- **The Pontryagin integrand.** At every point of a manifold the alternating sum of the proofs,
for the one-form `A` read in the chart at the point, is four times the official four-form. -/
theorem pontryaginDensity_chartConnection (x : M) (v : Fin 4 → E) :
    Manifold.pontryaginDensity T.1 (chartConnection A x) (range I) v (extChartAt I x x) =
      4 * ChernWeil.chernWeilForm I T A x v := by
  let F : E [⋀^Fin 2]→L[ℝ] R := (Manifold.extDeriv I A + Manifold.wedgeOne I (.mul ℝ R) A A) x
  have h : ChernWeil.chernWeilForm I T A x v = T.1 (Manifold.wedgeAt F F v) := rfl
  have hF (u w : E) : Manifold.localCurvature (chartConnection A x) (range I) (extChartAt I x x)
      u w = F ![u, w] := (curvature_apply A x u w).symm
  rw [h, ChernWeil.map_wedgeAt_self, ← altSum_eq_alt4, Manifold.pontryaginDensity]
  simp only [hF]
  ring

/-- **The Chern–Simons terms.** At every point of a manifold the sum of the terms of the proofs over
the orders of the last three vectors, for the one-form `A` read in the chart at the point, is four
times the official three-form on these vectors. -/
theorem sum_chernSimonsTerm_chartConnection [I.Boundaryless] (x : M) (b : Fin 4 → E)
    (σ : Equiv.Perm (Fin 4)) :
    ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        Manifold.chernSimonsTerm T.1 (chartConnection A x) b
          (σ * Equiv.Perm.decomposeFin.symm (0, π)) (extChartAt I x x) =
      4 * ChernWeil.chernSimonsForm I T A x fun i => b (σ i.succ) := by
  let a (v : E) : R := A x ![v]
  let D := fderiv ℝ (chartConnection A x) (extChartAt I x x)
  have ha (v : E) : chartConnection A x (extChartAt I x x) v = a v :=
    (toLinear_apply _ v).trans (Manifold.formInChart_self x A ![v])
  have hd (u w : E) : Manifold.extDeriv I A x ![u, w] = D u w - D w u := by
    refine (extDerivWithin_apply_pair _ (I.uniqueDiffOn _ (mem_range_self _)) u w).trans ?_
    rw [I.range_eq_univ, fderivWithin_univ]
    rfl
  have hr (p q r : E) : ChernWeil.chernSimonsForm I T A x ![p, q, r] =
      T.1 (a p * (D q r - D r q) - a q * (D p r - D r p) + a r * (D p q - D q p)) +
        2 / 3 * T.1 (a p * (a q * a r - a r * a q) - a q * (a p * a r - a r * a p) +
          a r * (a p * a q - a q * a p)) := by
    have h : Manifold.wedgeOne I (.mul ℝ R) A (Manifold.extDeriv I A) x ![p, q, r] =
        a p * (D q r - D r q) - a q * (D p r - D r p) + a r * (D p q - D q p) := by
      rw [← hd, ← hd, ← hd]
      exact Manifold.wedgeOne_apply_two (.mul ℝ R) A (Manifold.extDeriv I A) x p q r
    exact (map_add T.1 _ _).trans (congrArg₂ (· + ·) (congrArg T.1 h) ((map_smul T.1 _ _).trans
      (congrArg (2 / 3 * ·) (congrArg T.1 (ChernWeil.wedgeOne_wedgeOne_apply A x p q r)))))
  have hσ (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
      (σ * Equiv.Perm.decomposeFin.symm (0, π)) i.succ = σ (π i).succ := by
    simp
  let v (i : Fin 3) : E := b (σ i.succ)
  have ht (π : Equiv.Perm (Fin 3)) : Manifold.chernSimonsTerm T.1 (chartConnection A x) b
      (σ * Equiv.Perm.decomposeFin.symm (0, π)) (extChartAt I x x) =
      4 * (T.1 (a (v (π 0)) * D (v (π 1)) (v (π 2))) +
        2 / 3 * T.1 (a (v (π 0)) * a (v (π 1)) * a (v (π 2)))) := by
    simp only [← ha, v, ← hσ]
    rfl
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  refine Eq.trans ?_ (congrArg (fun v => 4 * ChernWeil.chernSimonsForm I T A x v) hv).symm
  refine Eq.trans ?_ (congrArg (4 * ·) (hr _ _ _)).symm
  rw [Gauge.AxelrodSinger.sum_perm_three]
  simp only [ht]
  simp [Equiv.swap_apply_def, mul_sub, mul_add, mul_assoc]
  ring

end ChernWeil

section NormedSpace

variable (T : {T : R →L[ℝ] ℝ // ∀ a b, T (a * b) = T (b * a)}) (A : E → E →L[ℝ] R)

/-- On a normed space a one-form in the chart at a point is the form itself. -/
theorem chartConnection_ofSubsingleton (z : E) :
    chartConnection (I := 𝓘(ℝ, E)) (fun y : E => .ofSubsingleton ℝ E R 0 (A y)) z = A :=
  funext fun y => congrArg toLinear (congrFun (Manifold.formInChart_modelSpace 𝓘(ℝ, E) z
    fun y : E => .ofSubsingleton ℝ E R 0 (A y)) y)

/-- **The Pontryagin integrand on a normed space** is four times the official four-form, at every
point interior to the set within which derivatives are taken. -/
theorem pontryaginDensity_eq {S : Set E} {z : E} (hS : S ∈ 𝓝 z) (v : Fin 4 → E) :
    Manifold.pontryaginDensity T.1 A S v z =
      4 * ChernWeil.chernWeilForm 𝓘(ℝ, E) T (fun y => .ofSubsingleton ℝ E R 0 (A y)) z v := by
  refine Eq.trans ?_ (pontryaginDensity_chartConnection T
    (fun y : E => .ofSubsingleton ℝ E R 0 (A y)) z v)
  rw [chartConnection_ofSubsingleton]
  simp [Manifold.pontryaginDensity, Manifold.localCurvature, fderivWithin_of_mem_nhds hS,
    chartAt_self_eq]

/-- **The Chern–Simons terms on a normed space** add up, over the orders of the last three vectors,
to four times the official three-form. -/
theorem sum_chernSimonsTerm (z : E) (b : Fin 4 → E) (σ : Equiv.Perm (Fin 4)) :
    ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        Manifold.chernSimonsTerm T.1 A b (σ * Equiv.Perm.decomposeFin.symm (0, π)) z =
      4 * ChernWeil.chernSimonsForm 𝓘(ℝ, E) T (fun y => .ofSubsingleton ℝ E R 0 (A y)) z
        fun i => b (σ i.succ) := by
  refine Eq.trans ?_ (sum_chernSimonsTerm_chartConnection T
    (fun y : E => .ofSubsingleton ℝ E R 0 (A y)) z b σ)
  rw [chartConnection_ofSubsingleton]
  rfl

end NormedSpace

end Published2.Links.Manifold

end
