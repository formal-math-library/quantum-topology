/-
Linear combinations of families, with parameters that move linearly.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear combinations of families

The coefficients of a linear combination of members of smooth families also move the parameters of
the families.

## Main definition

* `LaszloRoute.combination`

## Main result

* `LaszloRoute.hasDerivAt_combination`: the derivative in the coefficients.
-/

noncomputable section

open Topology
open scoped ContDiff

namespace LaszloRoute

variable {T E V κ : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ] {t₀ : T}

/-- The member `G₀` of a family plus a linear combination of the `G k`, at a parameter that moves
with the coefficients. -/
def combination (p₀ : E) (y : κ → E) (G₀ : T × E → V) (G : κ → T × E → V) (x : T × (κ → ℝ)) : V :=
  G₀ (x.1, p₀ + ∑ k, x.2 k • y k) + ∑ k, x.2 k • G k (x.1, p₀ + ∑ k, x.2 k • y k)

variable {p₀ : E} {y : κ → E}

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
/-- At the base point. -/
theorem combination_zero (G₀ : T × E → V) (G : κ → T × E → V) (t : T) :
    combination p₀ y G₀ G (t, 0) = G₀ (t, p₀) := by
  simp [combination]

/-- Linear combinations of smooth families are smooth. -/
theorem contDiffAt_combination {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z}
    {G₀ : T × E → Z → V} {G : κ → T × E → Z → V}
    (h₀ : ContDiffAt ℝ ∞ (fun q : (T × E) × Z => G₀ q.1 q.2) ((t₀, p₀), z))
    (h : ∀ k, ContDiffAt ℝ ∞ (fun q : (T × E) × Z => G k q.1 q.2) ((t₀, p₀), z)) :
    ContDiffAt ℝ ∞ (fun q : (T × (κ → ℝ)) × Z =>
      combination p₀ y (fun x => G₀ x q.2) (fun k x => G k x q.2) q.1) ((t₀, 0), z) := by
  have hl : ContDiffAt ℝ ∞ (fun q : (T × (κ → ℝ)) × Z =>
      ((q.1.1, p₀ + ∑ k, q.1.2 k • y k), q.2)) ((t₀, 0), z) := by
    have h1 : ContDiff ℝ ∞ fun q : (T × (κ → ℝ)) × Z => ∑ k, q.1.2 k • y k :=
      ContDiff.sum fun k _ => ContDiff.smul (by fun_prop) contDiff_const
    exact ((contDiffAt_fst.fst.prodMk (contDiffAt_const.add h1.contDiffAt)).prodMk contDiffAt_snd)
  have hp : (((t₀, 0) : T × (κ → ℝ)).1, p₀ + ∑ k, ((t₀, 0) : T × (κ → ℝ)).2 k • y k) =
      (t₀, p₀) := by simp
  have h1 : ∀ {G : T × E → Z → V}, ContDiffAt ℝ ∞ (fun q : (T × E) × Z => G q.1 q.2) ((t₀, p₀), z) →
      ContDiffAt ℝ ∞ (fun q : (T × (κ → ℝ)) × Z => G (q.1.1, p₀ + ∑ k, q.1.2 k • y k) q.2)
        ((t₀, 0), z) := fun {G} h =>
    ContDiffAt.comp ((t₀, 0), z) (g := fun q : (T × E) × Z => G q.1 q.2)
      (by simpa only [hp] using h) hl
  exact (h1 h₀).add (ContDiffAt.sum fun k _ => ContDiffAt.smul (by fun_prop) (h1 (h k)))

/-- The derivative in the coefficients. -/
theorem hasDerivAt_combination {G₀ : T × E → V} {G : κ → T × E → V}
    (h₀ : DifferentiableAt ℝ G₀ (t₀, p₀)) (h : ∀ k, DifferentiableAt ℝ (G k) (t₀, p₀)) (v : κ → ℝ) :
    HasDerivAt (fun τ : ℝ => combination p₀ y G₀ G (t₀, τ • v))
      (∑ k, v k • (fderiv ℝ G₀ (t₀, p₀) (0, y k) + G k (t₀, p₀))) 0 := by
  have hv : ∀ k, HasDerivAt (fun τ : ℝ => (τ • v) k) (v k) 0 := fun k => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v k)
  have hl : HasDerivAt (fun τ : ℝ => (t₀, p₀ + ∑ k, (τ • v) k • y k)) (0, ∑ k, v k • y k) 0 :=
    (hasDerivAt_const _ _).prodMk
      ((HasDerivAt.fun_sum fun k _ => (hv k).smul_const (y k)).const_add p₀)
  have hp : (t₀, p₀) = (t₀, p₀ + ∑ k, ((0 : ℝ) • v) k • y k) := by simp
  have h1 := h₀.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hp
  have h2 := fun k => (hv k).smul ((h k).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hp)
  refine (h1.add (HasDerivAt.fun_sum fun k _ => h2 k)).congr_deriv ?_
  have h3 : ((0, ∑ k, v k • y k) : T × E) = ∑ k, v k • (0, y k) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [h3, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_add]
  exact congrArg _ (by simp)

end LaszloRoute

end
