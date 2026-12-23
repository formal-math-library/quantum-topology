/-
The unperturbed extended Hessian of pairs of forms and its symbol.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairBundle

/-!
# The symbol of the extended Hessian

## Main results

* `GaugeAnalysis.symbolFst`: the first component of the symbol: the product of a 1-form with a covector.
* `GaugeAnalysis.symbolSnd`: the second component of the symbol.
* `GaugeAnalysis.pairSymbol`: the symbol of the extended Hessian at a point with Gram matrix `G` and
  covector `ξ`: `(γ, b) ↦ (g⁻¹(ξ, b), *(ξ ∧ b) - ξ γ)`.
* `GaugeAnalysis.freePart`: the unperturbed extended Hessian of a pair, cut down to the domains of the
  charts.
* `GaugeAnalysis.freePart_mem`: the unperturbed extended Hessian of a pair of forms is a pair of forms.
-/

open Filter Set InstantonWeb Matrix
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

section Symbol

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ)

/-- The first component of the symbol: the product of a 1-form with a covector. -/
def symbolFst (b : Fin 3 → V) : V :=
  ∑ μ, ∑ ν, (ξ μ * G⁻¹ μ ν) • b ν

/-- The second component of the symbol. -/
def symbolSnd (a : V) (b : Fin 3 → V) (μ : Fin 3) : V :=
  (Real.sqrt G.det)⁻¹ • (∑ d, G μ d • (ξ (d + 1) • b (d + 2) - ξ (d + 2) • b (d + 1))) - ξ μ • a

theorem symbolFst_add (b b' : Fin 3 → V) :
    symbolFst G ξ (b + b') = symbolFst G ξ b + symbolFst G ξ b' := by
  simp [symbolFst, Finset.sum_add_distrib]

theorem symbolFst_smul (c : ℝ) (b : Fin 3 → V) : symbolFst G ξ (c • b) = c • symbolFst G ξ b := by
  simp [symbolFst, Finset.smul_sum, smul_smul, mul_comm]

theorem symbolSnd_add (a a' : V) (b b' : Fin 3 → V) (μ : Fin 3) :
    symbolSnd G ξ (a + a') (b + b') μ = symbolSnd G ξ a b μ + symbolSnd G ξ a' b' μ := by
  simp only [symbolSnd, Pi.add_apply, smul_add, add_sub_add_comm, smul_sub, Finset.sum_add_distrib]

theorem symbolSnd_smul (c : ℝ) (a : V) (b : Fin 3 → V) (μ : Fin 3) :
    symbolSnd G ξ (c • a) (c • b) μ = c • symbolSnd G ξ a b μ := by
  simp only [symbolSnd, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_sub, mul_comm,
    mul_left_comm, mul_assoc]

end Symbol

/-- The symbol of the extended Hessian at a point with Gram matrix `G` and covector `ξ`:
`(γ, b) ↦ (g⁻¹(ξ, b), *(ξ ∧ b) - ξ γ)`. -/
def pairSymbol (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) :
    PairFibre 3 →ₗ[ℝ] PairFibre 3 where
  toFun v := (symbolFst G ξ v.2, symbolSnd G ξ v.1 v.2)
  map_add' v w := PairFibre.ext (symbolFst_add G ξ v.2 w.2) (symbolSnd_add G ξ v.1 w.1 v.2 w.2)
  map_smul' c v := PairFibre.ext (symbolFst_smul G ξ c v.2) (symbolSnd_smul G ξ c v.1 v.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A} {g : BifoldMetric A}

/-- The unperturbed extended Hessian of a pair, cut down to the domains of the charts. -/
def freePart (g : BifoldMetric A) (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  (fun i => (A.domain i).indicator ((-covAdjoint g B u.2) i),
    fun i => (A.domain i).indicator ((starTwo g (covCurl B u.2) - covDeriv B u.1) i))

/-- The unperturbed extended Hessian of a pair of forms is a pair of forms. -/
theorem freePart_mem (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    {u : FramePair A} (hu : u ∈ pairForms P) : freePart g B u ∈ pairForms P := by
  have h0 : (((fun i => (A.domain i).indicator (covAdjoint g B u.2 i)),
      (0 : FrameOneForm A)) : FramePair A) ∈ pairForms P :=
    ⟨isZeroForm_covAdjoint g hA hB hu.2, (pairForms P).zero_mem.2⟩
  have h1 : (((0 : FrameZeroForm A),
      fun i => (A.domain i).indicator (covDeriv B u.1 i)) : FramePair A) ∈ pairForms P :=
    ⟨(pairForms P).zero_mem.1, isOneForm_covDeriv hB hu.1⟩
  have h2 : (((0 : FrameZeroForm A), fun i => (A.domain i).indicator
      (starTwo g (fun j => (A.domain j).indicator (covCurl B u.2 j)) i)) : FramePair A) ∈
      pairForms P :=
    ⟨(pairForms P).zero_mem.1, isOneForm_starTwo g hA (isTwoForm_covCurl hB hu.2)⟩
  convert (pairForms P).add_mem ((pairForms P).neg_mem h0) ((pairForms P).sub_mem h2 h1) using 1
  refine Prod.ext (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · by_cases hx : x ∈ A.domain i <;> simp [freePart, hx]
  · funext μ
    by_cases hx : x ∈ A.domain i <;> simp [freePart, hx, starTwo, sub_eq_add_neg]

end GaugeAnalysis

end
