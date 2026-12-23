/-
A path of connections on the flat torus, and its linearised operator on components.
-/
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Sections
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Operator

/-!
# A path through the product connection

On the trivial bundle on the flat torus the path `s t (J₀ dx⁰ + J₁ dx¹ + J₂ dx²)`, with
`s t = slope tanh t`, is a smooth path of connections through the product connection.  Without
perturbation the linearised operator along it is `flowOp` on the components.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.path`: the path.

## Main results

* `GaugeAnalysis.WebSpectralFlow.isConnection_path`, `GaugeAnalysis.WebSpectralFlow.contDiffOn_path`,
  `GaugeAnalysis.WebSpectralFlow.path_zero`: it is a path of connections through the product one.
* `GaugeAnalysis.WebSpectralFlow.agree_pairOf_path`: the linearised operator.
-/

open Set Matrix InstantonWeb
open scoped ContDiff
open InstantonFloer.Admissible.TorusModel (atlas bundle metric Torus so3 star_so3 bracket_so3
  constOne constOne_apply isOneForm_constOne raised_metric gram_metric)
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

/-- The brackets of triples are their cross products. -/
theorem ofEntries_bracket (a b : Fin 3 → ℝ) :
    ofEntries a * ofEntries b - ofEntries b * ofEntries a = ofEntries (a ⨯₃ b) := by
  rw [ofEntries_apply, ofEntries_apply, ofEntries_apply, bracket_so3]
  simp [cross_apply]

/-- The path. -/
def path (t : ℝ) : FrameOneForm atlas :=
  constOne fun μ => (slope * Real.tanh t) • ofEntries (Pi.single μ 1)

/-- The values of the path on the charts. -/
theorem path_apply {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) (t : ℝ) (μ : Fin 3) :
    path t i x μ = ofEntries ((slope * Real.tanh t) • Pi.single μ 1) :=
  (constOne_apply _ hx μ).trans (map_smul ofEntries _ _).symm

/-- The values are connections. -/
theorem isConnection_path (t : ℝ) : bundle.IsConnection (path t) := by
  obtain ⟨h1, h2, h3, h4⟩ := isOneForm_constOne
    (show ∀ μ, star ((slope * Real.tanh t) • ofEntries (Pi.single μ 1)) =
        -((slope * Real.tanh t) • ofEntries (Pi.single μ (1 : ℝ))) by
      intro μ
      rw [← map_smul ofEntries, ofEntries_apply]
      exact star_so3 _ _ _)
  exact ⟨h1, h2, h3, fun i j U ψ hl r hr hf μ => by
    simpa [bundle, pderiv, path] using h4 i j U ψ hl r hr hf μ⟩

/-- The path is smooth in time and place. -/
theorem contDiffOn_path (i : atlas.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => path p.1 i p.2 μ) (univ ×ˢ atlas.domain i) := by
  refine ((((contDiff_const (c := slope)).mul (isPath_tanh.smooth.comp contDiff_fst)).smul
    (contDiff_const (c := ofEntries (Pi.single μ (1 : ℝ))))).contDiffOn).congr fun p hp => ?_
  exact constOne_apply _ hp.2 μ

/-- The path at time zero is the product connection. -/
theorem path_zero {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    path 0 i x = 0 :=
  funext fun μ => (path_apply hx 0 μ).trans (by simp)

variable {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w)))

/-- **The linearised operator along the path, on components.** -/
theorem agree_pairOf_path {F : Quadruples} (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) :
    AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L path (pairOf F))
      (pairOf (flowOp F)) := by
  intro t i x hx
  have hsp : ∀ k μ, pderiv μ (fun y => fieldOf (F k) t i y) x =
      ofEntries fun l => spaceDiff μ (F k l) (toPlain (t, x)) := fun k μ =>
    pderiv_fieldOf (hF k) hx μ
  have htm : ∀ k, deriv (fun s => fieldOf (F k) s i x) t =
      ofEntries fun l => timeDiff (F k l) (toPlain (t, x)) := fun k => deriv_fieldOf (hF k) hx
  have hraise : ∀ μ, raised metric (pairOf F t).2 i μ = fun y => fieldOf (F μ.succ) t i y :=
    fun μ => funext fun y => raised_metric _ i μ y
  have hgd : ∀ μ, Perturbation.gradientDeriv ([] : Perturbation atlas U w) metric L (path t)
      (pairOf F t).2 i x μ = 0 := fun μ => by
    rw [GaugeAnalysis.gradientDeriv_nil_eq]
    rfl
  have hbr : ∀ μ k, path t i x μ * fieldOf (F k) t i x - fieldOf (F k) t i x * path t i x μ =
      ofEntries ((slope * Real.tanh t) • (Pi.single μ 1 ⨯₃ fun l => F k l (toPlain (t, x)))) := by
    intro μ k
    rw [path_apply hx, fieldOf, if_pos hx, valueAt, ofEntries_bracket, map_smul,
      LinearMap.smul_apply]
  have hfst : (toPlain (t, x)).1 = t := by simp [toPlain]
  refine ⟨?_, funext fun μ => ?_⟩
  · show deriv (fun s => fieldOf (F 0) s i x) t + -covAdjoint metric (path t) (pairOf F t).2 i x =
      fieldOf (flowOp F 0) t i x
    simp only [covAdjoint, hraise, hsp, htm, hbr, gram_metric, Matrix.det_one, Real.sqrt_one,
      inv_one, one_smul, neg_neg]
    simp only [fieldOf, if_pos hx, valueAt, ← map_add, ← map_sum]
    refine congrArg ofEntries (funext fun l => ?_)
    rw [flowOp_apply_real, hfst]
    simp [cylinderOp, bracketMap, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  · show deriv (fun s => fieldOf (F μ.succ) s i x) t +
      (starTwo metric (covCurl (path t) (pairOf F t).2) i x μ +
        Perturbation.gradientDeriv ([] : Perturbation atlas U w) metric L (path t)
          (pairOf F t).2 i x μ -
        covDeriv (path t) (pairOf F t).1 i x μ) = fieldOf (flowOp F μ.succ) t i x
    rw [hgd]
    simp only [starTwo, covCurl, covDeriv, pairOf, gram_metric, Matrix.det_one, Real.sqrt_one,
      inv_one, one_smul, Matrix.one_apply, ite_smul, FlatModel.zero_smul_end, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, add_zero]
    rw [show fieldOf (F 0) t i = fun y => fieldOf (F 0) t i y from rfl, hsp, hsp, hsp, htm, hbr,
      hbr, hbr]
    simp only [fieldOf, if_pos hx, valueAt, ← map_sub, ← map_add]
    refine congrArg ofEntries (funext fun l => ?_)
    rw [flowOp_apply_real, hfst]
    simp [cylinderOp, bracketMap]
    ring

end GaugeAnalysis.WebSpectralFlow

end
