/-
Without perturbation the end operators of an admissible bundle are linear on the weighted sections.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.InstantonFloer.Framing
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WeightedSubmodule
import Canon.Lemmas.InstantonFloer.Admissible.SlowSections
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linearity of the end operators of an admissible bundle

The weighted sections over the cylinder form a subspace.  At a point of a chart the extended
Hessian without perturbation is linear in pairs differentiable there, as the metric and the unit
field are smooth, so the operators that orient the connections are linear on that subspace.

## Main definitions

* `GaugeAnalysis.weightedSubmodule P`: the weighted sections as a subspace.

## Main results

* `GaugeAnalysis.isLinearOn_endOperator`: linearity of the end operator without perturbation.
-/

open scoped Manifold ContDiff
open Set Filter
open InstantonWeb InstantonFloer.Admissible
open InstantonWeb.FlatModel (smul_zero_end star_zero_end)
open SingularInstanton (IsLinearOn)

noncomputable section

namespace GaugeAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}

/-- The components of a pair in the chart `i` are differentiable at `x`. -/
def IsDifferentiableAt (u : FramePair A) (i : A.Index) (x : Coord 3) : Prop :=
  DifferentiableAt ℝ (u.1 i) x ∧ ∀ μ, DifferentiableAt ℝ (fun y => u.2 i y μ) x

theorem pderiv_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Coord 3}
    {f h : Coord 3 → F} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (c : ℝ)
    (μ : Fin 3) : pderiv μ (f + c • h) x = pderiv μ f x + c • pderiv μ h x := by
  simp [pderiv, fderiv_add hf (hh.const_smul c), fderiv_const_smul hh]

theorem raised_add_smul (a b : FrameOneForm A) (c : ℝ) (i : A.Index) (μ : Fin 3) :
    raised g (a + c • b) i μ = raised g a i μ + c • raised g b i μ := by
  funext x
  simp only [raised, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
    smul_comm _ c, Finset.smul_sum]

theorem differentiableAt_det_gram {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    DifferentiableAt ℝ (fun y => (g.gram i y).det) x := by
  have h : ∀ μ ν, DifferentiableAt ℝ (fun y => g.gram i y μ ν) x := fun μ ν =>
    ((g.contDiffOn_gram i μ ν).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)
  simp only [Matrix.det_fin_three]
  fun_prop

theorem differentiableAt_raised {a : FrameOneForm A} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (ha : ∀ μ, DifferentiableAt ℝ (fun y => a i y μ) x) (μ : Fin 3) :
    DifferentiableAt ℝ (raised g a i μ) x := by
  have h : ∀ μ ν, DifferentiableAt ℝ (fun y => g.gram i y μ ν) x := fun μ ν =>
    ((g.contDiffOn_gram i μ ν).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)
  have hd := differentiableAt_det_gram (g := g) hx
  have h0 : (g.gram i x).det ≠ 0 := ne_of_gt (g.posDef_gram i x hx).det_pos
  have hi : ∀ ν, DifferentiableAt ℝ (fun y => (g.gram i y)⁻¹ μ ν) x := fun ν => by
    have hr : ∀ κ ρ, DifferentiableAt ℝ
        (fun y => (g.gram i y).updateRow ν (Pi.single μ 1) κ ρ) x := fun κ ρ => by
      by_cases hκ : κ = ν <;> simp [hκ, Matrix.updateRow_ne, h]
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply,
      smul_eq_mul]
    refine (hd.inv h0).mul ?_
    simp only [Matrix.det_fin_three]
    fun_prop
  exact (hd.sqrt h0).smul (DifferentiableAt.fun_sum fun ν _ => (hi ν).smul (ha ν))

theorem differentiableAt_flat (ξ : UnitField g) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (μ : Fin 3) : DifferentiableAt ℝ (fun y => ξ.flat i y μ) x := by
  have h : ∀ μ ν, DifferentiableAt ℝ (fun y => g.gram i y μ ν) x := fun μ ν =>
    ((g.contDiffOn_gram i μ ν).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)
  have ht : DifferentiableAt ℝ (ξ.toFun i) x :=
    ((ξ.contDiffOn_toFun i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)
  have hc : ∀ ν, DifferentiableAt ℝ (fun y => ξ.toFun i y ν) x :=
    differentiableAt_euclidean.1 ht
  simp only [UnitField.flat]
  fun_prop

theorem isDifferentiableAt_pairI (ξ : UnitField g) {u : FramePair A} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hu : IsDifferentiableAt u i x) :
    IsDifferentiableAt (ξ.pairI u) i x := by
  have hd := differentiableAt_det_gram (g := g) hx
  have h0 : (g.gram i x).det ≠ 0 := ne_of_gt (g.posDef_gram i x hx).det_pos
  have hs : Real.sqrt (g.gram i x).det ≠ 0 := (Real.sqrt_pos.2 (g.posDef_gram i x hx).det_pos).ne'
  have h : ∀ μ ν, DifferentiableAt ℝ (fun y => g.gram i y μ ν) x := fun μ ν =>
    ((g.contDiffOn_gram i μ ν).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)
  have hf := differentiableAt_flat ξ hx
  have ht : ∀ ν, DifferentiableAt ℝ (fun y => ξ.toFun i y ν) x := differentiableAt_euclidean.1
    (((ξ.contDiffOn_toFun i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp))
  obtain ⟨h₁, h₂⟩ := hu
  have hw : DifferentiableAt ℝ (fun y => (Real.sqrt (g.gram i y).det)⁻¹) x := (hd.sqrt h0).inv hs
  refine ⟨?_, fun μ => ?_⟩
  · show DifferentiableAt ℝ (fun y => -∑ ν, ξ.toFun i y ν • u.2 i y ν) x
    fun_prop
  · simp only [UnitField.pairI, starTwo]
    fun_prop

variable {w : Set M} (L : SpinLift P ((univ : Set M) \ (S ∪ w)))

theorem extendedHessian_add_smul_apply (B : FrameOneForm A) {u v : FramePair A} {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (hu : IsDifferentiableAt u i x)
    (hv : IsDifferentiableAt v i x) (c : ℝ) :
    let D := extendedHessian g ([] : Perturbation A univ w) L B
    (D (u + c • v)).1 i x = (D u + c • D v).1 i x ∧
      ∀ μ, (D (u + c • v)).2 i x μ = (D u + c • D v).2 i x μ := by
  have hd : ∀ b : FrameOneForm A,
      Perturbation.gradientDeriv ([] : Perturbation A univ w) g L B b = 0 := fun b => by
    funext j y ν
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  refine ⟨?_, fun μ => ?_⟩
  · have hr := fun ν => pderiv_add_smul (differentiableAt_raised (g := g) hx hu.2 ν)
      (differentiableAt_raised (g := g) hx hv.2 ν) c ν
    simp only [extendedHessian, covAdjoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, raised_add_smul, hr, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Fin.sum_univ_three, mul_add, add_mul, mul_smul_end3, smul_mul_end3]
    module
  · have h1 := fun ν => pderiv_add_smul hu.1 hv.1 c ν
    have h2 := fun ν κ => pderiv_add_smul (hu.2 κ) (hv.2 κ) c ν
    simp only [extendedHessian, hd, add_zero, starTwo, covCurl, covDeriv, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [h1]
    simp only [show ∀ κ, (fun y => u.2 i y κ + c • v.2 i y κ) =
      (fun y => u.2 i y κ) + c • (fun y => v.2 i y κ) from fun κ => rfl, h2, Fin.sum_univ_three,
      mul_add, add_mul, mul_smul_end3, smul_mul_end3]
    module

theorem deformedHessian_add_smul_apply (ξ : UnitField g) (s : ℝ) (B : FrameOneForm A)
    {u v : FramePair A} {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (hu : IsDifferentiableAt u i x) (hv : IsDifferentiableAt v i x) (c : ℝ) :
    let D := deformedHessian ξ ([] : Perturbation A univ w) L s B
    (D (u + c • v)).1 i x = (D u + c • D v).1 i x ∧
      ∀ μ, (D (u + c • v)).2 i x μ = (D u + c • D v).2 i x μ := by
  obtain ⟨a₁, a₂⟩ := extendedHessian_add_smul_apply (g := g) L B hx hu hv c
  obtain ⟨b₁, b₂⟩ := extendedHessian_add_smul_apply (g := g) L B hx
    (isDifferentiableAt_pairI ξ hx hu) (isDifferentiableAt_pairI ξ hx hv) c
  rw [← pairI_add_smul] at b₁
  simp only [← pairI_add_smul] at b₂
  obtain ⟨p₁, p₂⟩ := pairI_congr ξ b₁ b₂
  rw [pairI_add_smul ξ (extendedHessian g [] L B (ξ.pairI u))] at p₁
  refine ⟨?_, fun μ => ?_⟩
  · simp only [deformedHessian, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply] at a₁ p₁ ⊢
    rw [a₁, p₁, pairI_add_smul]
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    module
  · have p := p₂ μ
    rw [pairI_add_smul ξ (extendedHessian g [] L B (ξ.pairI u))] at p
    have a := a₂ μ
    simp only [deformedHessian, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply] at a p ⊢
    rw [a, p, pairI_add_smul]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    module

theorem pathOperator_add_smul (ξ : UnitField g) (B : ℝ → FrameOneForm A) (s : ℝ → ℝ)
    {u v : FramePairPath A} (hu : u ∈ weightedSections P) (hv : v ∈ weightedSections P) (c : ℝ) :
    pathOperator ξ ([] : Perturbation A univ w) L B s (u + c • v) =
      pathOperator ξ ([] : Perturbation A univ w) L B s u +
        c • pathOperator ξ ([] : Perturbation A univ w) L B s v := by
  funext t
  have hd : ∀ {q : FramePairPath A}, q ∈ weightedSections P → ∀ i, ∀ x ∈ A.domain i,
      IsDifferentiableAt (q t) i x ∧ DifferentiableAt ℝ (fun r => (q r).1 i x) t ∧
        ∀ μ, DifferentiableAt ℝ (fun r => (q r).2 i x μ) t := fun {q} hq i x hx => by
    have h₁ := (contDiffAt_fst hq hx t).differentiableAt (by simp)
    have h₂ := fun μ => (contDiffAt_snd hq hx t μ).differentiableAt (by simp)
    have e : DifferentiableAt ℝ (fun y : Coord 3 => (t, y)) x := by fun_prop
    have e' : DifferentiableAt ℝ (fun r : ℝ => (r, x)) t := by fun_prop
    exact ⟨⟨h₁.comp x e, fun μ => (h₂ μ).comp x e⟩,
      DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (q p.1).1 i p.2) t h₁ e',
      fun μ => DifferentiableAt.comp (g := fun p : ℝ × Coord 3 => (q p.1).2 i p.2 μ) t (h₂ μ) e'⟩
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ A.domain i
    · obtain ⟨hu₀, hu₁, -⟩ := hd hu i x hx
      obtain ⟨hv₀, hv₁, -⟩ := hd hv i x hx
      have h := (deformedHessian_add_smul_apply L ξ (s t) (B t) hx hu₀ hv₀ c).1
      simp only [pathOperator, restrictPair, timeDeriv, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, if_pos hx] at h ⊢
      rw [h, deriv_fun_add (g := fun r => c • (v r).1 i x) hu₁ (hv₁.const_smul c),
        deriv_fun_const_smul c hv₁]
      module
    · simp only [pathOperator, restrictPair, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, if_neg hx]
      module
  · by_cases hx : x ∈ A.domain i
    · obtain ⟨hu₀, -, hu₂⟩ := hd hu i x hx
      obtain ⟨hv₀, -, hv₂⟩ := hd hv i x hx
      have h := (deformedHessian_add_smul_apply L ξ (s t) (B t) hx hu₀ hv₀ c).2 μ
      simp only [pathOperator, restrictPair, timeDeriv, Prod.snd_add, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, if_pos hx] at h ⊢
      rw [h, deriv_fun_add (g := fun r => c • (v r).2 i x μ) (hu₂ μ) ((hv₂ μ).const_smul c),
        deriv_fun_const_smul c (hv₂ μ)]
      module
    · simp only [pathOperator, restrictPair, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, if_neg hx]
      module

set_option synthInstance.maxHeartbeats 200000 in
-- the nested product of function spaces makes the search for the scalar action long
/-- Without perturbation the end operator at any 1-form is linear on the weighted sections. -/
theorem isLinearOn_endOperator (ξ : UnitField g) (α : FrameOneForm A) :
    IsLinearOn (endOperator ξ ([] : Perturbation A univ w) L α)
      (weightedSections P) (weightedSections P) := by
  refine ⟨⟨weightedSubmodule P, rfl, fun u v => ?_, fun c u => ?_⟩, weightedSubmodule P, rfl⟩
  · simpa [endOperator] using pathOperator_add_smul L ξ (fun _ => α)
      (fun t => Real.smoothTransition (-t)) u.2 v.2 1
  · have h0 := pathOperator_add_smul L ξ (fun _ => α) (fun t => Real.smoothTransition (-t))
      (zero_mem_weightedSections (P := P)) zero_mem_weightedSections 1
    simp only [one_smul, add_zero, left_eq_add] at h0
    simpa [endOperator, h0] using pathOperator_add_smul L ξ (fun _ => α)
      (fun t => Real.smoothTransition (-t)) (zero_mem_weightedSections (P := P)) u.2 c

end GaugeAnalysis

end
