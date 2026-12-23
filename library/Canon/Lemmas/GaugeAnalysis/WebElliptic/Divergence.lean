/-
The extended Hessian is symmetric up to a divergence.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.InnerEnd
import Mathlib.Analysis.Matrix.PosDef
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeHessian

/-!
# The divergence identity of the extended Hessian

In a chart of a bifold the density of the pointwise product of the Hessian of a pair with another
pair differs from the density of the product the other way round by the divergence of a flux that
is bilinear in the two pairs.

## Main definitions

* `GaugeAnalysis.pairDensity`: the pointwise product of two pairs times the volume density.
* `GaugeAnalysis.greenFlux`: the flux.

## Main results

* `GaugeAnalysis.pairDensity_freePart_sub`: the identity.
-/

open Filter Set InstantonWeb Matrix
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A} {g : BifoldMetric A}

/-- The pointwise product of two pairs in a chart, times the volume density. -/
def pairDensity (g : BifoldMetric A) (i : A.Index) (u v : FramePair A) (x : Coord 3) : ℝ :=
  Real.sqrt (g.gram i x).det * innerEnd (u.1 i x) (v.1 i x) +
    Perturbation.innerDensity g i u.2 v.2 x

/-- The flux whose divergence is the defect of symmetry. -/
def greenFlux (g : BifoldMetric A) (i : A.Index) (u v : FramePair A) (μ : Fin 3) (x : Coord 3) :
    ℝ :=
  innerEnd (raised g u.2 i μ x) (v.1 i x) - innerEnd (u.1 i x) (raised g v.2 i μ x) +
    innerEnd (u.2 i x (μ + 1)) (v.2 i x (μ + 2)) - innerEnd (u.2 i x (μ + 2)) (v.2 i x (μ + 1))

/-- The inverse of a metric is symmetric. -/
theorem inv_gram_symm (g : BifoldMetric A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (μ ν : Fin 3) : (g.gram i x)⁻¹ μ ν = (g.gram i x)⁻¹ ν μ := by
  simpa using (g.posDef_gram i x hx).inv.1.apply ν μ

/-- The product of two pairs is symmetric. -/
theorem pairDensity_comm (g : BifoldMetric A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (u v : FramePair A) : pairDensity g i u v x = pairDensity g i v u x := by
  rw [pairDensity, pairDensity, innerEnd_comm]
  congr 1
  simp only [Perturbation.innerDensity]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
    rw [inv_gram_symm g hx, innerEnd_comm]

/-- The product with the Hessian of a pair. -/
theorem pairDensity_freePart (g : BifoldMetric A) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (u v : FramePair A) :
    pairDensity g i (freePart g B u) v x =
      ∑ μ, innerEnd (covAt (B i) μ (raised g u.2 i μ) x) (v.1 i x) +
        (∑ d, innerEnd (covCurl B u.2 i x (d + 1) (d + 2)) (v.2 i x d) -
          ∑ μ, innerEnd (covAt (B i) μ (u.1 i) x) (raised g v.2 i μ x)) := by
  have hs := (sqrt_det_pos g hx).ne'
  have hfirst : Real.sqrt (g.gram i x).det * innerEnd ((freePart g B u).1 i x) (v.1 i x) =
      ∑ μ, innerEnd (covAt (B i) μ (raised g u.2 i μ) x) (v.1 i x) := by
    rw [show (freePart g B u).1 i x = (Real.sqrt (g.gram i x).det)⁻¹ •
        ∑ μ, covAt (B i) μ (raised g u.2 i μ) x by simp [freePart, hx, covAdjoint, covAt],
      innerEnd_smul_left, innerEnd_sum_left, mul_inv_cancel_left₀ hs]
  have hval : ∀ μ, (freePart g B u).2 i x μ =
      starTwo g (covCurl B u.2) i x μ - covAt (B i) μ (u.1 i) x := fun μ => by
    simp [freePart, hx, covDeriv, covAt]
  have hdel : ∀ d ν, ∑ μ, g.gram i x μ d * (g.gram i x)⁻¹ μ ν = if ν = d then 1 else 0 := by
    intro d ν
    simp only [mul_comm (g.gram i x _ d), inv_gram_symm g hx _ ν, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (g.posDef_gram i x hx).det_pos.ne'),
      Matrix.one_apply]
  have hstar : ∀ ν, ∑ μ, (g.gram i x)⁻¹ μ ν * innerEnd (starTwo g (covCurl B u.2) i x μ)
      (v.2 i x ν) =
      (Real.sqrt (g.gram i x).det)⁻¹ * innerEnd (covCurl B u.2 i x (ν + 1) (ν + 2)) (v.2 i x ν) := by
    intro ν
    simp only [starTwo, innerEnd_smul_left, innerEnd_sum_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ d, ∑ μ, (g.gram i x)⁻¹ μ ν * ((Real.sqrt (g.gram i x).det)⁻¹ *
        (g.gram i x μ d * innerEnd (covCurl B u.2 i x (d + 1) (d + 2)) (v.2 i x ν))) =
        (if ν = d then 1 else 0) * ((Real.sqrt (g.gram i x).det)⁻¹ *
          innerEnd (covCurl B u.2 i x (d + 1) (d + 2)) (v.2 i x ν)) := fun d => by
      rw [← hdel d ν, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => by ring
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hsub : ∀ (μ ν : Fin 3), innerEnd ((freePart g B u).2 i x μ) (v.2 i x ν) =
      innerEnd (starTwo g (covCurl B u.2) i x μ) (v.2 i x ν) -
        innerEnd (covAt (B i) μ (u.1 i) x) (v.2 i x ν) := fun μ ν => by
    rw [hval]
    exact map_sub (innerEndLeft (v.2 i x ν)) _ _
  rw [pairDensity, hfirst]
  congr 1
  simp only [Perturbation.innerDensity, hsub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    simp only [hstar, mul_inv_cancel_left₀ hs]
  · simp only [raised, innerEnd_smul_right, innerEnd_sum_right, Finset.mul_sum]

/-- The covariant curl in the covariant derivatives of the components. -/
theorem covCurl_eq (B b : FrameOneForm A) (i : A.Index) (x : Coord 3) (μ ν : Fin 3) :
    covCurl B b i x μ ν = covAt (B i) μ (fun y => b i y ν) x - covAt (B i) ν (fun y => b i y μ) x := by
  simp only [covCurl, covAt]
  abel

/-- **The divergence identity.**  The defect of symmetry of the Hessian is a divergence. -/
theorem pairDensity_freePart_sub (g : BifoldMetric A) (hB : P.IsConnection B) {u v : FramePair A}
    (hu : u ∈ pairForms P) (hv : v ∈ pairForms P) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    pairDensity g i (freePart g B u) v x - pairDensity g i u (freePart g B v) x =
      ∑ μ, pderiv μ (greenFlux g i u v μ) x := by
  have dR : ∀ {w : FramePair A}, w ∈ pairForms P → ∀ μ,
      DifferentiableAt ℝ (raised g w.2 i μ) x := fun hw μ =>
    ((contDiffOn_raised hw.2 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
      (by simp)
  have dG : ∀ {w : FramePair A}, w ∈ pairForms P → DifferentiableAt ℝ (w.1 i) x := fun hw =>
    differentiableAt_of_isZeroForm hw.1 hx
  have dB : ∀ {w : FramePair A}, w ∈ pairForms P → ∀ μ,
      DifferentiableAt ℝ (fun y => w.2 i y μ) x := fun hw μ =>
    differentiableAt_of_isOneForm hw.2 hx μ
  have hdI : ∀ {f h : Coord 3 → End3}, DifferentiableAt ℝ f x → DifferentiableAt ℝ h x →
      DifferentiableAt ℝ (fun y => innerEnd (f y) (h y)) x := fun hf hh => by
    simp only [innerEnd, div_eq_mul_inv]
    exact (DifferentiableAt.fun_sum fun k _ => (hf.clm_apply (differentiableAt_const _)).inner ℝ
      (hh.clm_apply (differentiableAt_const _))).mul_const _
  have hflux : ∀ μ, pderiv μ (greenFlux g i u v μ) x =
      (innerEnd (covAt (B i) μ (raised g u.2 i μ) x) (v.1 i x) +
          innerEnd (raised g u.2 i μ x) (covAt (B i) μ (v.1 i) x)) -
        (innerEnd (covAt (B i) μ (u.1 i) x) (raised g v.2 i μ x) +
          innerEnd (u.1 i x) (covAt (B i) μ (raised g v.2 i μ) x)) +
        (innerEnd (covAt (B i) μ (fun y => u.2 i y (μ + 1)) x) (v.2 i x (μ + 2)) +
          innerEnd (u.2 i x (μ + 1)) (covAt (B i) μ (fun y => v.2 i y (μ + 2)) x)) -
        (innerEnd (covAt (B i) μ (fun y => u.2 i y (μ + 2)) x) (v.2 i x (μ + 1)) +
          innerEnd (u.2 i x (μ + 2)) (covAt (B i) μ (fun y => v.2 i y (μ + 1)) x)) := by
    intro μ
    have hs := hB.2.2.1 i x μ
    rw [← pderiv_innerEnd hs (dR hu μ) (dG hv), ← pderiv_innerEnd hs (dG hu) (dR hv μ),
      ← pderiv_innerEnd hs (dB hu (μ + 1)) (dB hv (μ + 2)),
      ← pderiv_innerEnd hs (dB hu (μ + 2)) (dB hv (μ + 1))]
    simp only [pderiv]
    rw [show greenFlux g i u v μ = fun y => innerEnd (raised g u.2 i μ y) (v.1 i y) -
      innerEnd (u.1 i y) (raised g v.2 i μ y) + innerEnd (u.2 i y (μ + 1)) (v.2 i y (μ + 2)) -
      innerEnd (u.2 i y (μ + 2)) (v.2 i y (μ + 1)) from rfl]
    rw [fderiv_fun_sub ((((hdI (dR hu μ) (dG hv)).fun_sub (hdI (dG hu) (dR hv μ))).fun_add
        (hdI (dB hu _) (dB hv _)))) (hdI (dB hu _) (dB hv _)),
      fderiv_fun_add ((hdI (dR hu μ) (dG hv)).fun_sub (hdI (dG hu) (dR hv μ)))
        (hdI (dB hu _) (dB hv _)),
      fderiv_fun_sub (hdI (dR hu μ) (dG hv)) (hdI (dG hu) (dR hv μ))]
    rfl
  have hcurl : ∀ (a b : End3) (c : End3), innerEnd (a - b) c = innerEnd a c - innerEnd b c :=
    fun a b c => map_sub (innerEndLeft c) a b
  rw [pairDensity_comm g hx u, pairDensity_freePart g hx, pairDensity_freePart g hx]
  simp only [hflux, covCurl_eq, hcurl, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, innerEnd_comm _ (u.1 i x), innerEnd_comm _ (u.2 i x _),
    innerEnd_comm _ (raised g u.2 i _ x)]
  ring

end GaugeAnalysis

end
