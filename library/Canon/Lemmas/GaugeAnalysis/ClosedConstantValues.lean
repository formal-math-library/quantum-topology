/-
Values of the critical set and the Hessian at constant connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereSpectrum
import Canon.Lemmas.GaugeAnalysis.RadialInstanton
import Canon.Lemmas.GaugeAnalysis.SphereFrameForm
import Canon.Lemmas.GaugeAnalysis.SphereGeneric
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.ConstantFamily
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# The critical equation and its linearisation at constant connections

Over the three-sphere in its quaternion frame `c (i, j, k)` has `*F = 2 (c² - c) (i, j, k)`:
it is critical exactly for `c = 0` and `c = 1`, the trivial connection and a gauge transform of it
by a map of degree one, and the Hessian multiplies `(i, j, k)` by `2 (2c - 1)`, the derivative.
On the flat torus at `(i, 0, 0)` the Hessian exchanges `j` and `k` in the expected directions.

* `GaugeAnalysis.const_mem_criticalSet_sphereFamily_iff`: which of the forms `c (i, j, k)` are critical.
* `GaugeAnalysis.hessian_sphereFamily_const`: the Hessian at `c (i, j, k)` along `(i, j, k)`.
* `GaugeAnalysis.exists_kernel_sphereMaurerCartan`: at `(i, j, k)` the kernel has a parallel function
  which is not constant.
* `GaugeAnalysis.hessian_constantFamily_qi`: the Hessian at `(i, 0, 0)` on the torus.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed
open SingularInstanton (imUnit)
open Manifold (RoundThree)

noncomputable section

namespace GaugeAnalysis

/-- Of the forms `c (i, j, k)` on the three-sphere exactly those with `c = 0` and `c = 1` are
critical. -/
theorem const_mem_criticalSet_sphereFamily_iff (π : sphereFamily.Element) (c : ℝ) :
    (fun a _ => c • imUnit a : Form RoundThree) ∈ criticalSet sphereFamily π ↔
      c = 0 ∨ c = 1 := by
  have hconn : IsConnection (fun a _ => c • imUnit a : Form RoundThree) := fun a =>
    ⟨contMDiff_const, fun _ => by simp [imUnit_re]⟩
  simp only [criticalSet, vectorField, gradient_sphereFamily, add_zero, Set.mem_ofPred_eq, hconn,
    true_and]
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) ⟨EuclideanSpace.single 0 1, by simp⟩
    rw [starCurvature_sphereModel_const] at h0
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact (mul_eq_zero.1 (by linarith : c * (c - 1) = 0)).imp id sub_eq_zero.1
    · exact absurd h1 (SingularInstanton.imUnit_ne_zero 0)
  · intro h
    funext a p
    rw [starCurvature_sphereModel_const]
    rcases h with rfl | rfl <;> simp

/-- The gauge transform `(i, j, k)` of the trivial connection is critical. -/
theorem sphereMaurerCartan_mem_criticalSet (π : sphereFamily.Element) :
    sphereMaurerCartan ∈ criticalSet sphereFamily π := by
  have h : sphereMaurerCartan = fun a _ => (1 : ℝ) • imUnit a :=
    funext fun a => funext fun _ => (one_smul ℝ (imUnit a)).symm
  exact h ▸ (const_mem_criticalSet_sphereFamily_iff π 1).2 (Or.inr rfl)

/-- At `c (i, j, k)` the Hessian multiplies the 1-form `(i, j, k)` by `2 (2c - 1)`. -/
theorem hessian_sphereFamily_const (π : sphereFamily.Element) (c : ℝ) :
    hessian sphereFamily π (fun a _ => c • imUnit a) (0, sphereMaurerCartan) =
      ((0 : RoundThree → ℍ[ℝ]), (2 * (2 * c - 1)) • sphereMaurerCartan) := by
  have hc : ∀ (a : Fin 3) (q : ℍ[ℝ]) (p : RoundThree),
      sphereModel.deriv a (fun _ => q) p = 0 := fun a q p =>
    Manifold.frameDeriv_fun_const (e := sphereModel.toFun) (i := a) q p
  have hG : ∀ A b : Form RoundThree, sphereFamily.gradientDeriv π A b = 0 := fun A b => by
    funext a x
    simp [PerturbationFamily.gradientDeriv, gradient_sphereFamily]
  simp only [hessian, hG]
  refine (add_zero _).trans ?_
  have hc' : ∀ (a b : Fin 3) (p : RoundThree), sphereModel.deriv a (sphereMaurerCartan b) p = 0 :=
    fun a b p => hc a (imUnit b) p
  have hm : ∀ (a : Fin 3) (p : RoundThree), sphereMaurerCartan a p = imUnit a := fun _ _ => rfl
  refine Prod.ext (funext fun p => ?_) (funext fun a => funext fun p => ?_)
  · simp [extendedHessian, covAdjoint, hm, hc', Ring.lie_def,
      FarTopology.InstantonClosed.frameDivergence_sphereModel]
  · have hcurl : ∀ i j k, Manifold.structureFunction sphereModel.isFrame i j k p =
        2 * Manifold.epsVec j k i := fun i j k => Manifold.structureFunction_quatFrame i j k p
    fin_cases a <;>
      simp [extendedHessian, covDeriv, starCovCurl, hm, hc', hc, hcurl, Ring.lie_def,
        Pi.zero_def, Fin.sum_univ_three, Manifold.epsVec] <;>
      ext <;> simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

/-- At `(i, j, k)`, a gauge transform of the trivial connection, the kernel of the Hessian has a
function which is parallel for the connection and not constant. -/
theorem exists_kernel_sphereMaurerCartan (π : sphereFamily.Element) :
    ∃ u, IsSmoothPair u ∧ hessian sphereFamily π sphereMaurerCartan u = 0 ∧
      covDeriv sphereModel sphereMaurerCartan u.1 = 0 ∧
        ∀ x, ∃ a, sphereModel.deriv a u.1 x ≠ 0 := by
  obtain ⟨g, hg, hgA⟩ := exists_gaugeTransform_eq_frameForm
  have hgM : gaugeTransform sphereModel g 0 = sphereMaurerCartan := hgA
  have h0 : IsConnection (0 : Form RoundThree) := fun a => ⟨contMDiff_const, fun _ => rfl⟩
  let v : Pair RoundThree := (fun _ => imUnit 0, 0)
  have hv : IsSmoothPair v :=
    ⟨contMDiff_const, fun _ => imUnit_re 0, fun a => ⟨contMDiff_const, fun _ => rfl⟩⟩
  have hd : ∀ (a : Fin 3) (x : RoundThree), sphereModel.deriv a v.1 x = 0 := fun a x =>
    Manifold.frameDeriv_fun_const (e := sphereModel.toFun) (i := a) (imUnit 0) x
  have hd0 : ∀ (a : Fin 3) (x : RoundThree), sphereModel.deriv a (fun _ => (0 : ℍ[ℝ])) x = 0 :=
    fun a x => Manifold.frameDeriv_fun_const (e := sphereModel.toFun) (i := a) (0 : ℍ[ℝ]) x
  have hG : sphereFamily.gradientDeriv π (0 : Form RoundThree) (0 : Form RoundThree) = 0 := by
    funext a x
    simp [PerturbationFamily.gradientDeriv, gradient_sphereFamily]
  have hker : hessian sphereFamily π (0 : Form RoundThree) v = 0 := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [hessian, extendedHessian, covAdjoint, v, Pi.zero_def, hd0, Ring.lie_def]
    · have hGa := congrFun (congrFun hG a) x
      simp only [v] at hd
      simp [hessian, extendedHessian, covDeriv, starCovCurl, v, Pi.zero_def, hd0,
        Ring.lie_def] at hGa ⊢
      simp [hd, hGa]
  let γ : RoundThree → ℍ[ℝ] := fun x => star (g x) * imUnit 0 * g x
  let u : Pair RoundThree := (γ, fun a x => star (g x) * (0 : Form RoundThree) a x * g x)
  have hγ : ∀ x, γ x ≠ 0 := fun x h => SingularInstanton.imUnit_ne_zero 0 <| by
    have := congrArg (fun r => g x * r * star (g x)) h
    simpa [γ, mul_assoc, mul_star_of_mem_gaugeGroup hg, ← mul_assoc (g x)] using this
  have hre : ∀ x, (γ x).re = 0 := fun x =>
    (hv.gaugeConj hg).2.1 x
  have hcov : covDeriv sphereModel sphereMaurerCartan γ = 0 := by
    funext a x
    rw [← hgM, covDeriv, deriv_conj_add_lie sphereModel hg 0 hv.1 a x, hd]
    simp [Ring.lie_def]
  refine ⟨u, hv.gaugeConj hg, ?_, hcov, fun x => ?_⟩
  · rw [← hgM, hessian_gaugeTransform sphereFamily π hg h0 hv, hker]
    exact Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => by simp)
  · by_contra hne
    push Not at hne
    have hcomm : ∀ a : Fin 3, ⁅imUnit a, γ x⁆ = 0 := fun a => by
      have h := congrFun (congrFun hcov a) x
      rw [covDeriv, show sphereModel.deriv a γ x = 0 from hne a, zero_add] at h
      exact h
    have h0' := hcomm 0
    have h1' := hcomm 1
    simp [Ring.lie_def, Quaternion.ext_iff, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK,
      hre x] at h0' h1'
    refine hγ x ?_
    ext <;> simp [hre x] <;> linarith [h0'.2, h1'.1, h1'.2]

/-- At the connection `(i, 0, 0)` of the torus the Hessian sends the 1-form `(0, j, 0)` to the
1-form `(0, 0, 2k)`, the 1-form `(j, 0, 0)` to the function `-2k` and the function `j` to the
1-form `(2k, 0, 0)`. -/
theorem hessian_constantFamily_qi :
    let A : Form (Manifold.FlatTorus 3) := fun a _ => ![imUnit 0, 0, 0] a
    let H := hessian constantFamily constantFamily.zero A
    H (0, fun a _ => ![0, imUnit 1, 0] a) = (0, fun a _ => ![0, 0, (2 : ℝ) • imUnit 2] a) ∧
      H (0, fun a _ => ![imUnit 1, 0, 0] a) = (fun _ => -((2 : ℝ) • imUnit 2), 0) ∧
      H (fun _ => imUnit 1, 0) = (0, fun a _ => ![(2 : ℝ) • imUnit 2, 0, 0] a) := by
  have hc : ∀ (a : Fin 3) (q : ℍ[ℝ]) (p : Manifold.FlatTorus 3),
      torusModel.deriv a (fun _ => q) p = 0 := fun a q p =>
    Manifold.frameDeriv_fun_const (e := torusModel.toFun) (i := a) q p
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hessian, gradientDeriv_constantFamily] <;>
    refine (add_zero _).trans ?_ <;>
    refine Prod.ext (funext fun p => ?_) (funext fun a => funext fun p => ?_) <;>
    (try fin_cases a) <;>
    simp [extendedHessian, covAdjoint, covDeriv, starCovCurl, hc, Ring.lie_def, Pi.zero_def,
      Fin.sum_univ_three, torusModel_frameDivergence, torusModel_structureFunction] <;>
    (try ext) <;> simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;> ring

end GaugeAnalysis

end
