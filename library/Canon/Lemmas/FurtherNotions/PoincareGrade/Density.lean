/-
Polynomials are dense among the vector-valued functions of the three-sphere.
-/
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Canon.Lemmas.FurtherNotions.PoincareGrade.SphereFields

/-!
# Density of the polynomials

A smooth function of the three-sphere that is orthogonal to all polynomials vanishes, by the
theorem of Stone and Weierstrass.

## Main results

* `FurtherNotions.PoincareGrade.eq_zero_of_forall_polynomial`: the density.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace FurtherNotions.PoincareGrade

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The algebra of the polynomial functions of the three-sphere. -/
def polynomialAlgebra : Subalgebra ℝ C(RoundThree, ℝ) :=
  Algebra.adjoin ℝ (Set.range fun η : EuclideanSpace ℝ (Fin 4) =>
    (⟨fun x => ⟪η, x.1⟫, (contMDiff_inner_left η).continuous⟩ : C(RoundThree, ℝ)))

/-- Polynomial functions separate the points. -/
theorem separatesPoints_polynomialAlgebra : polynomialAlgebra.SeparatesPoints := fun x y hxy => by
  refine ⟨_, ⟨_, Algebra.subset_adjoin ⟨x.1 - y.1, rfl⟩, rfl⟩, fun h => hxy (Subtype.ext ?_)⟩
  have h' : ⟪x.1 - y.1, x.1⟫ = ⟪x.1 - y.1, y.1⟫ := h
  rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero, sub_eq_zero] at h'
  exact h'

/-- The product of a polynomial with a polynomial function is a polynomial. -/
theorem exists_polynomial_eq_smul {f : C(RoundThree, ℝ)} (hf : f ∈ polynomialAlgebra) {n : ℕ}
    {v : SphereFields P} (hv : v ∈ polynomials P n) :
    ∃ m, ∃ w ∈ polynomials P m, ∀ x, w x = f x • v x := by
  induction hf using Algebra.adjoin_induction generalizing n v with
  | mem f hf =>
    obtain ⟨η, rfl⟩ := hf
    exact ⟨n + 1, height P η v, height_mem η hv, fun x => rfl⟩
  | algebraMap r => exact ⟨n, r • v, Submodule.smul_mem _ r hv, fun x => rfl⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨m, w, hw, hfw⟩ := ihf hv
    obtain ⟨k, z, hz, hgz⟩ := ihg hv
    exact ⟨max m k, w + z, Submodule.add_mem _ (monotone_polynomials (le_max_left m k) hw)
      (monotone_polynomials (le_max_right m k) hz), fun x => by
        simp [hfw, hgz, add_smul]⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨k, z, hz, hgz⟩ := ihg hv
    obtain ⟨m, w, hw, hfw⟩ := ihf hz
    exact ⟨m, w, hw, fun x => by simp [hfw, hgz, mul_smul]⟩

/-- **Polynomials are dense.** -/
theorem eq_zero_of_forall_polynomial {u : SphereFields P}
    (h : ∀ n, ∀ v ∈ polynomials P n, ⟪u, v⟫ = 0) : u = 0 := by
  set μ := Manifold.frameVolume sphereModel.toFun
  have hi : ∀ {f : RoundThree → ℝ}, Continuous f → Integrable f μ := integrable_sphereModel
  have hc : ∀ p : P, ∀ x, ⟪u x, p⟫ = 0 := fun p => by
    set g : RoundThree → ℝ := fun x => ⟪u x, p⟫ with hg
    have hgc : Continuous g := u.contMDiff.continuous.inner continuous_const
    have hle : ∀ ε > 0, ∫ x, g x * g x ∂μ ≤ ε * ∫ x, |g x| ∂μ := fun ε hε => by
      obtain ⟨f, hf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
        polynomialAlgebra separatesPoints_polynomialAlgebra g hgc ε hε
      have hfc : Continuous f.1 := f.1.continuous
      obtain ⟨m, w, hw, hwf⟩ := exists_polynomial_eq_smul f.2 (constants_le (P := P) 0 ⟨p, rfl⟩)
      have h0 : ∫ x, f.1 x * g x ∂μ = 0 := by
        rw [← h m w hw, FrameFields.inner_def]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hwf, real_inner_smul_right]
        rfl
      have h1 : ∫ x, g x * g x ∂μ = ∫ x, (g x - f.1 x) * g x ∂μ := by
        simp only [sub_mul]
        rw [integral_sub (hi (hgc.fun_mul hgc)) (hi (hfc.fun_mul hgc)), h0, sub_zero]
      rw [h1, ← integral_const_mul]
      refine integral_mono (hi ((hgc.sub hfc).mul hgc)) ((hi hgc.abs).const_mul ε) fun x => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_sub_comm]
      exact (hf x).le
    have h2 : ∫ x, g x * g x ∂μ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
        (integral_nonneg fun x => mul_self_nonneg _)
      have hK : 0 ≤ ∫ x, |g x| ∂μ := integral_nonneg fun x => abs_nonneg _
      refine (hle (ε / (1 + ∫ x, |g x| ∂μ)) (by positivity)).trans ?_
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have := Manifold.isOpenPosMeasure_frameVolume sphereModel.isFrame
    have h3 := ((hgc.mul hgc).ae_eq_iff_eq _ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (hi (hgc.mul hgc))).1 h2)
    exact fun x => mul_self_eq_zero.1 (congrFun h3 x)
  exact FrameFields.ext' (funext fun x => inner_self_eq_zero.1 (hc (u x) x))

end FurtherNotions.PoincareGrade
