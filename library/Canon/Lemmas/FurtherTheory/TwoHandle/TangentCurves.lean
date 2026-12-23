/-
Circles of the torus of two angles that touch.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknotCurves

/-!
# Touching circles on the torus

On the torus of two angles `x`, `y` the graph `y = 1 - cos x` touches the circle `y = 0` at `x = 0`
and does not meet it elsewhere.

## Main definitions

* `FloerAnalysis.TorusTangent.touching`: the graph.

## Main results

* `FloerAnalysis.TorusTangent.curveA_eq_touching_iff`: the common point.
* `FloerAnalysis.TorusTangent.attaching_touching`: the graph is an attaching family.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.TorusTangent

open TorusCircles FramedUnknot

/-- The circle `y = 1 - cos x`. -/
def touching : Fin 1 → Circle → AngleTorus := graphCurve fun u => Circle.exp (1 - (u : ℂ).re)

/-- The height of the graph. -/
theorem touching_exp (θ : ℝ) :
    Circle.exp (1 - ((Circle.exp θ : Circle) : ℂ).re) = Circle.exp (1 - Real.cos θ) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The velocity of the graph. -/
theorem velocity_touching (i : Fin 1) (x : ℝ) :
    velocity (touching i) (Circle.exp x) = 1 + (Real.sin x : ℂ) * Complex.I :=
  velocity_graphCurve touching_exp i (by simpa using (Real.hasDerivAt_cos x).const_sub 1)

/-- The height of the graph lies between `0` and `2`. -/
theorem height_mem_Icc (u : Circle) : 1 - (u : ℂ).re ∈ Icc (0 : ℝ) 2 := by
  have h := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **The common point** of the graph and the circle `y = 0`. -/
theorem curveA_eq_touching_iff {s t : Circle} : curveA 0 s = touching 0 t ↔ s = 1 ∧ t = 1 := by
  have key : Circle.exp (1 - (t : ℂ).re) = 1 ↔ t = 1 := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
      have ht := height_mem_Icc t
      rw [hn] at ht
      have h0 : n = 0 := by
        have h1 : (-1 : ℝ) < n := by nlinarith [ht.1, Real.two_le_pi]
        have h2 : (n : ℝ) < 1 := by nlinarith [ht.2, Real.two_le_pi]
        have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
        have h2' : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [h0, Int.cast_zero, zero_mul] at hn
      have hre : (t : ℂ).re = 1 := by linarith
      have hsq := Circle.normSq_coe t
      rw [Complex.normSq_apply, hre] at hsq
      exact Circle.ext (Complex.ext hre (by simpa using hsq))
    · rintro rfl
      simp
  constructor
  · intro h
    have h1 : s = t := congrArg Prod.fst h
    have h2 := key.1 (congrArg Prod.snd h).symm
    exact ⟨h1.trans h2, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact Prod.ext rfl (key.2 rfl).symm

/-- The graph as an attaching family. -/
theorem attaching_touching : (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (touching i)) ∧
    Pairwise (Function.onFun Disjoint (range ∘ touching)) ∧
    IsPreconnected (Manifold3.circleSet touching)ᶜ ∧ point ∉ Manifold3.circleSet touching :=
  attaching (isSmoothEmbedding_graphCurve touching_exp (contDiff_const.sub Real.contDiff_cos) 0)
    (fun _ hp _ hq => (isPreconnected_compl_graphCurve (by fun_prop) 0).subset_connectedComponentIn
      hq Subset.rfl hp) fun h => by
      have h' : Circle.exp π = Circle.exp (1 - ((Circle.exp π : Circle) : ℂ).re) :=
        mem_range_graphCurve.1 h
      rw [touching_exp, Real.cos_pi] at h'
      have h3 : Circle.exp (π - 2) = 1 := by
        rw [Circle.exp_sub, h', show (1 : ℝ) - -1 = 2 by norm_num, div_self']
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h3
      have h1 : (0 : ℝ) < n := by nlinarith [Real.pi_gt_three]
      have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega

end FloerAnalysis.TorusTangent

end
