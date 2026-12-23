/-
Means over the group of a twist and the covariant operators, on a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGap

/-!
# Means and covariant operators

The mean over the group of a twist commutes with the covariant derivative of functions and with the
covariant divergence of forms at a connection of the twisted bundle.

## Main results

* `FurtherProofs.PropertyP.IsTwist.covDeriv_twistedMean`: the covariant derivative.
* `FurtherProofs.PropertyP.IsTwist.covAdjoint_twistedMean`: the divergence.
-/

open scoped Manifold ContDiff Quaternion
open Manifold
open InstantonFloer.Closed (Form OrientedFrame covAdjoint)

noncomputable section

namespace FurtherProofs.PropertyP

section Algebra

variable {M G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {f : M → ℍ[ℝ]}

/-- The mean of the bracket with a twisted function. -/
theorem twistedMean_lie (hq : ∀ g, q g ≠ 0) {A : M → ℍ[ℝ]} (hA : IsTwisted q A) :
    twistedMean q (fun x => ⁅A x, f x⁆) = fun x => ⁅A x, twistedMean q f x⁆ := funext fun x => by
  have h1 : ∀ g, translate q g (fun x => ⁅A x, f x⁆) x = ⁅A x, translate q g f x⁆ := fun g => by
    have h2 := translate_mul hq (f := A) (h := f) g x
    have h3 := translate_mul hq (f := f) (h := A) g x
    rw [hA.translate_eq hq] at h2 h3
    rw [Ring.lie_def, ← h2, ← h3]
    simp only [translate, Ring.lie_def, mul_sub, sub_mul]
  simp only [twistedMean, h1]
  simp only [Ring.lie_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, smul_sub,
    mul_smul_comm, smul_mul_assoc]

/-- The mean of a finite sum. -/
theorem twistedMean_sum {κ : Type*} (s : Finset κ) (f : κ → M → ℍ[ℝ]) :
    twistedMean q (fun x => ∑ k ∈ s, f k x) = fun x => ∑ k ∈ s, twistedMean q (f k) x :=
  funext fun x => by
    simp only [twistedMean, translate, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_comm

/-- The mean of the product with an invariant function. -/
theorem twistedMean_smul_fun {r : M → ℝ} (hr : ∀ (g : G) x, r (g • x) = r x) :
    twistedMean q (fun x => r x • f x) = fun x => r x • twistedMean q f x := funext fun x => by
  simp only [twistedMean, translate, hr, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  exact smul_comm _ _ _

end Algebra

namespace IsTwist

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {α : Form M}

/-- The derivative of a mean. -/
theorem deriv_twistedMean (ht : IsTwist e.toFun q) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i : Fin 3) :
    e.deriv i (twistedMean q f) = twistedMean q (e.deriv i f) := funext fun x => by
  have h2 := frameDeriv_clm_apply e.toFun i
    ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ])
    (f := fun y => ∑ g : G, translate q g f y) (x := x)
    ((contMDiff_finsetSum fun g _ => ht.contMDiff_translate hf g).mdifferentiableAt (by simp))
  refine h2.trans ?_
  rw [frameDeriv_sum _ _ fun g _ => ht.contMDiff_translate hf g]
  simp only [ht.frameDeriv_translate hf]
  rfl

/-- **The mean commutes with the covariant derivative.** -/
theorem covDeriv_twistedMean (ht : IsTwist e.toFun q) (hα : IsConnection (𝓡 3) q α) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i : Fin 3) :
    InstantonFloer.Closed.covDeriv e α (twistedMean q f) i =
      twistedMean q (InstantonFloer.Closed.covDeriv e α f i) := by
  have h1 := twistedMean_add (q := q) (e.deriv i f) fun x => ⁅α i x, f x⁆
  rw [twistedMean_lie ht.ne_zero (hα i).2.2, ← ht.deriv_twistedMean hf i] at h1
  exact h1.symm

/-- **The mean commutes with the divergence.** -/
theorem covAdjoint_twistedMean (ht : IsTwist e.toFun q) (hα : IsConnection (𝓡 3) q α) {b : Form M}
    (hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) :
    covAdjoint e α (fun i => twistedMean q (b i)) = twistedMean q (covAdjoint e α b) := by
  have h1 : ∀ i, twistedMean q (fun x => e.deriv i (b i) x +
      frameDivergence e.isFrame i x • b i x + ⁅α i x, b i x⁆) = fun x =>
        e.deriv i (twistedMean q (b i)) x + frameDivergence e.isFrame i x • twistedMean q (b i) x +
          ⁅α i x, twistedMean q (b i) x⁆ := fun i => by
    rw [twistedMean_add (fun x => e.deriv i (b i) x + frameDivergence e.isFrame i x • b i x),
      twistedMean_add (e.deriv i (b i)), twistedMean_lie ht.ne_zero (hα i).2.2,
      twistedMean_smul_fun fun g x => ht.frameDivergence_smul i g x, ht.deriv_twistedMean (hb i)]
  have h2 := twistedMean_smul (q := q) (-1) fun x => ∑ i, (e.deriv i (b i) x +
    frameDivergence e.isFrame i x • b i x + ⁅α i x, b i x⁆)
  rw [twistedMean_sum] at h2
  simp only [h1, neg_one_smul] at h2
  exact h2.symm

end IsTwist

end FurtherProofs.PropertyP
