/-
Spaces of holonomy perturbations exist.
-/
import Canon.Lemmas.InstantonFloer.Closed.CylinderEvalBound
import Canon.Lemmas.InstantonFloer.Closed.GradientFormBounds
import Canon.Lemmas.InstantonFloer.Closed.HolonomyGradient
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeightBound
import Canon.Lemmas.InstantonFloer.Closed.PerturbationDense

/-!
# Spaces of holonomy perturbations exist

On a closed manifold with an oriented frame any cylinder data are the first term of a space of
holonomy perturbations: the gradient of each cylinder function is a sum of weights carried to the
manifold, which is smooth and has the bounds asked, and a dense sequence with dominating weights
gives the space.

## Main results

* `InstantonFloer.Closed.exists_perturbationSpace`: the space with given first data.
* `InstantonFloer.Closed.nonempty_perturbationSpace`: a space exists.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **Any cylinder data are the first term of a space of holonomy perturbations.** -/
theorem exists_perturbationSpace (D₁ : CylinderData M) :
    ∃ P : PerturbationSpace e, P.data 0 = D₁ := by
  refine exists_perturbationSpace_of_bounds e D₁ fun D => ?_
  obtain ⟨N, idx, χ, σ, r, hr1, hr, hχ, hσ, hsupp, hdens, hgrad⟩ :=
    D.exists_isGradient_gradientForm e
  set L := 2 * Real.pi + 2 with hL
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k t => D.q k t.1 t.2 with hqdef
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := D.contMDiff_q
  have himm : ∀ k (t : ℝ × EuclideanSpace ℝ (Fin 2)), ‖t.2‖ ≤ 1 → Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (q k) t) := fun k t ht =>
    D.immersion_q k t.1 t.2 ht
  set W : Fin D.l → Form M → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun j A z =>
    weightFun D.h j (loopArg e L q j A z) with hWdef
  have hW : ∀ j A b, IsConnection A → IsConnection b →
      ContDiff ℝ ∞ fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => W j (A + z.1 • b) z.2 :=
    fun j A b hA hb => (contDiff_weightFun D.contDiff_h j).comp
      (contDiff_loopArg_line e hq L j hA hb)
  have hπ := Real.pi_pos
  have hL1 : L - 1 = 2 * Real.pi + 1 := by rw [hL]; ring
  have hbd := fun (j : Fin D.l) (m n : ℕ) (B : ℝ) =>
    exists_norm_iteratedFDeriv_comp_loopArg_le e (contDiff_weightFun D.contDiff_h j) hq
      (L := L) (by rw [hL]; linarith) j m n B
  have hsupp' : ∀ k a, σ k '' tsupport (χ k a) ⊆
      Icc (-(L - 1)) (L - 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [hL1]; exact hsupp
  have hdens' : ∀ k a, ∃ C, ∀ f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f →
      (∀ z, 0 ≤ f z) → ∫ x in tsupport (χ k a), f (σ k x) ∂Manifold.frameVolume e.toFun ≤
        C * ∫ z in Icc (-(L - 1)) (L - 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
          f z := by
    rw [hL1]
    exact fun k a => (hdens k a).imp fun C hC => hC.2
  have hL0 : 1 ≤ L := by rw [hL]; linarith
  refine ⟨gradientForm e L q D.h idx χ σ, hgrad, fun n A b hA hb =>
    ⟨D.contDiff_eval_family e L hA hb,
      fun a => contMDiff_gradientForm_family e L hq D.contDiff_h hχ hσ hA hb a⟩,
    D.exists_bound_iteratedDeriv_eval e, ?_, ?_, ?_⟩
  · exact fun j m => exists_hasCBound_derivAlong_sum e hq hW hL0 hr1 hbd idx
      hχ hσ hsupp' j m
  · exact fun j m p hp hmp => exists_sobolevNorm_derivAlong_sum_le e hq hW hL0
      hr1 hbd idx hχ hσ hdens' himm hr j m p hp hmp
  · exact exists_sobolevNorm_sum_sub_le e hq hW hL0 hr1 hbd idx hχ hσ hdens' himm

/-- **A space of holonomy perturbations exists.** -/
theorem nonempty_perturbationSpace : Nonempty (PerturbationSpace e) := by
  obtain ⟨D⟩ := nonempty_cylinderData (M := M)
  exact ⟨(exists_perturbationSpace e D).choose⟩

end InstantonFloer.Closed
