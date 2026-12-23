/-
The part of order zero of the deformation operator depends continuously on the point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# The part of order zero of the deformation operator

## Main result

* `FurtherProofs.PropertyP.continuous_deformationPotential`: for a continuous connection the part
  of order zero is a continuous function of the point.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The part of order zero of the deformation operator is continuous. -/
theorem continuous_deformationPotential (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, Continuous (A i)) : Continuous (deformationPotential he A) := by
  have hl : ∀ i (v : ℍ[ℝ]), Continuous fun x => ⁅A i x, v⁆ := fun i v =>
    ((hA i).mul continuous_const).sub (continuous_const.mul (hA i))
  have hc : ∀ j l k (v : ℍ[ℝ]), Continuous fun x => structureFunction he j l k x • v :=
    fun j l k v => (contMDiff_structureFunction he j l k).continuous.smul continuous_const
  refine continuous_clm_apply.2 fun a => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero, frameDivergence]
    exact continuous_finsetSum _ fun k _ => ((continuous_finsetSum _ fun l _ =>
      (contMDiff_structureFunction he _ _ _).continuous).smul continuous_const).add (hl k _)
  · exact (((hl _ _).sub (hl _ _)).sub (continuous_finsetSum _ fun k _ => hc _ _ k _)).add
      (((hl _ _).sub (hl _ _)).sub (continuous_finsetSum _ fun k _ => hc _ _ k _))

end FurtherProofs.PropertyP
