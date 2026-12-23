/-
The weighted spaces for the trivial gauge group.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.Gauge.SU2

/-!
# The weighted spaces for the trivial group

The adjoint bundle of the trivial group is zero, and so are the weighted spaces of its sections.

## Main results

* `KapustinWitten.subsingleton_edgeSobolev_bot`: there are no adjoint one-forms but zero.
* `KapustinWitten.subsingleton_edgeLebesgue_bot`: there are no values of the equations but zero.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W (⊥ : Submonoid 𝔸)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {𝒰 : Atlas P o} {lam : ℝ}

/-- The Lie algebra of the trivial group is zero. -/
theorem span_lieAlgebra_bot : Submodule.span ℝ (Gauge.lieAlgebra (⊥ : Submonoid 𝔸)) = ⊥ := by
  rw [show Gauge.lieAlgebra (⊥ : Submonoid 𝔸) = {0} from Gauge.lieAlgebra_bot_eq_singleton_zero]
  exact Submodule.span_singleton_eq_bot.2 rfl

/-- **For the trivial group the space `y^λ H¹₀` is zero.** -/
theorem subsingleton_edgeSobolev_bot : Subsingleton (EdgeSobolev 𝒰 lam) := by
  refine subsingleton_of_forall_eq 0 fun f => Subtype.ext (funext fun c => Lp.ext ?_)
  obtain ⟨j, hj, h1, h2⟩ := f.2
  filter_upwards [hj c, h1.1 c, h2.1 c, Lp.coeFn_zero (OneJet 𝔸 × OneJet 𝔸) 2
    (volume.restrict (𝒰.region c))] with z hz z1 z2 h0
  simp only [span_lieAlgebra_bot, Submodule.mem_bot] at z1 z2
  exact (hz.trans (Prod.ext (Prod.ext (funext z1.1) (funext₂ z1.2))
    (Prod.ext (funext z2.1) (funext₂ z2.2)))).trans h0.symm

/-- **For the trivial group the space `y^λ L²` is zero.** -/
theorem subsingleton_edgeLebesgue_bot : Subsingleton (EdgeLebesgue 𝒰 lam) := by
  refine subsingleton_of_forall_eq 0 fun f => Subtype.ext (funext fun c => Lp.ext ?_)
  obtain ⟨v, hv, h1, -⟩ := f.2
  filter_upwards [hv c, h1 c, Lp.coeFn_zero (Target 𝔸) 2 (volume.restrict (𝒰.region c))]
    with z hz z1 h0
  simp only [span_lieAlgebra_bot, Submodule.mem_bot] at z1
  exact (hz.trans (Prod.ext (funext₂ fun μ ν => (z1.1 μ ν).2)
    (Prod.ext z1.2.1 z1.2.2))).trans h0.symm

end KapustinWitten

end
