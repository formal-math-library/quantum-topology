/-
The map of the framed HOMFLYPT skein that runs all components of a link backwards.
-/
import Canon.Lemmas.Homfly.FramedSkein.SkeinReversal

/-!
# The reversal of the framed HOMFLYPT skein

* `Homfly.FramedSkein.reverse`: the class of a link goes to that of the link run backwards.
-/

noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] (a z δ : R)

/-- The linear map of the skein which runs every component of a link backwards. -/
def reverse : FramedSkein o a z δ →ₗ[R] FramedSkein o a z δ :=
  exists_reverse.choose

/-- The reversal on the class of a link: each band is run in the opposite direction. -/
theorem reverse_mk {n : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) :
    reverse o a z δ (mk o a z δ b hb) =
      mk o a z δ (fun i p => b i (-p.1, p.2)) hb.comp_reverse :=
  exists_reverse.choose_spec n b hb

end Homfly.FramedSkein
