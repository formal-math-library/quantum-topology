import Canon.Lemmas.Surface.NormalCurve
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Curves and isotopies

Periodic curves are maps of the circle, homotopies of such maps are free homotopies of the
curves, and a homeomorphism of a compact surface is carried by an isotopy to a diffeomorphism.

## Main results

* `FurtherProofs.DInvariant.Surface.LoopHomotopic.of_family`
-/

open Set Function

open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

/-- An isotopy moves a closed curve within its free homotopy class. -/
theorem LoopHomotopic.of_family {X : Type*} [TopologicalSpace X] {G : I → X ≃ₜ X}
    (hG : Continuous fun q : I × X => G q.1 q.2) (h0 : G 0 = Homeomorph.refl X) {γ : ℝ → X}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1) : LoopHomotopic γ (fun t => G 1 (γ t)) := by
  refine ⟨fun q => G (Set.projIcc 0 1 zero_le_one q.1) (γ q.2), ?_, fun t => ?_, fun t => ?_,
    fun u t => congrArg (G _) (hp t)⟩
  · exact Continuous.comp (g := fun q : I × X => G q.1 q.2) hG
      (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
        (hγ.comp continuous_snd))
  · simp [Set.projIcc_left, h0]
  · simp [Set.projIcc_right]

end FurtherProofs.DInvariant.Surface
