/-
Deformations of complete hyperbolic structures in the two forms.
-/
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.DevelopingPair
import Canon.Published2.HyperbolicDeformation.Deformation

/-!
# Deformations of complete hyperbolic structures

A family of hyperbolic structures is a deformation of the complete one in the sense of the proofs
when the developing maps depend continuously on parameter and point together and start at the
identity.  The official deformations are paths in the space of developing pairs, with the topology
of compact convergence, that start at the developing map of the complete structure.  For families of
structures on a manifold with a complete structure the two are the same.

## Main result

* `Published2.Links.HyperbolicStructures.isDeformationOfComplete_iff`: the comparison.
-/

open Hyperbolic (CompleteStructure DevelopingPair UpperHalfSpace)
open Published2.HyperbolicDeformation (IsDeformation)

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **Deformations of the complete structure are the same in the two forms**, for all families `φ`
of hyperbolic structures with developing maps on a manifold with the complete structure `S`. -/
theorem isDeformationOfComplete_iff (φ : unitInterval → DevelopingPair S.homeomorph) :
    Canon.IsDeformationOfComplete (fun t => toOther S (φ t)) ↔
      IsDeformation S.developingPair φ := by
  have hjoint : Continuous φ ↔
      Continuous fun x : unitInterval × UpperHalfSpace => (φ x.1).dev x.2 :=
    continuous_induced_rng.trans
      ⟨fun h => ContinuousMap.continuous_uncurry_of_continuous ⟨_, h⟩,
        fun h => ContinuousMap.continuous_of_continuous_uncurry (DevelopingPair.devMap ∘ φ) h⟩
  refine and_congr (Iff.trans ?_ hjoint.symm) ?_
  · let c := UpperHalfSpace.toOther.toHomeomorph
    refine (c.comp_continuous_iff (f := fun x : unitInterval × Canon.UpperHalfSpace3 =>
      (φ x.1).dev (c.symm x.2))).trans ?_
    exact ((Homeomorph.refl unitInterval).prodCongr c.symm).comp_continuous_iff'
      (f := fun x : unitInterval × UpperHalfSpace => (φ x.1).dev x.2)
  · refine ⟨fun h => funext fun p => ?_, fun h => funext fun q => ?_⟩
    · change (φ 0).dev p = p
      simpa [toOther] using congrFun h (UpperHalfSpace.toOther p)
    · change UpperHalfSpace.toOther ((φ 0).dev _) = q
      rw [h]
      exact IsometryEquiv.apply_symm_apply _ q

end Published2.Links.HyperbolicStructures
