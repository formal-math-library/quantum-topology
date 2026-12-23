/-
Diffeomorphisms of the surface of a diagram that reverse the orientation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateDiagrams
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies

/-!
# Mirrors

A diffeomorphism of surfaces that reverses the orientation makes a marked surface of the one, with
the opposite complex structure, a marked surface of the other.

## Main definitions

* `FurtherProofs.FloerNaturality.mirrorMarked`: the marked surface.
* `FurtherProofs.FloerNaturality.SurfaceMirror`: the diffeomorphisms of the surface of a diagram
  that reverse the orientation and preserve the basepoints.
-/

open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

section Marked

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

omit [RiemannSurface S] [Nonempty S'] in
/-- The identity into the conjugate surface reverses the orientation. -/
theorem det_mfderiv_toConj (p : S) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toConj S) p : ℂ →L[ℝ] ℂ).det < 0 := by
  rw [(hasMFDerivAt_toConj p).mfderiv]
  show LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
  rw [Complex.det_conjLIE]
  norm_num

/-- A surface that is marked by `S'`, with the opposite complex structure, is marked by `S` through
a diffeomorphism that reverses the orientation. -/
def mirrorMarked (ρ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) (Y : MarkedSurface S') :
    MarkedSurface S where
  Carrier := ConjSurface Y.Carrier
  map := (ρ.trans Y.map).trans (conjDiffeo Y.Carrier)
  isOrientationPreservingOn p _ := by
    have h1 := det_mfderiv_comp (g := Y.map) (f := ρ) (x := p)
      ((Y.map.contMDiff _).mdifferentiableAt (by simp))
      ((ρ.contMDiff _).mdifferentiableAt (by simp))
    have h2 := det_mfderiv_comp (g := conjDiffeo Y.Carrier) (f := ρ.trans Y.map) (x := p)
      (((conjDiffeo Y.Carrier).contMDiff _).mdifferentiableAt (by simp))
      (((ρ.trans Y.map).contMDiff _).mdifferentiableAt (by simp))
    refine (mul_pos_of_neg_of_neg (det_mfderiv_toConj _) ?_).trans_eq h2.symm
    exact h1.trans_lt (mul_neg_of_pos_of_neg (Y.isOrientationPreservingOn _ (mem_univ _)) (hρ p))

end Marked

/-- A diffeomorphism of the surface of `E` that reverses the orientation and preserves the
basepoints. -/
structure SurfaceMirror (E : PointedDiagram) where
  /-- The diffeomorphism. -/
  map : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface
  det_neg : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) map p : ℂ →L[ℝ] ℂ).det < 0
  comp_w : map ∘ E.w = E.w

namespace SurfaceMirror

variable {E : PointedDiagram} (X : SurfaceMirror E)

/-- The image of a family of circles. -/
abbrev family (c : CircleFamily E) : CircleFamily E := fun i => X.map ∘ c i

/-- A marked surface with the opposite complex structure, marked by the diffeomorphism first. -/
abbrev marked (Y : MarkedSurface E.Surface) : MarkedSurface E.Surface :=
  mirrorMarked X.map X.det_neg Y

/-- The diffeomorphism as a continuous map. -/
abbrev toMap : C(E.Surface, E.Surface) := X.map.toHomeomorph

/-- The function of maps to the circle whose value at a map is minus that of `χ` at the
diffeomorphism followed by the map. -/
def push (χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ) : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ :=
  -χ.comp (ContinuousMap.compAddMonoidHom' X.toMap)

end SurfaceMirror

end FurtherProofs.FloerNaturality
