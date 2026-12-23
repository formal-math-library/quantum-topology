import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns

/-!
# Splicing disks at the last corner of triangles

A coherent system of orientations of triangles orients the determinant lines over all classes of
triangles so that splicing disks at the three corners multiplies the signs.  The proofs also use
this law for the last corner alone.  It is the notion of a coherent system in the case in which no
disks are oriented at the two other corners.

## Main statements

* `Published2.Links.HolomorphicTriangle.hasOutgoingLaw_iff`: orientations of the determinant lines
  obey the law at the last corner if and only if they belong to a coherent system in which no disks
  are oriented at the other corners.
-/

open Set HeegaardFloer FarFloer.ContactIndependence
open FloerAnalysis (EndomorphismFamily TriangleClass)
open scoped Manifold ContDiff

namespace Published2.Links.HolomorphicTriangle

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

/-- Disks for no path of structures have a coherent orientation. -/
theorem nonempty_coherentOrientation_empty :
    Nonempty (CoherentOrientation (∅ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ) :=
  ⟨{ sign := fun _ _ _ _ _ _ => 1
     sign_eq_one_or := fun _ _ _ _ _ _ h => h.elim
     sign_mul_relSign := fun _ _ _ _ _ _ _ h => h.elim
     sign_transport := fun _ _ _ _ _ _ _ _ h => (h 0 ⟨le_rfl, zero_le_one⟩).1.elim
     sign_reframe := fun _ _ _ _ _ _ _ h => h.elim
     sign_glue := fun _ _ _ _ _ _ _ _ _ _ _ h => h.elim
     sign_sphereSum := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim }⟩

/-- **The law of splicing at the last corner.**  Orientations of the determinant lines over all
classes of triangles obey this law if and only if they belong to a coherent system of orientations
of triangles in which no disks are oriented at the other two corners.  The intersection points at
the first corner have a degree modulo two, which changes along disks by their index. -/
theorem hasOutgoingLaw_iff (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    (oab : CoherentOrientation ∅ Tα Tβ) (obc : CoherentOrientation ∅ Tβ Tγ)
    (oac : CoherentOrientation 𝒥 Tα Tγ) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (degree : ↥(Tα ∩ Tβ) → ZMod 2)
    (hdegree : ∀ ⦃x' x : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x' : X) x) (r : StripRep d X)
      (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator Jab) (stripSections d) (stripTargets d) (stripForms d) →
        degree x' = degree x + (b.m + b.n : ℕ)) :
    o.HasOutgoingLaw oac Jab Jbc Jac ↔
      ∃ O : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 ∅,
        O.toTriangleDeterminantOrientation = o := by
  constructor
  · intro h
    exact ⟨.ofDegree o ⟨hdegree, fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim, h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim⟩ fun _ hx => hx.elim, rfl⟩
  · rintro ⟨O, rfl⟩
    exact O.hasOutgoingLaw

end Published2.Links.HolomorphicTriangle
