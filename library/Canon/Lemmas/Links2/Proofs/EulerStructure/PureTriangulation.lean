import Canon.Lemmas.EulerStructure.Vect.SingularField
import Canon.Lemmas.Links2.EulerStructure.CarrierDeriv
import Canon.Published2.EulerStructure.StiefelField

/-!
# The singular field of a triangulated three-manifold

`EulerVect.singularField` is defined for a triangulation of a three-manifold in which every simplex
lies in a tetrahedron. If the triangulation is of class `C¹`, it is the official Stiefel vector
field.
-/

open Set
open AbstractSimplicialComplex (closedFace)
open scoped Manifold ContDiff

namespace Published2.Links.SingularField

/-- **The singular field of a `C¹` triangulation of a three-manifold** is the official Stiefel
vector field. -/
theorem singularField_eq {M : Type*} [TopologicalSpace M] [ChartedSpace EulerVect.E3 M] [Nonempty M]
    [IsManifold 𝓘(ℝ, EulerVect.E3) ∞ M] {T : TriangulationB M}
    (hT : T.IsOfClass 𝓘(ℝ, EulerVect.E3) 1) (hp : EulerVect.IsPure T) :
    EulerVect.singularField hp = Published2.EulerStructure.stiefelField 𝓘(ℝ, EulerVect.E3) T := by
  funext x
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  obtain ⟨g, hg, hgc, -⟩ := hT.2 s hs
  have hL := ((hgc y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  refine (EulerVect.isCanonicalFieldOn_singularField hT hp univ s hs g hg y hy trivial _ hL).trans
    (Eq.trans (Published2.EulerStructure.mfderivWithin_carrier T hs hg y hy hL (fun i hi => by
      simp [TriangulationB.barycentreField, hi]) ?_).symm ?_)
  · exact (EulerVect.barycentreField_direction hy).2
  · unfold Published2.EulerStructure.stiefelField
    rw [T.toHomeomorph.symm_apply_apply]
    rfl

end Published2.Links.SingularField
