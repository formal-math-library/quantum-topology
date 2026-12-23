import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.FurtherTheory.DualStrata.Flags

/-!
# The dual of the boundary of a triangle

The circle is triangulated by the boundary of a triangle, the edge opposite the vertex `a` with the
sign `(-1) ^ a`.  The strata of its dual are oriented along a positive edge.

## Main definitions

* `FurtherTheory.SurfaceDual.circle`: the triangulated circle.

## Main results

* `FurtherTheory.SurfaceDual.orient_triangle`: the orientations.
-/

open DefectTQFT Finset TriangulationB.simplexBoundaryB

noncomputable section

namespace FurtherTheory.SurfaceDual

open FurtherTheory.DualStrata

universe u

/-- The circle, triangulated by the boundary of the triangle. -/
def circle : OrderedTriangulation (BordismB.ClosedOrientedManifold.sphere 1) where
  toTriangulation := Manifold.sphereTriangulation 1
  isOfClass := SphereModel.isOfClass_sphereTriangulation 1
  sign := (Manifold.sphereTriangulationOrientation 1).sign
  isFundamentalCycle := Manifold.isFundamentalCycle_sphereTriangulation 1

theorem extendSign_circle (a : Fin 3) : extendSign circle.sign (univ.erase a) = (-1) ^ (a : ℕ) :=
  (dif_pos (facet (n := 1) a).2).trans (orientation_sign_facet (n := 1) a)

/-- The dual of the boundary of a triangle along a positive edge, as an end. -/
theorem orient_triangle {D : DefectData.{u} 2} (A : OrbifoldLabels D)
    {K : PreAbstractSimplicialComplex (Fin 3)} {σ : Finset (Fin 3) → ℤˣ}
    (hK : univ.erase 2 ∈ K.faces) (hσ : σ (univ.erase 2) = 1) :
    (A.dualComplex 1 K σ).orient {3} = 1 ∧ (A.dualComplex 1 K σ).orient {1, 3} = -1 ∧
      (A.dualComplex 1 K σ).orient {2, 3} = 1 := by
  have h : ∀ (g : Fin 2 → Fin 3) (j : Fin 2), Function.Injective g → univ.image g = univ.erase 2 →
      (∀ a ≤ j, ∀ b ≤ j, a < b → g a < g b) → (A.dualComplex 1 K σ).orient (flag g j) =
        (-1) ^ (3 - j : ℕ) * ((-1) ^ ((j : ℕ) * (1 - j)) * (-1) ^ inversions (List.ofFn g)) :=
    fun g j hg hu hj => by
      refine (orient_flag hg A (hu ▸ hK) rfl j fun a ha b hb => hj a ha b hb).trans ?_
      rw [hu, hσ, one_mul, one_mul]
  exact ⟨(h ![0, 1] 1 (by decide) (by decide) (by decide)).trans (by decide +kernel),
    (h ![0, 1] 0 (by decide) (by decide) (by decide)).trans (by decide +kernel),
    (h ![1, 0] 0 (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

end FurtherTheory.SurfaceDual

end
