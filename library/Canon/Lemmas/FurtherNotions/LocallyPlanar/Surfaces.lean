/-
A punctured sphere and punctured tori.
-/
import Canon.Lemmas.FurtherNotions.LocallyPlanar.CyclicTorus
import Canon.Lemmas.Surface.TetrahedralSphereType

/-!
# Punctured surfaces for the tests of locally planar surfaces

## Main definitions

* `FurtherNotions.LocallyPlanar.tetrahedron`: the sphere with four punctures, as the boundary of a
  tetrahedron without its corners.
* `FurtherNotions.LocallyPlanar.multiPuncturedTorus N`: the torus with `N` punctures.
-/

open Set Surface

namespace FurtherNotions.LocallyPlanar

/-- The boundary of a tetrahedron without the four corners, included in the whole boundary. -/
def tetrahedron : ↥(TetrahedralSphere.corners : Set TetrahedralSphere.Space)ᶜ →
    TetrahedralSphere.Space :=
  Subtype.val

/-- The tetrahedron without its corners is a sphere with four punctures. -/
theorem isPuncturedSurface_tetrahedron : IsPuncturedSurface tetrahedron 0 4 :=
  TetrahedralSphere.isPuncturedSurface_val

/-- The torus without the `N` points `(ζ, 1)` with `ζ ^ N = 1`, included in the torus. -/
def multiPuncturedTorus (N : ℕ) :
    ↥{p : Circle × Circle | p.1 ^ N = 1 ∧ p.2 = 1}ᶜ → Circle × Circle :=
  Subtype.val

/-- The torus without `N` points has `N` punctures. -/
theorem isPuncturedSurface_multiPuncturedTorus (N : ℕ) [NeZero N] :
    IsPuncturedSurface (multiPuncturedTorus N) 1 N := by
  have h : {p : Circle × Circle | p.1 ^ N = 1 ∧ p.2 = 1} = CyclicTorus.punctures N := by
    ext p
    simp +contextual [CyclicTorus.punctures, CyclicTorus.cover, Prod.ext_iff]
  unfold multiPuncturedTorus
  rw [h]
  exact CyclicTorus.isPuncturedSurface_val

end FurtherNotions.LocallyPlanar
