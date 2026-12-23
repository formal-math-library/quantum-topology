import Canon.Bridge.Proofs.Bord2.Geometry.SignedFrames
import Canon.Other.Proofs.TQFT.Extended.Cylinder
import Canon.Published2.SignedPoints

/-!
# Finite sets of signed points

The proofs on extended field theories take a finite set of points of a normed space with signs to be
an oriented submanifold of dimension zero. It is the official manifold of signed points
`Published2.SignedPoints.manifold`.

## Main results

* `Published2.Links.Submanifold.ofFiniteDiffeo`: the points are the same.
* `Published2.Links.Submanifold.preserves_ofFiniteDiffeo`: their orientations are the same.
-/

open Canon Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Submanifold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} [Finite S] (s : V → ℤˣ)

/-- The points of a finite set are those of the oriented submanifold that it is with signs. -/
def ofFiniteDiffeo : (SignedPoints.manifold fun p : S => s p).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯
    (SignedSubmanifold.ofFinite S.toFinite s).Space :=
  have := Manifold.discreteTopology_of_chartedSpace_euclidean_zero
    (SignedPoints.manifold fun p : S => s p).carrier
  have := Manifold.discreteTopology_of_chartedSpace_euclidean_zero
    (SignedSubmanifold.ofFinite S.toFinite s).Space
  { toFun p := p
    invFun p := p
    left_inv _ := rfl
    right_inv _ := rfl
    contMDiff_toFun := contMDiff_of_discreteTopology
    contMDiff_invFun := contMDiff_of_discreteTopology }

/-- The diffeomorphism is the identity on the points. -/
theorem incl_ofFiniteDiffeo (p : S) :
    (SignedSubmanifold.ofFinite S.toFinite s).incl (ofFiniteDiffeo s p) = p :=
  rfl

/-- The empty frame is positive for the standard orientation of `ℝ⁰`, also if reversed twice. -/
theorem isPositiveFrame_elim0 (a : ℤˣ) :
    IsPositiveFrame (SignedSubmanifold.orientationOfSign (SignedSubmanifold.orientationOfSign
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 0))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
        (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation) a) a)
      fun i => (Fin.cast finrank_euclideanSpace_fin i).elim0 := by
  have h (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))))) : SignedSubmanifold.orientationOfSign
        (SignedSubmanifold.orientationOfSign o a) a = o := by
    by_cases ha : a = 1
    · simp [SignedSubmanifold.orientationOfSign, ha]
    · simp only [SignedSubmanifold.orientationOfSign, if_neg ha]
      exact neg_neg o
  rw [h, ← Basis.orientation_reindex]
  convert isPositiveFrame_orientation_self _ using 2 with i
  exact (Fin.cast finrank_euclideanSpace_fin i).elim0

/-- **Signed points.** A finite set of points with signs, as an oriented submanifold of dimension
zero in the sense of the proofs, has the official orientation by the signs. -/
theorem preserves_ofFiniteDiffeo : (SignedPoints.manifold fun p : S => s p).orientation.Preserves
    (.ofOther (SignedSubmanifold.ofFinite S.toFinite s).orientation) (ofFiniteDiffeo s) :=
  fun p : S => SignedSubmanifold.preservesAt_of_hasSign (s := s p)
    ((ofFiniteDiffeo s).contMDiff.mdifferentiableAt (by simp)) finrank_euclideanSpace_fin Fin.elim0
    (isPositiveFrame_elim0 (s p)) ⟨p.2, rfl⟩

end Published2.Links.Submanifold
