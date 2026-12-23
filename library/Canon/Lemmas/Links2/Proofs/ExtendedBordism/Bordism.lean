/-
Bordisms of points as curves in a Hilbert space and as official bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedEssSurj
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedPoints
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedUnoriented
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Points and bordisms between them

In the proofs the objects of the bordism bicategory are compact sets of points of `ℓ²` with signs,
`Canon.BordismPoints`, and a bordism `Canon.MooreBordism X Y` between two of them is a curve in
`ℝ × ℓ²` with a length, prolonged by cylinders.  The points are an official closed manifold, and the
part of the curve over its length is an official bordism.  Every official closed manifold of
dimension zero is diffeomorphic to one that arises so, and every official bordism between such
manifolds is equivalent to one that arises so.  This holds for oriented manifolds, with signs in
`ℤˣ`, and for manifolds without orientation, with one sign.

## Main results

* `Published2.Links.ExtendedBordism.exists_diffeomorphic_orientedPoints`,
  `Published2.Links.ExtendedBordism.exists_diffeomorph_pointManifold`: the objects.
* `Published2.Links.ExtendedBordism.exists_equiv_orientedSlab`,
  `Published2.Links.ExtendedBordism.exists_equiv_slab`: the bordisms.
-/

open Bridge.Bord2
open scoped Manifold ContDiff

namespace Published2.Links.ExtendedBordism

/-- **Signed points.**  Every official closed oriented manifold of dimension zero is diffeomorphic,
with its orientation, to a set of signed points of the proofs. -/
theorem exists_diffeomorphic_orientedPoints (M : BordismB.ClosedOrientedManifold 0) :
    ∃ X : Canon.BordismPoints ℤˣ, M.orientation.Diffeomorphic (orientedPoints X).orientation :=
  exists_points M

/-- **Oriented bordisms of points.**  Every official oriented bordism between two sets of signed
points is equivalent to a bordism of the proofs. -/
theorem exists_equiv_orientedSlab {X Y : Canon.BordismPoints ℤˣ}
    (W : BordismB (orientedPoints X) (orientedPoints Y)) :
    ∃ M : Canon.MooreBordism X Y, W.Equiv (orientedSlab M) :=
  (nonempty_collarDiffeo_orientedSlab W).imp fun _ => BordismB.CollarDiffeo.nonempty_iff_equiv.1

variable {ε : Type} [InvolutiveNeg ε] [Unique ε]

variable (ε) in
/-- **Points without orientation.**  Every official closed manifold of dimension zero is
diffeomorphic to a set of points of the proofs. -/
theorem exists_diffeomorph_pointManifold (M : Unoriented.BordismB.ClosedManifold 0) :
    ∃ X : Canon.BordismPoints ε, Nonempty (M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ (pointManifold X).carrier) :=
  exists_points_of_unique ε M

/-- **Bordisms of points without orientation.**  Every official bordism between two sets of points
is equivalent to a bordism of the proofs. -/
theorem exists_equiv_slab {X Y : Canon.BordismPoints ε}
    (W : Unoriented.BordismB (pointManifold X) (pointManifold Y)) :
    ∃ M : Canon.MooreBordism X Y, W.Equiv (slab M) :=
  (nonempty_collarDiffeo_slab W).imp fun _ ⟨p⟩ => ⟨p.toDiffeomorph, p.inCollar, p.outCollar⟩

end Published2.Links.ExtendedBordism
