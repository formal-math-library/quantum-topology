/-
Identities and composites of bordisms of points in the proofs and officially.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Functor
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedFunctor
import Canon.Published2.Bordism.Cylinder

/-!
# Identities and composites of bordisms of points

In the proofs a bordism between sets of points of `ℓ²` is a curve in `ℝ × ℓ²` with a length, the
identity is the product with a line, of length zero, and the composite of two bordisms follows the
first one by the translate of the second.  The official bordism of an identity is the cylinder, and
that of a composite is the gluing.  This holds for oriented manifolds, with signs in `ℤˣ`, and for
manifolds without orientation, with any signs.

## Main results

* `Published2.Links.ExtendedBordism.orientedSlab_id_equiv`,
  `Published2.Links.ExtendedBordism.slab_id_equiv`: the identities.
* `Published2.Links.ExtendedBordism.orientedSlab_comp_equiv`,
  `Published2.Links.ExtendedBordism.slab_comp_equiv`: the composites.
-/

open Bridge.Bord2

namespace Published2.Links.ExtendedBordism

/-- **Identities.**  The identity of a set of signed points in the proofs is, as an oriented
bordism, the official cylinder over these points. -/
theorem orientedSlab_id_equiv (X : Canon.BordismPoints ℤˣ) :
    (orientedSlab (Canon.MooreBordism.id X)).Equiv (Bordism.cylinder (orientedPoints X)) :=
  BordismB.CollarDiffeo.nonempty_iff_equiv.1 ⟨slabIdDiffeo X⟩

/-- **Composites.**  The composite in the proofs of two bordisms of signed points is, as an oriented
bordism, the official gluing of the two bordisms. -/
theorem orientedSlab_comp_equiv {X Y Z : Canon.BordismPoints ℤˣ} (M : Canon.MooreBordism X Y)
    (N : Canon.MooreBordism Y Z) :
    (orientedSlab (M.comp N)).Equiv ((orientedSlab M).glue (orientedSlab N)) :=
  BordismB.CollarDiffeo.nonempty_iff_equiv.1 ⟨slabCompDiffeo M N⟩

variable {ε : Type} [InvolutiveNeg ε]

/-- **Identities without orientation.**  The identity of a set of points in the proofs is, as a
bordism without orientation, the official cylinder over these points. -/
theorem slab_id_equiv (X : Canon.BordismPoints ε) :
    (slab (Canon.MooreBordism.id X)).Equiv (Unoriented.BordismB.cylinder (pointManifold X)) :=
  ⟨(unorientedIdDiffeo X).toDiffeomorph, (unorientedIdDiffeo X).inCollar,
    (unorientedIdDiffeo X).outCollar⟩

/-- **Composites without orientation.**  The composite in the proofs of two bordisms of points is,
as a bordism without orientation, the official gluing of the two bordisms. -/
theorem slab_comp_equiv {X Y Z : Canon.BordismPoints ε} (M : Canon.MooreBordism X Y)
    (N : Canon.MooreBordism Y Z) : (slab (M.comp N)).Equiv ((slab M).glue (slab N)) :=
  ⟨(unorientedCompDiffeo M N).toDiffeomorph, (unorientedCompDiffeo M N).inCollar,
    (unorientedCompDiffeo M N).outCollar⟩

end Published2.Links.ExtendedBordism
