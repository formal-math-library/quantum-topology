/-
The monoids of isotopy classes of stated tangles, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.Stack

/-!
# The monoids of stated tangles

The isotopy classes of the stated tangles of a surface form a monoid, in which a product has its
first factor on top.

## Main definition

* `Published2.Links.StatedTangle.classMulEquiv`: the monoid of the proofs, whose tangles are framed
  curves, is isomorphic to the official monoid, whose tangles are bands.
-/

noncomputable section

open Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : Canon.ManifoldOrientation (𝓡∂ 2) F)

/-- **The monoids of isotopy classes** of stated tangles given by framed curves and by bands are
isomorphic for every oriented surface. -/
def classMulEquiv : TangleClass F ≃* StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ where
  __ := classEquiv o
  map_mul' := by
    rintro ⟨α⟩ ⟨β⟩
    obtain ⟨T, hT⟩ := Quot.exists_rep (classEquiv o (.mk α))
    obtain ⟨U, hU⟩ := Quot.exists_rep (classEquiv o (.mk β))
    change classEquiv o (.mk (α.stack β)) = classEquiv o (.mk α) * classEquiv o (.mk β)
    rw [← hT, ← hU]
    exact (classEquiv_mk_eq_iff o).2
      (represents_stack ((classEquiv_mk_eq_iff o).1 hT.symm) ((classEquiv_mk_eq_iff o).1 hU.symm))

/-- Tangles correspond to the bands that they represent. -/
theorem classMulEquiv_mk_eq_iff {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} : classMulEquiv o (.mk α) = Quot.mk _ T ↔ Represents α T :=
  classEquiv_mk_eq_iff o

end Published2.Links.StatedTangle
