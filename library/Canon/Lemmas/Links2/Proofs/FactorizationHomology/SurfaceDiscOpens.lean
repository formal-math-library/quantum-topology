import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.DiscPoset
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscOpens

/-!
# The partially ordered set of disc opens of a surface

For a framed or oriented surface with corners the proofs use the open subsets that are images of
embeddings of finite disjoint unions of planes, ordered by inclusion. They are the open subsets that
are diffeomorphic to a finite disjoint union of planes.

## Main definition

* `Published2.Links.DiscOpens.discOpensEquiv`
-/

universe u

open FactorizationHomology

namespace Published2.Links.DiscOpens

/-- **Disc opens of a surface.**  The partially ordered set `Mfld2Op.DiscOpens M` of the proofs is
that of the open subsets of `M` that are diffeomorphic to a finite disjoint union of planes, in a
higher universe; an open subset corresponds to itself. -/
def discOpensEquiv {s : Bool} (M : Surface.{u} s) :
    Mfld2Op.DiscOpens M ≃o DiskOpens.smoothDiskUnions M.corners 2 M where
  toFun V := ⟨V.down.1, isDiscOpen_iff.1 V.down.2⟩
  invFun V := ⟨⟨V.1, isDiscOpen_iff.2 V.2⟩⟩
  map_rel_iff' := Iff.rfl

end Published2.Links.DiscOpens
