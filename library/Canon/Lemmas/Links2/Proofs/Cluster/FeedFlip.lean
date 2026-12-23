/-
Feeds of ideal triangulations and their flips, of the proofs and of the library.
-/
import Canon.Lemmas.FareySet.FeedTransport
import Canon.Published2.Cluster.FeedFlip

/-!
# Flips of ideal triangulations in the cluster modular groupoid

The proof that the feeds of ideal triangulations have a transport uses its own names for the feed of
a triangulation, for the morphism of a mutation and for the isomorphism of a flip. They are the
official ones for all ideal triangulations.

## Main statements

* `Published2.Links.Cluster.feedObject_eq`: the feed of a triangulation.
* `Published2.Links.Cluster.mutationHom_eq`: the morphism of a mutation.
* `Published2.Links.Cluster.feedFlipHom_eq`, `Published2.Links.Cluster.flipTransport_eq`: the
  transformation of a flip.
-/

open CategoryTheory Cluster FareySet FareySet.IdealTriangulation

namespace Published2.Links.Cluster

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Finite ι] {T T' : IdealTriangulation G p cusp ι}

/-- The feed of an ideal triangulation used in the proofs is the official one. -/
theorem feedObject_eq (T : IdealTriangulation G p cusp ι) : T.feedObject = FeedFlip.feed T := rfl

/-- The morphism of a mutation between the feeds of two ideal triangulations is the official
morphism of that mutation of feeds. -/
theorem mutationHom_eq (k : ι) (μ : Equiv.Perm ι)
    (h : T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed k μ) :
    mutationHom k μ h = FeedFlip.mutation (f := T.indexedFeed) (g := T'.indexedFeed) k μ h := rfl

/-- The morphism of a flip used in the proofs is the official feed cluster transformation of the
flip. -/
theorem feedFlipHom_eq {k : ι} (h : T.IsFlip T' k) : feedFlipHom h = (FeedFlip.flip h).hom := rfl

/-- The isomorphism of a flip used in the proofs is the official one. -/
theorem flipTransport_eq {k : ι} (h : T.IsFlip T' k) :
    flipTransport T T' k h = FeedFlip.flip h := rfl

end Published2.Links.Cluster
