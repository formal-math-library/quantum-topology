/-
Open subsets that are disjoint unions of discs, in the proofs and officially.
-/
import Canon.HomologyTheories.Proofs.Monoidal.DiscPoset
import Canon.Other.Proofs.FactorizationHomology.DiscOpens
import Canon.Published2.DiskOpens

/-!
# Disjoint unions of discs in a manifold

Two lines of proofs speak of the open subsets of a manifold that are homeomorphic to finitely many
copies of `ℝⁿ`, and of the set of them ordered by inclusion.  Both agree with the official partially
ordered set `Published2.DiskOpens.diskUnions n M`.

## Main results

* `Published2.Links.DiskOpens.isDiscUnion_iff` and `Published2.Links.DiskOpens.discOpensEquiv`: for
  every topological space.
* `Published2.Links.DiskOpens.isDiskOpen_iff` and `Published2.Links.DiskOpens.mfldDiscOpensEquiv`:
  for the manifolds of the homology theories.
-/

open TopologicalSpace

namespace Published2.Links.DiskOpens

variable {n : ℕ}

/-- For every topological space `M` an open subset is a union of discs in the sense of the proofs
exactly when it belongs to the official partially ordered set `Disj(M)`. -/
theorem isDiscUnion_iff {M : Type*} [TopologicalSpace M] (U : Opens M) :
    Canon.IsDiscUnion n U ↔ U ∈ Published2.DiskOpens.diskUnions n M :=
  Iff.rfl

/-- For every topological space `M` the partially ordered set `Canon.DiscOpens n M` is the official
one; an open subset corresponds to itself. -/
def discOpensEquiv (n : ℕ) (M : Type*) [TopologicalSpace M] :
    Canon.DiscOpens n M ≃o Published2.DiskOpens.diskUnions n M :=
  OrderIso.setCongr _ _ (Set.ext isDiscUnion_iff)

/-- An open subset of a manifold is a disc open of the homology theories exactly when it belongs to
the official partially ordered set `Disj(M)`. -/
theorem isDiskOpen_iff {M : FactorizationHomology.Mfld n} (V : Opens M) :
    HomologyTheories.IsDiskOpen V ↔ V ∈ Published2.DiskOpens.diskUnions n M :=
  Iff.rfl

/-- The partially ordered set of disc opens of a manifold in the homology theories is the official
one, in a higher universe; an open subset corresponds to itself. -/
def mfldDiscOpensEquiv (M : FactorizationHomology.Mfld n) :
    HomologyTheories.DiscOpens M ≃o Published2.DiskOpens.diskUnions n M where
  toFun V := ⟨V.down.1, isDiskOpen_iff _ |>.1 V.down.2⟩
  invFun V := ⟨⟨V.1, isDiskOpen_iff _ |>.2 V.2⟩⟩
  map_rel_iff' := Iff.rfl

end Published2.Links.DiskOpens
