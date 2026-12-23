/-
Two versions of the mutation along a sequence of labels.
-/
import Canon.Lemmas.Cluster.Bipartite.ExpansionStep
import Canon.Published2.Cluster.SeedRun

/-!
# Mutation along a sequence of labels

The mutation `Cluster.mutateAlong` of a pair of a cluster and an exchange matrix along a list of
labels is the official mutation `Published2.SeedRun.mutateAlong` along this list.
-/

namespace Published3.Links

/-- **The two mutations along a sequence are equal.** -/
theorem mutateAlong_eq_mutateAlong {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)} :
    Published2.SeedRun.mutateAlong (F := F) (ex := ex) = Cluster.mutateAlong :=
  rfl

end Published3.Links
