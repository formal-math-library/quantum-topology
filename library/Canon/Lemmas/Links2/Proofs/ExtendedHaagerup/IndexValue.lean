import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Index
import Canon.Published2.ExtendedHaagerup.Index

/-!
# The index of the extended Haagerup connection

The proofs that compute with the connection of the extended Haagerup subfactor fix its index by the
formula for the root of the cubic.  It is the official index.

## Main results

* `indexValue_eq_index`: the two numbers are equal.
-/

namespace Published2.Links.ExtendedHaagerup

/-- The index in the proofs about the extended Haagerup connection is the official index of the
extended Haagerup subfactor. -/
theorem indexValue_eq_index :
    SmallIndexSubfactors.ExtendedHaagerup.indexValue = Published2.ExtendedHaagerup.index :=
  rfl

end Published2.Links.ExtendedHaagerup
