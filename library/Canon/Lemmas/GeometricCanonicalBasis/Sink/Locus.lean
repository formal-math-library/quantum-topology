import Canon.Lemmas.GeometricCanonicalBasis.FlagProper

/-!
# The strata of the space of representations at a vertex

Let `i` be a vertex of a graph. The representations with a stable flag of type `(n i, d - n i)` form
a closed subset of the space of representations of dimension vector `d`.

## Main definitions

* `sinkLocus`: this closed subset.
* `sinkType`: the type of flags that begin with `i`, split off from a given type.
-/

universe u

open TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I) (k : Type u) [Field k] (d : I → ℕ)
  {m : ℕ} (i : I)

/-- The representations with a stable flag of a given type form a closed subset. -/
theorem isClosed_range_flagMap (ν : Fin m → I → ℕ) : IsClosed (Set.range (flagMap out inn k d ν)) :=
  have := isProper_flagMap (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  (flagMap out inn k d ν).isClosedMap.isClosed_range

open Classical in
/-- The closed subset of the representations with a stable flag of type `(n i, d - n i)`. -/
noncomputable def sinkLocus (n : ℕ) : Closeds (repSpace out inn k d) where
  carrier := Set.range (flagMap out inn k d ![Pi.single i n, d - Pi.single i n])
  isClosed' := isClosed_range_flagMap out inn k d _

open Classical in
/-- The type `(a_1 i, ..., a_m i, w_1 - a_1 i, ..., w_m - a_m i)`. -/
noncomputable def sinkType (a : Fin m → ℕ) (w : Fin m → I → ℕ) : Fin (m + m) → I → ℕ :=
  Fin.append (fun r ↦ Pi.single i (a r)) fun r ↦ w r - Pi.single i (a r)

end ComparisonTheorems.GeometricCanonicalBasis
