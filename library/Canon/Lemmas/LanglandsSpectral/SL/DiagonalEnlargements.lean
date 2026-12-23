import Mathlib.CategoryTheory.Category.Basic

/-!
# Spaces of finite subsets, their pairs and their enlargements over a base

For a map `p : P ⟶ S`, to be thought of as the finite subsets of a curve over `S`, the data used to
show that the left adjoint of pullback along `p` is monoidal on extendable sheaves are a space of
pairs with the two projections, the diagonal and the union, and spaces of enlargements of single
subsets and of pairs, with their ends, trivial enlargements and the enlargement of a pair to the
union.

## Main definitions

* `LanglandsSpectral.DiagonalEnlargements`: the data and their relations.
-/

universe v u

namespace LanglandsSpectral

open CategoryTheory

variable {T : Type u} [Category.{v} T]

/-- The pairs over a base with the enlargements of single members and of pairs. -/
structure DiagonalEnlargements {P S : T} (p : P ⟶ S) where
  /-- The pairs. -/
  pairs : T
  /-- The enlargements. -/
  enlarged : T
  /-- The enlargements of pairs. -/
  enlargedPairs : T
  /-- The first member of a pair. -/
  fst : pairs ⟶ P
  /-- The second member of a pair. -/
  snd : pairs ⟶ P
  /-- The diagonal. -/
  diag : P ⟶ pairs
  /-- The union. -/
  union : pairs ⟶ P
  /-- The smaller end of an enlargement. -/
  src : enlarged ⟶ P
  /-- The larger end of an enlargement. -/
  tgt : enlarged ⟶ P
  /-- The trivial enlargement. -/
  trivial : P ⟶ enlarged
  /-- The smaller end of an enlargement of pairs. -/
  srcPair : enlargedPairs ⟶ pairs
  /-- The larger end of an enlargement of pairs. -/
  tgtPair : enlargedPairs ⟶ pairs
  /-- The trivial enlargement of a pair. -/
  trivialPair : pairs ⟶ enlargedPairs
  /-- The enlargement of both members to the union. -/
  toUnion : pairs ⟶ enlargedPairs
  /-- The enlargement of the first members. -/
  enlargedFst : enlargedPairs ⟶ enlarged
  /-- The enlargement of the second members. -/
  enlargedSnd : enlargedPairs ⟶ enlarged
  fst_comp : snd ≫ p = fst ≫ p
  diag_fst : diag ≫ fst = 𝟙 P
  diag_snd : diag ≫ snd = 𝟙 P
  diag_union : diag ≫ union = 𝟙 P
  src_comp : src ≫ p = tgt ≫ p
  trivial_src : trivial ≫ src = 𝟙 P
  trivial_tgt : trivial ≫ tgt = 𝟙 P
  trivialPair_srcPair : trivialPair ≫ srcPair = 𝟙 pairs
  trivialPair_tgtPair : trivialPair ≫ tgtPair = 𝟙 pairs
  toUnion_srcPair : toUnion ≫ srcPair = 𝟙 pairs
  toUnion_tgtPair : toUnion ≫ tgtPair = union ≫ diag
  diag_toUnion : diag ≫ toUnion = diag ≫ trivialPair
  srcPair_fst : srcPair ≫ fst = enlargedFst ≫ src
  srcPair_snd : srcPair ≫ snd = enlargedSnd ≫ src
  tgtPair_fst : tgtPair ≫ fst = enlargedFst ≫ tgt
  tgtPair_snd : tgtPair ≫ snd = enlargedSnd ≫ tgt
  trivialPair_enlargedFst : trivialPair ≫ enlargedFst = fst ≫ trivial
  trivialPair_enlargedSnd : trivialPair ≫ enlargedSnd = snd ≫ trivial

/-- An enlargement of pairs lies over the base compatibly with its two ends. -/
theorem DiagonalEnlargements.srcPair_comp {P S : T} {p : P ⟶ S} (E : DiagonalEnlargements p) :
    E.srcPair ≫ E.fst ≫ p = E.tgtPair ≫ E.fst ≫ p := by
  rw [← Category.assoc, ← Category.assoc, E.srcPair_fst, E.tgtPair_fst, Category.assoc,
    Category.assoc, E.src_comp]

end LanglandsSpectral
