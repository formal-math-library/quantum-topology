import Canon.HigherCat.Core
import Canon.HigherCat.HoCat
import Canon.Lemmas.HigherCat.LoopingReplacement
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Fillings, loops and homology of the objects of a higher category

## Main definitions

* `FurtherProofs.WittPowers.Fills K n`: every map on the boundary of the `n`-simplex extends.
* `FurtherProofs.WittPowers.component K x`: the path component of a vertex.
* `FurtherProofs.WittPowers.loops K x`: the space of loops at a vertex.
* `FurtherProofs.WittPowers.homology n`: integral homology.
* `FurtherProofs.WittPowers.HasTrivialAutomorphisms X x`: every invertible endomorphism of the
  object `x` is joined to the identity.
* `FurtherProofs.WittPowers.HasOnlyTopLoops X x`: the loops at `x` have homotopy in the top
  dimension only, and it has roots.
* `FurtherProofs.WittPowers.coreGamma B`: the spaces of objects of the values of `B`.
-/

open CategoryTheory HigherCat NUpleSimplicialSpace Simplicial Opposite

noncomputable section

namespace FurtherProofs.WittPowers

/-- Every map from the boundary of the `n`-simplex extends to the simplex. -/
abbrev Fills (K : SSet.{0}) (n : ℕ) : Prop :=
  ∀ f : (∂Δ[n] : SSet.{0}) ⟶ K, ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f

/-- The path component of a vertex. -/
abbrev component (K : SSet.{0}) (x : K _⦋0⦌) : SSet.{0} :=
  componentsSubcomplex K {SSet.π₀.mk x}

/-- A vertex as a vertex of its path component. -/
abbrev basePoint (K : SSet.{0}) (x : K _⦋0⦌) : (component K x : SSet.{0}) _⦋0⦌ :=
  ⟨x, mem_componentsSubcomplex_zero.2 rfl⟩

/-- The space of loops at a vertex. -/
abbrev loops (K : SSet.{0}) (x : K _⦋0⦌) : SSet.{0} :=
  hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const x : Δ[0] ⟶ K)

/-- Integral homology in degree `n`. -/
abbrev homology (n : ℕ) : SSet.{0} ⥤ AddCommGrpCat.{0} :=
  SSet.homologyFunctor (AddCommGrpCat.of ℤ) n

/-- Every element of the group is a multiple by every positive integer. -/
abbrev Divisible (A : AddCommGrpCat.{0}) : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∀ a : A, ∃ b : A, N • b = a

/-- Every invertible endomorphism of the object `x` is joined to the identity. -/
abbrev HasTrivialAutomorphisms {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x : X.Obj) : Prop :=
  ∀ f : (X.homSpace x x).Obj, IsIso (hoCat.homMk f) →
    (SSet.π₀.mk f : SSet.π₀ (X.homSpace x x).core) = SSet.π₀.mk (X.idHom x)

/-- The loops at the object `x` have homotopy in the top dimension only: every invertible
endomorphism of `x`, and of its iterated identities below the top dimension, is joined to the
identity, and in the top dimension the endomorphisms are homotopy discrete and the automorphisms
have roots. -/
def HasOnlyTopLoops : {n : ℕ} → (X : NUpleSimplicialSpace.{0} (n + 1)) → X.Obj → Prop
  | 0, X, x => (∀ m ≠ 1, Fills (X.homSpace x x).core m) ∧
      ∀ N : ℕ, N ≠ 0 → ∀ f : Aut (hoCat.mk x), ∃ g : Aut (hoCat.mk x), g ^ N = f
  | _ + 1, X, x => HasTrivialAutomorphisms X x ∧ HasOnlyTopLoops (X.homSpace x x) (X.idHom x)

/-- The spaces of objects of the values of a functor from `Γ` to n-uple simplicial spaces. -/
abbrev coreGamma {n : ℕ} (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : SegalGamma ⥤ SSet.{0} :=
  B ⋙ (evaluation _ _).obj (op (zeroIndex n))

end FurtherProofs.WittPowers

end
