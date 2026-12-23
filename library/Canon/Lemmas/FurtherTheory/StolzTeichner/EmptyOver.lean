import Canon.Lemmas.FurtherTheory.StolzTeichner.BordismOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyCollar

/-!
# The empty collar over a manifold

The empty collar has exactly one smooth map to every manifold, and there is exactly one map between
bordisms with empty core over a manifold.

## Main definitions

* `FurtherTheory.emptyOver I X S`: the empty collar over `S` with its map to the manifold `X`.
* `FurtherTheory.Bordism.Over.unionEmpty B`: a bordism over `X` as the disjoint union of the empty
  one and itself.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S' S : CSManifold.{u}} {f : Hom S' S}

variable (I X S) in
/-- The empty collar with its map to a manifold. -/
def emptyOver : Collar.Over I X S :=
  ⟨emptyCollar S, default⟩

instance : IsEmpty (emptyOver I X S).1.core.space := inferInstanceAs (IsEmpty PEmpty)

namespace Bordism.Over

variable {A₀' A₁' : Collar.Over I X S'} {A₀ A₁ : Collar.Over I X S}

instance {A : Collar.Over I X S} [h : IsEmpty A.1.core.space] : IsEmpty (refl A).core :=
  ⟨fun x => let ⟨y, _⟩ := (core_refl A.1).subset x.2; h.elim y⟩

/-- There is one map between bordisms with empty core over a manifold. -/
instance {B' : Over A₀' A₁'} {B : Over A₀ A₁} [IsEmpty B'.core] [IsEmpty B.core] :
    Unique (Map f B' B) where
  default := ⟨default, Bordism.Map.isFibrewise_of_isEmpty _, Germ.isOver_of_isEmpty _ _ _⟩
  uniq _ := Map.toMap_injective (Subsingleton.elim _ _)

/-- A bordism over a manifold is the disjoint union of the empty one and itself. -/
def unionEmpty (B : Over A₀ A₁) : Union (refl (emptyOver I X S)) B B :=
  ⟨default, .id _, isUnion_id _, Germ.isOver_of_isEmpty _ _ _, Germ.isOver_id _ _⟩

end Bordism.Over

end FurtherTheory

end
