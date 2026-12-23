import Canon.Lemmas.FurtherTheory.StolzTeichner.BordismOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.DisjointUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnionUnique

/-!
# Disjoint unions of bordisms are invertible maps

The maps of bordisms over a manifold are invertible on the fibres of the cores.  The inclusions of
two bordisms in their disjoint union are not, but they occur only in pairs: two maps from `B` and
`C` to a bordism `D` make it their disjoint union if and only if they are the inclusions in a fixed
disjoint union, followed by an invertible map to `D`.

## Main definitions and results

* `FurtherTheory.Bordism.Over.Union.comp w φ`: a disjoint union followed by an invertible map.
* `FurtherTheory.Bordism.Over.exists_union_forall_bijective`: every disjoint union of `B` and `C`
  arises in this way from one of them, by exactly one map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

/-- Two jointly bijective germs stay so when a bijective one follows. -/
theorem CSManifold.Germ.bijective_sumElim_comp {K L M N : CSManifold.{0}} {A : Set K.space}
    {B : Set L.space} {P : Set M.space} {C : Set N.space} {l : Germ A P} {r : Germ B P}
    {φ : Germ P C} (h : Function.Bijective (Sum.elim l.toFun r.toFun))
    (hφ : Function.Bijective φ.toFun) :
    Function.Bijective (Sum.elim (φ.comp l).toFun (φ.comp r).toFun) := by
  refine (congrArg Function.Bijective (funext ?_)).mp (hφ.comp h)
  rintro (x | x)
  exacts [(Germ.toFun_comp φ l x).symm, (Germ.toFun_comp φ r x).symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S : CSManifold.{0}}

namespace Bordism.Over

variable {A₀ A₁ C₀ C₁ D₀ D₁ P₀ P₁ : Collar.Over I X S} {B : Over A₀ A₁} {C : Over C₀ C₁}
  {P : Over P₀ P₁} {D : Over D₀ D₁}

/-- A disjoint union `P` of two bordisms, followed by a map to `D`, which is invertible, makes `D`
their disjoint union. -/
def Union.comp (w : Union B C P) (φ : Map (.id S) P D) : Union B C D where
  left := φ.toMap.comp w.left
  right := φ.toMap.comp w.right
  isUnion :=
    have h := φ.toMap.isFibrewise_iff.1 φ.isFibrewise
    ⟨Germ.bijective_sumElim_comp w.isUnion.1 h.1, Germ.bijective_sumElim_comp w.isUnion.2.1 h.2.1,
      Germ.bijective_sumElim_comp w.isUnion.2.2 h.2.2⟩
  isOver_left := φ.isOver.comp w.isOver_left
  isOver_right := φ.isOver.comp w.isOver_right

/-- If `P` is a disjoint union of `B` and `C`, then the ways to see `D` as their disjoint union are
the maps from `P` to `D`. -/
theorem Union.bijective_comp (w : Union B C P) (D : Over D₀ D₁) :
    Function.Bijective fun φ : Map (.id S) P D => w.comp φ := by
  refine ⟨fun φ ψ h => ?_, fun w' => ?_⟩
  · exact (w.existsUnique_map (w.comp ψ)).unique ⟨congrArg Union.left h, congrArg Union.right h⟩
      ⟨rfl, rfl⟩
  · obtain ⟨φ, hφ, -⟩ := w.existsUnique_map w'
    exact ⟨φ, Union.ext hφ.1 hφ.2⟩

/-- **Disjoint unions of bordisms are invertible maps.**  Two bordisms `B` and `C` over a manifold
have a disjoint union `P`, and the ways to see a bordism `D` as their disjoint union are the maps
from `P` to `D`, all of which are invertible. -/
theorem exists_union_forall_bijective (B : Over A₀ A₁) (C : Over C₀ C₁) :
    ∃ (P₀ P₁ : Collar.Over I X S) (P : Over P₀ P₁) (w : Union B C P),
      ∀ {D₀ D₁ : Collar.Over I X S} (D : Over D₀ D₁),
        Function.Bijective fun φ : Map (.id S) P D => w.comp φ :=
  let ⟨P₀, P₁, P, ⟨w⟩⟩ := exists_union B C
  ⟨P₀, P₁, P, w, w.bijective_comp⟩

end Bordism.Over

end FurtherTheory
