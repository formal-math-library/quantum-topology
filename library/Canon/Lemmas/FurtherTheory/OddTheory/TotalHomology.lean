/-
The total integral homology of a space of dimension at most three.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.CompactHomologyFinite

/-!
# Total homology

The integral homology groups of a space in the degrees from `0` to `3`, taken together and without
their grading.  For compact manifolds this group is finitely generated.

## Main definitions

* `FurtherTheory.OddTheory.TotalHomology X`: the total homology.
* `FurtherTheory.OddTheory.totalMap f`: the map of a continuous map.
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace FurtherTheory.OddTheory

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An integral homology group of a space, as an abelian group. -/
def HomologyGroup (n : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

instance (n : ℕ) : AddCommGroup (HomologyGroup n X) :=
  inferInstanceAs (AddCommGroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))

/-- The map of a continuous map on a homology group. -/
def homologyHom (n : ℕ) (f : C(X, Y)) : HomologyGroup n X →+ HomologyGroup n Y :=
  (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f))).toAddMonoidHom

/-- The identity induces the identity. -/
theorem homologyHom_id (n : ℕ) : homologyHom n (ContinuousMap.id X) = AddMonoidHom.id _ := by
  have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [homologyHom, h]
  rfl

/-- Composites induce composites. -/
theorem homologyHom_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) :
    homologyHom n (g.comp f) = (homologyHom n g).comp (homologyHom n f) := by
  have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (g.comp f)) = _ ≫ _ :=
    Functor.map_comp _ (TopCat.ofHom f) (TopCat.ofHom g)
  rw [homologyHom, h]
  rfl

/-- The **total homology** of a space: its integral homology groups in the degrees from `0` to `3`,
taken together. -/
abbrev TotalHomology (X : Type) [TopologicalSpace X] : Type :=
  (n : Fin 4) → HomologyGroup n X

/-- The map of a continuous map on total homology. -/
def totalMap (f : C(X, Y)) : TotalHomology X →+ TotalHomology Y where
  toFun x n := homologyHom n f (x n)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- The identity induces the identity. -/
theorem totalMap_id : totalMap (ContinuousMap.id X) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x => funext fun n => DFunLike.congr_fun (homologyHom_id n) (x n)

/-- Composites induce composites. -/
theorem totalMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    totalMap (g.comp f) = (totalMap g).comp (totalMap f) :=
  AddMonoidHom.ext fun x => funext fun n => DFunLike.congr_fun (homologyHom_comp n g f) (x n)

/-- The homology groups of a compact manifold are finitely generated. -/
theorem finite_homologyGroup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [CompactSpace M] (n : ℕ) :
    Module.Finite ℤ (HomologyGroup n M) := by
  obtain ⟨N, h, -⟩ := exists_isHomologyFinite_of_compactSpace I M
  have key : ∀ A : ModuleCat.{0} ℤ, Module.Finite ℤ A →
      @Module.Finite ℤ A _ _ (AddCommGroup.toIntModule A) := fun A hA => by
    convert hA
    exact Subsingleton.elim _ _
  exact key _ (h n)

/-- The total homology of a compact manifold is finitely generated. -/
theorem finite_totalHomology {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [CompactSpace M] : Module.Finite ℤ (TotalHomology M) :=
  have := finite_homologyGroup I M
  inferInstance

end FurtherTheory.OddTheory

end
