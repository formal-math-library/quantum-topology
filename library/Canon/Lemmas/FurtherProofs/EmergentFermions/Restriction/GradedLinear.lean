/-
The categories of 1-morphisms of graded objects are semisimple.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Graded
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Semisimple

/-!
# The 1-morphisms of graded objects

The 1-morphisms of a fusion 2-category that are read as steps at the points of two graded objects
are closed under finite sums and retracts. So the categories of 1-morphisms of graded objects are
finite semisimple.

* `FurtherProofs.EmergentFermions.GradedMark.mem_of_sum`: sums and retracts.
* `FurtherProofs.EmergentFermions.isFiniteSemisimple_graded`: finite semisimple categories.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {K : Type w} [Monoid K] {R : StepRelation (EndMonoidal MC.tensorUnit.unit) K} [R.IsAdditive]

/-- A 1-morphism whose identity is a sum through 1-morphisms which are read as steps is read as
steps. -/
theorem GradedMark.mem_of_sum (hC : MC.IsLinear k) {a b : M} {s : GradedMark R a}
    {t : GradedMark R b} {f : a ⟶ b} {J : Type} [Fintype J] {g : J → (a ⟶ b)} (i : ∀ j, f ⟶ g j)
    (r : ∀ j, g j ⟶ f) (h : ∑ j, i j ≫ r j = 𝟙 f) (hg : ∀ j, Mem s t (g j)) : Mem s t f :=
  fun m n => by
    have := hC.toLocallyLinear
    have := HigherFusion.precomp_additive k MC.tensorUnit.unit (s.point m)
    have := HigherFusion.postcomp_additive k a (t.back n)
    let F := postcomp a (t.back n) ⋙ precomp MC.tensorUnit.unit (s.point m)
    have hF : ∑ j, F.map (i j) ≫ F.map (r j) = 𝟙 (F.obj f) := by
      simp only [← F.map_comp]
      rw [← F.map_sum, h, F.map_id]
    exact StepRelation.IsAdditive.of_sum (fun j => F.map (i j)) (fun j => F.map (r j)) hF
      fun j => hg j m n

variable (R) in
/-- **The categories of 1-morphisms of graded objects** are finite semisimple. -/
theorem isFiniteSemisimple_graded (hC : IsFusionTwoCategory k MC)
    (X Y : (graded R hC.isLinear).Obj) : Linear.IsFiniteSemisimple k (X ⟶ Y) :=
  have := hC.isLinear.toLocallyLinear
  Restriction.isFiniteSemisimple_hom
    (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple X.obj Y.obj)
    (GradedMark.mem_of_sum hC.isLinear)

end FurtherProofs.EmergentFermions
