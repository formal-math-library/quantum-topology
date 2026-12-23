import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Loops in nerves of categories with at most one map between objects

A map into the nerve of a category with at most one map between any two objects is determined by
its values on vertices, so the space of loops at every point of such a nerve is a point.

## Main results

* `HigherCat.isWeakEquivalence_toUnit_loops_of_isIso`
* `InfinityCat.isWeakEquivalence_toUnit_loops_nerve`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace HigherCat

/-- Weakly contractible loops at every point pass back along isomorphisms. -/
theorem isWeakEquivalence_toUnit_loops_of_isIso {X Y : SSet.{u}} (φ : X ⟶ Y) [IsIso φ]
    (h : ∀ y : Δ[0] ⟶ Y, IsWeakEquivalence (toUnit (hoPullback y y))) (x : Δ[0] ⟶ X) :
    IsWeakEquivalence (toUnit (hoPullback x x)) := by
  let m : hoPullback x x ⟶ hoPullback (x ≫ φ) (x ≫ φ) :=
    hoPullback.map (𝟙 _) (𝟙 _) φ (Category.id_comp _).symm (Category.id_comp _).symm
  let m' : hoPullback (x ≫ φ) (x ≫ φ) ⟶ hoPullback x x :=
    hoPullback.map (𝟙 _) (𝟙 _) (inv φ) (by simp) (by simp)
  have : IsIso m := ⟨m',
    by apply hoPullback.hom_ext <;> simp [m, m'],
    by apply hoPullback.hom_ext <;> simp [m, m']⟩
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso m)).2 (h (x ≫ φ))

end HigherCat

namespace InfinityCat

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

/-- **The loops at a point of the nerve of a thin category form a point.** -/
theorem isWeakEquivalence_toUnit_loops_nerve (z : (Δ[0] : SSet.{max u v}) ⟶ nerve C) :
    HigherCat.IsWeakEquivalence (toUnit (hoPullback z z)) := by
  let t : ∀ A : SSet.{max u v}, A ⟶ Δ[0] := fun A => SSet.stdSimplex.isTerminalObj₀.from A
  let s : (Δ[0] : SSet.{max u v}) ⟶ hoPullback z z :=
    hoPullback.mk (𝟙 _) (𝟙 _) (z ≫ pathSpace.const _)
      (by rw [Category.assoc, pathSpace.const_ev, Category.id_comp, Category.comp_id])
      (by rw [Category.assoc, pathSpace.const_ev, Category.id_comp, Category.comp_id])
  have hs : t _ ≫ s = 𝟙 _ := by
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine MonoidalClosed.uncurry_injective (nerve_hom_ext_of_isThin fun ⟨i, w⟩ => ?_)
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    have key : ∀ p : hoPullback z z ⟶ pathSpace (nerve C),
        (MonoidalClosed.uncurry p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i, w) =
          (p ≫ pathSpace.ev _ i).app _ w := fun p => rfl
    rw [key, key]
    refine congrArg (fun q : hoPullback z z ⟶ nerve C => q.app (op ⦋0⦌) w) ?_
    have hfst : hoPullback.fst z z = t _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have hsnd : hoPullback.snd z z = t _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [Category.assoc, Category.assoc, Category.id_comp, hoPullback.mk_path_assoc,
      Category.assoc, pathSpace.const_ev, Category.comp_id]
    match i with
    | 0 => rw [← hoPullback.condition₀, hfst]
    | 1 => rw [← hoPullback.condition₁, hsnd]

  have : IsIso (t (hoPullback z z)) :=
    ⟨s, hs, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (isWeakEquivalence_of_isIso (t (hoPullback z z))).comp
    isWeakEquivalence_toUnit_stdSimplex_zero

end InfinityCat

end
