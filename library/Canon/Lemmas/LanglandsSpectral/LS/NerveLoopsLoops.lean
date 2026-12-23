import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.CylinderNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Loops of loops in nerves of categories

A map into the space of loops at a point of the nerve of a category is determined by its values on
vertices, so the loops at every point of this space form a point.

## Main results

* `LanglandsSpectral.isWeakEquivalence_toUnit_loops_loops_nerve`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- **Where maps are determined by their values on vertices, the loops form a point.** -/
theorem isWeakEquivalence_toUnit_loops_of_hom_ext {X : SSet.{u}}
    (hX : ∀ {A : SSet.{u}} {f g : A ⟶ X},
      (∀ a : A _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) → f = g) (z : Δ[0] ⟶ X) :
    IsWeakEquivalence (toUnit (hoPullback z z)) := by
  let t : ∀ A : SSet.{u}, A ⟶ Δ[0] := fun A => SSet.stdSimplex.isTerminalObj₀.from A
  let s : (Δ[0] : SSet.{u}) ⟶ hoPullback z z :=
    hoPullback.mk (𝟙 _) (𝟙 _) (z ≫ pathSpace.const _)
      (by rw [Category.assoc, pathSpace.const_ev, Category.id_comp, Category.comp_id])
      (by rw [Category.assoc, pathSpace.const_ev, Category.id_comp, Category.comp_id])
  have hs : t _ ≫ s = 𝟙 _ := by
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine MonoidalClosed.uncurry_injective (hX fun ⟨i, w⟩ => ?_)
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    have key : ∀ p : hoPullback z z ⟶ pathSpace X,
        (MonoidalClosed.uncurry p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i, w) =
          (p ≫ pathSpace.ev _ i).app _ w := fun p => rfl
    rw [key, key]
    refine congrArg (fun q : hoPullback z z ⟶ X => q.app (op ⦋0⦌) w) ?_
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

section Nerve

variable {C : Type u} [Category.{v} C]

/-- Maps into the loops at a point of a nerve are determined by their values on vertices. -/
theorem loops_nerve_hom_ext {q : (Δ[0] : SSet.{max u v}) ⟶ nerve C} {A : SSet.{max u v}}
    {f g : A ⟶ hoPullback q q} (h : ∀ a, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine MonoidalClosed.uncurry_injective ((cancel_epi (β_ A (Δ[1] : SSet.{max u v})).hom).1 ?_)
  have hev : ∀ (i : Fin 2) (k : A ⟶ hoPullback q q),
      (k ≫ hoPullback.path q q) ≫ pathSpace.ev _ i =
        SSet.stdSimplex.isTerminalObj₀.from A ≫ q := fun i k => by
    rw [Category.assoc]
    match i with
    | 0 => rw [← hoPullback.condition₀, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (k ≫ hoPullback.fst q q)]
    | 1 => rw [← hoPullback.condition₁, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (k ≫ hoPullback.snd q q)]
  have hend : ∀ (i : Fin 2) (k : A ⟶ hoPullback q q),
      lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ (β_ A Δ[1]).hom ≫
        MonoidalClosed.uncurry (k ≫ hoPullback.path q q) =
          SSet.stdSimplex.isTerminalObj₀.from A ≫ q := fun i k => by
    rw [← hev i k, pathSpace.comp_ev, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp [pathSpace.incl])
      (by simp [pathSpace.incl]))
  refine cylinder_hom_ext ((hend 0 f).trans (hend 0 g).symm) ((hend 1 f).trans (hend 1 g).symm)
    fun a => ?_
  -- the value on the cylinder over a vertex comes from the vertex
  let c : (Δ[0] : SSet.{max u v}) ⟶ A := SSet.const a
  have hc : c ≫ f = c ≫ g := by rw [SSet.const_comp, SSet.const_comp, h a]
  let x := (Δ[0] : SSet.{max u v}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0)
  let e := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))
  have key : ∀ k : A ⟶ hoPullback q q,
      (MonoidalClosed.uncurry (k ≫ hoPullback.path q q)).app (op ⦋1⦌) (e, c.app _ x) =
        (MonoidalClosed.uncurry ((c ≫ k) ≫ hoPullback.path q q)).app (op ⦋1⦌) (e, x) := fun k => by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
    rfl
  have hσ : c.app (op ⦋1⦌) x = A.σ 0 a :=
    (SSet.σ_naturality_apply _ _ _).trans (congrArg (A.σ 0) (SSet.const_app_vertex _ _))
  show (MonoidalClosed.uncurry (f ≫ hoPullback.path q q)).app (op ⦋1⦌) (e, A.σ 0 a) =
    (MonoidalClosed.uncurry (g ≫ hoPullback.path q q)).app (op ⦋1⦌) (e, A.σ 0 a)
  rw [← hσ, key f, key g, hc]

/-- **The loops of the loops at a point of a nerve form a point.** -/
theorem isWeakEquivalence_toUnit_loops_loops_nerve {q : (Δ[0] : SSet.{max u v}) ⟶ nerve C}
    (z : Δ[0] ⟶ hoPullback q q) : HigherCat.IsWeakEquivalence (toUnit (hoPullback z z)) :=
  isWeakEquivalence_toUnit_loops_of_hom_ext (fun h => loops_nerve_hom_ext h) z

end Nerve

end LanglandsSpectral

end
