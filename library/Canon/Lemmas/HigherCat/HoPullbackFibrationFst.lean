import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Pullbacks along a Kan fibration in the first variable

A pullback square of a Kan fibration `f` and a map `g` maps to the homotopy fibre product of `f`
and `g` by a weak homotopy equivalence, with no condition on the simplicial sets: the homotopy
fibre product is the pullback along `f` of the mapping path space of `g`, onto which the source
of `g` includes with a homotopy inverse.

## Main statements

* `HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {W X Y Z : SSet.{u}}

/-- The comparison map from a pullback of a Kan fibration to the homotopy fibre product, by
constant paths, is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_lift_of_fibration_fst {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f] (h : IsPullback a b f g) :
    IsWeakEquivalence (hoPullback.lift h.w) := by
  have hf : f ≫ 𝟙 Z = f ≫ 𝟙 Z := rfl
  have hg : g ≫ 𝟙 Z = 𝟙 Y ≫ g := by simp
  have sq : ∀ (f' : X ⟶ Z) (e : f' ≫ 𝟙 Z = f ≫ 𝟙 Z),
      IsPullback (hoPullback.map (f := f') (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) e hg)
        (hoPullback.fst f' g) (hoPullback.fst (𝟙 Z) g) f := by
    intro f' e
    obtain rfl : f' = f ≫ 𝟙 Z := by simpa using e
    exact isPullback_hoPullback_map_fst f (𝟙 Z) g
  have sq' := sq f hf
  have : Fibration (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) hf hg) :=
    fibration_of_isPullback sq'.flip
  refine isWeakEquivalence_of_isPullback_of_homotopyInverse
    (p := hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) hf hg)
    (f := hoPullback.lift (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g) (by simp))
    (hoPullback.snd (𝟙 Z) g) ?_ ?_ (q := b) ?_
  · rw [hoPullback.lift_snd]
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := hoPullback.deformationEnd g
        h₀ := hoPullback.ι₀_deformationEnd g
        h₁ := hoPullback.ι₁_deformationEnd g
        rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine IsPullback.of_right ?_ ?_ sq'.flip
    · rw [hoPullback.lift_fst, hoPullback.lift_fst]
      exact h
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst_assoc, Category.assoc,
          hoPullback.lift_fst, h.w]
      · rw [Category.assoc, hoPullback.map_snd, hoPullback.lift_snd_assoc, Category.assoc,
          hoPullback.lift_snd]
      · rw [Category.assoc, hoPullback.map_path, hoPullback.lift_path_assoc, Category.assoc,
          hoPullback.lift_path, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp, reassoc_of% h.w]

end HigherCat
