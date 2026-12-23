/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.HoCatLineTwisted

/-!
# Braided structures on the identity of the lines

On the homotopy category of the even and odd lines the identity functor is symmetric monoidal in
more than one way: all its comparisons may have the sign `0`, and all may have the sign `1`.

## Main results

* `HigherCat.exists_braided_lineSgn`
-/

open CategoryTheory MonoidalCategory

namespace HigherCat

attribute [local instance] lineMonoidal lineSymmetric

/-- A functor equal to the identity of the lines keeps the signs of morphisms. -/
theorem lineSgn_map_of_eq {G : hoCat (lineGamma.obj (1 : ℕ)) ⥤ hoCat (lineGamma.obj (1 : ℕ))}
    (hG : G = 𝟭 _) {p q : hoCat (lineGamma.obj (1 : ℕ))} (f : p ⟶ q) :
    lineSgn 0 (G.map f) = lineSgn 0 f := by
  subst hG
  rfl

/-- A functor equal to the identity of the lines is a braided functor whose comparisons all have the
sign `s`. -/
theorem exists_braided_lineSgn
    (G : hoCat (lineGamma.obj (1 : ℕ)) ⥤ hoCat (lineGamma.obj (1 : ℕ))) (hG : G = 𝟭 _)
    (s : ZMod 2) : ∃ F : G.Braided, lineSgn 0 F.ε = s ∧ ∀ X Y, lineSgn 0 (F.μ X Y) = s := by
  subst hG
  refine ⟨@Functor.Braided.mk _ _ _ _ _ _ _ _ _ (Functor.CoreMonoidal.toMonoidal
    { εIso := lineLoopIso _ s
      μIso := fun X Y => lineLoopIso (X ⊗ Y) s
      μIso_hom_natural_left := fun _ _ => lineHom_ext ?_
      μIso_hom_natural_right := fun _ _ => lineHom_ext ?_
      associativity := fun _ _ _ => lineHom_ext ?_
      left_unitality := fun _ => lineHom_ext ?_
      right_unitality := fun _ => lineHom_ext ?_ }) (fun _ _ => lineHom_ext ?_),
    lineSgn_lineLoop _ _, fun _ _ => lineSgn_lineLoop _ _⟩
  all_goals
    simp [lineSgn_comp, lineSgn_lineLoopIso_hom, lineSgn_whiskerLeft, lineSgn_whiskerRight,
      lineSgn_associator_hom, lineSgn_leftUnitor_hom, lineSgn_rightUnitor_hom,
      lineSgn_braiding_hom, add_comm, CharTwo.add_self_eq_zero]
  exact (lineSgn_lineLoop _ _).trans (lineSgn_lineLoop _ _).symm

end HigherCat
