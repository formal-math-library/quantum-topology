import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.SpanDiagram.Simplices
import Canon.Lemmas.InfinityCat.SpanDiagram.UniversalSquares

/-!
# Diagrams of forward legs are admissible

A chain, read through the last ends of intervals, is a diagram whose backward legs are identities.
Identities have terminal arrows, the invertible ones, and every functor keeps these, so such a
diagram is admissible for every functor to quasicategories.

## Main results

* `InfinityCat.hasTerminalArrows_id`.
* `InfinityCat.SpanShape.isAdmissible_lastFunctor_comp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The identity of a quasicategory has terminal arrows to all objects. -/
theorem hasTerminalArrows_id (C : SSet.{u}) [hC : Quasicategory C] : HasTerminalArrows (𝟙 C) :=
  let Q : SSet.QCat.{u} := ⟨C, hC⟩
  let adj : InfinityCat.Adjunction (𝟙 Q) (𝟙 Q) :=
    { unit := fst _ _
      counit := fst _ _
      ι₀_unit := ι₀_fst _
      ι₁_unit := ι₁_fst _
      ι₀_counit := ι₀_fst _
      ι₁_counit := ι₁_fst _
      left_triangle := ⟨fst _ _, whiskerLeft_fst _ _, rfl, whiskerLeft_fst _ _⟩
      right_triangle := ⟨fst _ _, whiskerLeft_fst _ _, rfl, whiskerLeft_fst _ _⟩ }
  hasTerminalArrows_of_isStronglyFinal adj.exists_isStronglyFinal_overObjects

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} [∀ X, Quasicategory (F.obj X)]

namespace SpanShape

/-- A chain read through last ends is admissible. -/
theorem isAdmissible_lastFunctor_comp {n : ℕ} (G : Fin (n + 1) ⥤ O) :
    IsAdmissible F (lastFunctor.{u} n ⋙ G) := by
  have hid : ∀ {a b : Fin (n + 1)} (f : a ⟶ b), a = b → IsIso (G.map f) := by
    rintro a _ f rfl
    rw [Subsingleton.elim f (𝟙 a), G.map_id]
    infer_instance
  have hterm : ∀ {a b : Fin (n + 1)} (f : a ⟶ b), a = b → HasTerminalArrows (F.map (G.map f)) := by
    rintro a _ f rfl
    rw [Subsingleton.elim f (𝟙 a), G.map_id, F.map_id]
    exact hasTerminalArrows_id _
  refine ⟨fun h e => hterm ((lastFunctor.{u} n).map (homOfLE h)) e, ?_⟩
  intro x x' y y' hx hy h h' e₁ e₂ _ _ c α hc hα
  let b := G.map ((lastFunctor.{u} n).map (homOfLE hx))
  let b' := G.map ((lastFunctor.{u} n).map (homOfLE hy))
  have := hid ((lastFunctor.{u} n).map (homOfLE hx)) e₁
  have := hid ((lastFunctor.{u} n).map (homOfLE hy)) e₂
  have : (Truncated.mapHomotopyCategory ((truncation 2).map (F.map b))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_isIso (F.map b))
  have : (Truncated.mapHomotopyCategory ((truncation 2).map (F.map b'))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_isIso (F.map b'))
  refine KeepsHomUniversal.isTerminalArrow (KeepsHomUniversal.of_equivalences (b := F.map b)
    (b' := F.map b')) (hterm _ e₁) (hterm _ e₂) ?_ hc hα
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map ((G.map_comp _ _).symm.trans
    ((congrArg G.map (Subsingleton.elim _ _)).trans (G.map_comp _ _)))

end SpanShape

end InfinityCat
