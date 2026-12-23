/-
Cells of the 3-category of the even and the odd line, and functors that are linear over the signs.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.FurtherNotions.CircleModels.GradedLines

/-!
# Values in the 3-category of the two lines

In the 3-category of the even and the odd line every object is the unit and lies over every other
one, and so does every 1-morphism. Between its 2-morphisms the parallel 3-morphisms are `η` and
`-η`, so a functor to labelled objects is linear over the signs if it sends two different parallel
morphisms to morphisms that differ by a given label, the action of `-1`.

* `FurtherNotions.CircleModels.IsSignLinear s G`: the functor `G` is linear over the signs, where `-1`
  acts by the label `s`.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

namespace FurtherNotions.CircleModels

/-! ### Objects and 1-morphisms -/

instance : Subsingleton lineSpace.Obj :=
  subsingleton_vertices_of_isTerminal (isTerminalFirst (op fun _ => ⦋0⦌))

instance : Subsingleton (lineSpace.curry _⦋1⦌).Obj :=
  subsingleton_vertices_of_isTerminal (isTerminalSecond ⦋1⦌ (op fun _ => ⦋0⦌))

instance (m : SegalGamma) : Nonempty (gradedLines.obj m).Obj :=
  ⟨fun _ => 0⟩

/-- Every object lies over every other one. -/
theorem liesOver (x y : lineSpace.Obj) : LiesOver (𝟙 gradedLines) x y := by
  unfold LiesOver
  rw [Subsingleton.elim (objMap _ x) y]
  exact FurtherTheory.FusionLoops.HigherCat.IsEquivalentObj.refl _ _

/-- Every 1-morphism lies over every other one. -/
theorem arrowLiesOver {x y : lineSpace.Obj} (w : (lineSpace.homSpace x y).Obj)
    (p : (lineSpace.curry _⦋1⦌).Obj) : ArrowLiesOver (𝟙 gradedLines) w p := by
  unfold ArrowLiesOver
  rw [Subsingleton.elim (objMap _ (objMap _ w)) p]
  exact FurtherTheory.FusionLoops.HigherCat.IsEquivalentObj.refl _ _

/-- Every object is a unit. -/
theorem isUnitObj (x : lineSpace.Obj) : TensorCat.IsUnitObj gradedLines x := by
  refine ⟨isSymmetricMonoidal_gradedLines, Classical.arbitrary _, ?_⟩
  rw [Subsingleton.elim (objMap _ _) x]
  exact FurtherTheory.FusionLoops.HigherCat.IsEquivalentObj.refl _ _

/-! ### Signs -/

/-- A functor to labelled objects is linear over the signs, where `-1` acts by the label `s`: the
values of `η` and of `-η`, the two different parallel morphisms, differ by `s`. -/
def IsSignLinear {D : Type*} [Category D] {b : ZMod 2 →+ ZMod 2 →+ ZMod 2} (s : ZMod 2)
    (G : D ⥤ Labelled b) : Prop :=
  ∀ ⦃S T : D⦄ (η θ : S ⟶ T), η ≠ θ → Labelled.label (G.map θ) = Labelled.label (G.map η) + s

variable {D : Type*} [Category D] {b : ZMod 2 →+ ZMod 2 →+ ZMod 2} (G : D ⥤ Labelled b)

/-- A faithful functor is linear where `-1` acts by the odd label. -/
theorem isSignLinear_one [G.Faithful] : IsSignLinear 1 G := fun _ _ η θ h => by
  have key : ∀ i j : ZMod 2, i ≠ j → j = i + 1 := by decide
  exact key _ _ fun e => h (G.map_injective (Labelled.hom_ext e))

variable {G}

/-- An equivalence is linear only where `-1` acts by the odd label. -/
theorem IsSignLinear.eq_one [G.IsEquivalence] {s : ZMod 2} (h : IsSignLinear s G) : s = 1 := by
  have key : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  let S := G.objPreimage ⟨0⟩
  let θ : S ⟶ S := G.preimage ⟨1, rfl⟩
  have hθ : Labelled.label (G.map θ) = 1 := congrArg Labelled.label (G.map_preimage _)
  have hn : 𝟙 S ≠ θ := fun e => by
    rw [← e, G.map_id, Labelled.label_id] at hθ
    exact zero_ne_one hθ
  have e := h _ _ hn
  rwa [hθ, G.map_id, Labelled.label_id, zero_add, eq_comm] at e

end FurtherNotions.CircleModels
