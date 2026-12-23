import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamPoints
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint

/-!
# Sections of the de Rham prestack at rational points

A rational point `p` of `Y` gives a section of `Y_dR`, and different points give different
sections.

## Main results

* `LanglandsTheory.deRhamSection`: the section of `Y_dR` at a rational point.
* `LanglandsTheory.injective_deRhamSection`: the section determines the point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

/-- The coordinate algebra of `Spec k` gives all of it. -/
theorem isIso_from_algSpec_self :
    IsIso (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) := by
  let f := Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))
  have hf : f.left = Spec.map (𝟙 (CommRingCat.of k)) := (Category.comp_id _).symm.trans (Over.w f)
  have : IsIso ((Over.forget _).map f) := by
    change IsIso f.left
    rw [hf, Spec.map_id]
    exact IsIso.id _
  exact isIso_of_reflects_iso f (Over.forget _)

/-- The section of `Y_dR` at a rational point `p`: the section of `(Spec k)_dR` followed by the
map of de Rham prestacks of `p`. -/
def deRhamSection (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y) :
    Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham Y).obj :=
  (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map p))).hom

/-- Distinct rational points give distinct points of the de Rham prestack. -/
theorem injective_deRhamSection :
    Function.Injective fun p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y => deRhamSection p := by
  intro p p' h
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  let R : CommAlgCat.{u} k := ((animatedAlgebras.reducedPiZero k).app _ A).obj 0
  have h0 := congrArg (fun q : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
    (schemeDeRham Y).obj => ((q.left.app (op ⦋0⦌) A).1.1).obj 0) h
  have h1 : Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R)) ≫ p =
      Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R)) ≫ p' :=
    eq_of_heq (Sigma.mk.inj_iff.1 h0).2
  obtain ⟨i⟩ := nonempty_reducedPiZero_ofAlgebraFunctor_iso k (CommAlgCat.of k k)
  obtain ⟨j⟩ := nonempty_nilradicalReduction_iso_of_isReduced (CommAlgCat.of k k)
  have := isIso_from_algSpec_self (k := k)
  refine (cancel_epi (Over.mkIdTerminal.from
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))))).1 ?_
  let f := (algSpec (CommRingCat.of k)).map (i ≪≫ j).hom.op
  rw [← Over.mkIdTerminal.hom_ext (f ≫ Over.mkIdTerminal.from _) (Over.mkIdTerminal.from _),
    Category.assoc, Category.assoc]
  exact congrArg (f ≫ ·) h1

end LanglandsTheory

end
