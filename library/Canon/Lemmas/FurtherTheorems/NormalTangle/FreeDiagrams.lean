/-
The categories with duals of tangle diagrams are free on one object.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Diagrams
import Canon.Lemmas.Tangle.Symmetric.Universal

/-!
# Tangle diagrams form free braided and symmetric monoidal categories with duals

## Main results

* `FurtherTheorems.isFreeOn_space`: diagrams of crossings, cups and caps form the free braided monoidal
  category with duals on the strand that points up.
* `FurtherTheorems.isFreeOn_high`: with crossings that are their own inverses they form the free
  symmetric one.
-/

universe v u

open CategoryTheory MonoidalCategory PlaneTangle TangleB

namespace FurtherTheorems

/-- The category `D` is dagger tortile. -/
theorem CategoryWithDuals.isDaggerTortile {k : ℕ} (D : CategoryWithDuals.{v, u} k) (hk : 0 < k) :
    let _ := D.braidedCategory hk
    IsDaggerTortile D :=
  let _ := D.braidedCategory hk
  { isUnitary_braiding := D.isUnitary_braiding hk
    isUnitary_braidedTwist := D.isUnitary_balancing hk }

/-- The braided monoidal category with duals of diagrams is free on the strand that points up. -/
theorem isFreeOn_space : space.IsFreeOn (RibbonCat.pt true) := by
  intro D
  let _ := D.braidedCategory one_pos
  have := D.isDaggerTortile one_pos
  refine ⟨fun X => ?_, fun F G _ _ hF hG e he => ?_⟩
  · have h := RibbonCat.isUnitaryPivotal_daggerEval (D := D) X
    exact ⟨RibbonCat.daggerEval (D := D) X, inferInstance, ⟨h.map_dagger, h.isUnitary_ε,
      h.isUnitary_μ, h.isPivotal, fun _ => Functor.LaxBraided.braided⟩, ρ_ X,
      IsDaggerMonoidal.isUnitary_rightUnitor X⟩
  · let _ : F.Braided := { braided := hF.2.2.2.2 one_pos }
    let _ : G.Braided := { braided := hG.2.2.2.2 one_pos }
    exact RibbonCat.existsUnique_iso (D := D) ⟨hF.2.2.2.1, hF.1, hF.2.1, hF.2.2.1⟩
      ⟨hG.2.2.2.1, hG.1, hG.2.1, hG.2.2.1⟩ e he

/-- The symmetric monoidal category with duals of diagrams is free on the strand that points up. -/
theorem isFreeOn_high {k : ℕ} (hk : 1 < k) :
    (high k).IsFreeOn (SymCat.proj.obj (RibbonCat.pt true)) := by
  intro D
  have hk' : 0 < k := hk.le
  let _ : SymmetricCategory D :=
    { toBraidedCategory := D.braidedCategory hk'
      symmetry := D.symmetry hk }
  have := D.isDaggerTortile hk'
  refine ⟨fun X => ?_, fun F G _ _ hF hG e he => ?_⟩
  · have h := SymCat.isUnitaryPivotal_daggerEval (D := D) X
    exact ⟨SymCat.daggerEval (D := D) X, inferInstance, ⟨h.map_dagger, h.isUnitary_ε,
      h.isUnitary_μ, h.isPivotal, fun _ => Functor.LaxBraided.braided⟩, ρ_ X,
      IsDaggerMonoidal.isUnitary_rightUnitor X⟩
  · let _ : F.Braided := { braided := hF.2.2.2.2 hk' }
    let _ : G.Braided := { braided := hG.2.2.2.2 hk' }
    exact SymCat.existsUnique_iso (D := D) ⟨hF.2.2.2.1, hF.1, hF.2.1, hF.2.2.1⟩
      ⟨hG.2.2.2.1, hG.1, hG.2.1, hG.2.2.1⟩ e he

end FurtherTheorems
