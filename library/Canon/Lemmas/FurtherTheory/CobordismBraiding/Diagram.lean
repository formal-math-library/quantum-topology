/-
The crossing of two bundles of pairs of ends, put under a diagram of a Kirby tangle.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# A crossing under a diagram

Put under a diagram of a Kirby tangle, a crossing of two bundles of pairs of ends draws the
braiding of framed tangles, followed by what the diagram draws.

## Main results

* `StatementNotions.FrontBoundary.exists_drawsClass_braidClass_comp`
-/

open CategoryTheory MonoidalCategory TangleB Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions

namespace FrontBoundary

/-- A diagram under which a crossing of two bundles of pairs of ends is put. -/
theorem exists_drawsClass_braidClass_comp {s t c : ℕ} {D : KirbyDiagram (2 * (t + s)) c}
    {a b : List Bool} (ha : a.length = 2 * s) (hb : b.length = 2 * t) {w : FT}
    {F : FT.of b ⊗ FT.of a ⟶ w} (h : DrawsClass D F) :
    ∃ E : KirbyDiagram (2 * (s + t)) c,
      homMk E = braidClass s t ≫ homMk D ∧
        DrawsClass E ((β_ (FT.of a) (FT.of b)).hom ≫ F) := by
  have key : ∀ (m n : ℕ) (hm : b.length + a.length = m) (hn : n = a.length + b.length)
      (D : KirbyDiagram m c), DrawsClass D F → ∃ E : KirbyDiagram n c,
        homMk E = (eqToHom (congrArg KirbyTangleCat.mk hn) ≫
          (β_ (KirbyTangleCat.mk a.length) ⟨b.length⟩).hom ≫
            eqToHom (congrArg KirbyTangleCat.mk hm)) ≫ homMk D ∧
          DrawsClass E ((β_ (FT.of a) (FT.of b)).hom ≫ F) := by
    rintro m n rfl rfl D hD
    refine ⟨(KirbyDiagram.crossing a.length b.length).comp D, ?_, .comp (.crossing a b) hD⟩
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
    exact congrArg (fun x : (KirbyTangleCat.mk (a.length + b.length)) ⟶ ⟨b.length + a.length⟩ =>
      x ≫ homMk D) (Category.comp_id (homMk (KirbyDiagram.crossing a.length b.length))).symm
  obtain ⟨E, hE, hEF⟩ := key _ (2 * (s + t)) (by omega) (by omega) D h
  refine ⟨E, hE.trans (congrArg (· ≫ homMk D) ?_), hEF⟩
  rw [braidClass, eqToHom_braiding
    (congrArg KirbyTangleCat.mk ha) (congrArg KirbyTangleCat.mk hb)]
  simp

end FrontBoundary

end StatementNotions

end
