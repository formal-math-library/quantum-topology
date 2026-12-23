/-
The code of a plane diagram under relabelling of the components, reversal and mirror image.
-/
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.PlaneSymmetry
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.Presents

/-!
# Naturality of the code of a plane diagram

Let the oriented code `(P, o)` be the code of the plane diagram `D`, in the sense of
`Diagram.PD.Presents`.

* `Diagram.PD.Presents.reindex`: `(P, o)` is also the code of `D` with its components numbered
  differently; a code does not record the numbering of the components.
* `Diagram.PD.IsDiagramOf.reindex`, `Diagram.PD.IsDiagramOf.reverse`,
  `Diagram.PD.IsDiagramOf.mirror`: the corresponding statements for diagrams of links in `ℝ³`.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- A placing of a code on a plane diagram gives a placing on the diagram with relabelled
components: every dart keeps its parameter and moves to the new label of its component. -/
theorem IsMarking.reindex (h : P.IsMarking o D comp par) (σ : Equiv.Perm (Fin k)) :
    P.IsMarking o (D.reindex σ) (fun d => σ.symm (comp d)) par := by
  have happ : ∀ d t, (D.reindex σ) (σ.symm (comp d)) t = D (comp d) t := by
    intro d t
    show D (σ (σ.symm (comp d))) t = D (comp d) t
    rw [Equiv.apply_symm_apply]
  have hfun : ∀ d, (D.reindex σ) (σ.symm (comp d)) = D (comp d) := fun d => funext (happ d)
  have hsame : ∀ d d' s t, SameParam (σ.symm (comp d)) (σ.symm (comp d')) s t ↔
      SameParam (comp d) (comp d') s t := by
    intro d d' s t
    exact ⟨fun hs => ⟨σ.symm.injective hs.1, hs.2⟩, fun hs => ⟨congrArg σ.symm hs.1, hs.2⟩⟩
  refine ⟨fun d => ⟨congrArg σ.symm (h.comp_opp d), h.par_opp d⟩, fun c => ⟨?_, ?_⟩, fun c => ?_,
    fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [happ, happ]
    exact h.apply_eq c
  · rw [hsame]
    exact h.not_sameParam c
  · rw [h.oddOver_iff c]
    show D.IsOver (comp (c, 1)) (par (c, 1)) ↔ D.IsOver (σ (σ.symm (comp (c, 1)))) (par (c, 1))
    rw [Equiv.apply_symm_apply]
  · rw [hfun, hfun]
    exact h.out_eq_iff c
  · rw [PlaneDiagram.crossings_reindex]
    have hf : (fun c : P.Crossing => (D.reindex σ) (σ.symm (comp (c, 0))) (par (c, 0))) =
        fun c => D (comp (c, 0)) (par (c, 0)) := funext fun c => happ _ _
    rw [hf]
    exact h.bijOn
  · obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
    refine ⟨δ, hδ, (hsame _ _ _ _).2 hs, fun θ hθ => ?_⟩
    rw [happ, PlaneDiagram.crossings_reindex]
    exact hfree θ hθ
  · rw [h.loops_eq]
    refine (Nat.card_congr (σ.subtypeEquiv fun i => ?_)).symm
    rw [PlaneDiagram.crossings_reindex]
    exact Iff.rfl

/-- The oriented code of a plane diagram is also the code of the diagram with relabelled
components. -/
theorem Presents.reindex (h : P.Presents o D) (σ : Equiv.Perm (Fin k)) :
    P.Presents o (D.reindex σ) := by
  obtain ⟨comp, par, hm⟩ := h
  exact ⟨_, _, hm.reindex σ⟩

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- A diagram of a link in `ℝ³` is a diagram of the same link with its components numbered
differently. -/
theorem IsDiagramOf.reindex (h : P.IsDiagramOf o L) (σ : Equiv.Perm (Fin k)) :
    P.IsDiagramOf o (L.reindex σ) := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D.reindex σ, h1.reindex σ, h2.reindex σ⟩

end PD

end FurtherProofs.RationalSurgery.Diagram
