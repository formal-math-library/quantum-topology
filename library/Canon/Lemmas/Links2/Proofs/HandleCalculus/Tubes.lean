import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Published2.LevelDiagram.FramedLink

/-!
# Tubes in the level of a node

In the proof that the handle diagrams of a four-manifold are related by moves, the attaching tubes
of the 2-handles are disjoint tubes about circles in a level. They are the official framed links in
the level, and the isotopies of tubes are the official isotopies of framed links.

## Main results

* `Published2.Links.HandleCalculus.isTubeSystem_iff`: systems of tubes are framed links.
* `Published2.Links.HandleCalculus.isTubeIsotopy_iff`: isotopies of tubes are isotopies of framed
  links.
-/

open HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace Published2.Links.HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- **A system of tubes in a subset of a four-manifold** is the same as an official framed link,
given by embedded solid tori, in this subset. -/
theorem isTubeSystem_iff {m : ℕ} (S : Set M) (T : Fin m → ℝ × ℂ → M) :
    IsTubeSystem S T ↔ LevelDiagram.IsFramedLink (𝓡 4) S T :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- **Two nodes differ by an isotopy of their tubes** if and only if they have the same lower side
and the same level and, after a renumbering, their tubes are officially isotopic framed links in
this level. -/
theorem isTubeIsotopy_iff (N N' : Node M) :
    N.IsTubeIsotopy N' ↔ N'.low = N.low ∧ N'.level = N.level ∧
      ∃ e : Fin N.count ≃ Fin N'.count,
        LevelDiagram.AreIsotopic (𝓡 4) N.level N.tube fun i => N'.tube (e i) := by
  simp only [Node.IsTubeIsotopy, LevelDiagram.AreIsotopic, isTubeSystem_iff, funext_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun e =>
    exists_congr fun F => ?_
  tauto

end Published2.Links.HandleCalculus
