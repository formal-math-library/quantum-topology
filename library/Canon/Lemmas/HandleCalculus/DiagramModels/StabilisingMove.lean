/-
The stabilising diagram as a standard stabilising diagram and as a stabilisation.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SphereStabilisation
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingDiagram
import Canon.Trisection.Moves

/-!
# The stabilising diagram among the moves

* `HandleCalculus.DiagramModels.isStandardStabilising_stabilisingDiagram`.
* `HandleCalculus.DiagramModels.isStabilisation_stabilisingDiagram`: it is a stabilisation of the
  diagram of genus zero.
-/

open Set Surface
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- It is a standard stabilising diagram, with the hole `b` in the block `b`. -/
theorem isStandardStabilising_stabilisingDiagram :
    Trisection.IsStandardStabilising stabilisingDiagram := by
  refine ⟨rfl, fun _ => Equiv.refl (Fin 3),
    fun b b' c c' h => disjoint_blocks_stabilisingCurve b b' c c' h,
    fun b => ⟨chordBand b, fun x => isLocalDiffeomorph_chordBand b x, (injective_chordBand b).injOn,
      range_chordBand_zero b, range_chordBand_one b, ?_,
      disjoint_chordBand_stabilisingCurve b⟩⟩
  have e : stabilisingCurve b b = holeLoop 3 b := if_pos rfl
  show chordBand b '' _ ∩ range (stabilisingCurve b b) = _
  rw [e]
  exact image_chordBand_inter_holeLoop b

/-- It is a stabilisation of the diagram of genus zero. -/
theorem isStabilisation_stabilisingDiagram :
    Trisection.IsStabilisation Trisection.SphereDiagram.diagram stabilisingDiagram := by
  obtain ⟨U, hU, hne, hd⟩ := exists_isOpen_disjoint_stabilisingCurve
  exact isStabilisation_sphereDiagram isStandardStabilising_stabilisingDiagram hU hne
    fun c => disjoint_iUnion_right.2 (hd c)

end HandleCalculus.DiagramModels
