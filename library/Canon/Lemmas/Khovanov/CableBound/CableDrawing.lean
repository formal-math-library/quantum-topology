/-
The cable of the kinked mirror code is drawn by its word.
-/
import Canon.Lemmas.Khovanov.CableBound.CableReading
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedMirror

/-!
# The drawing of the cable of the kinked mirror code

The crossings of the kinked mirror code with six curls are the grids of the word `cableWord n`,
so the cube of circles of the points of its cable with `n` copies is drawn by the word.

## Main results

* `KhovanovB.CableDrawing.mirrorSides`: the sides of the grids.
* `KhovanovB.CableDrawing.draws_cableWord`: the cube of the points is drawn by the word.
-/

namespace KhovanovB

namespace CableDrawing

open Diagram PlatWord

/-- The kinked mirror code with six curls. -/
abbrev code₀ : PD := (Kirby.ExoticTrace.kinkedMirror 6).1

theorem numCrossings_code₀ : code₀.numCrossings = 11 := by decide +kernel

/-- The sides of the grids of the kinked mirror code. -/
def mirrorSides : Sides code₀ where
  odd := oddBand
  topLeft c := if c.val < 5 then 1 else 2
  links := links
  pos := by decide +kernel
  loops_eq := by decide +kernel
  isOver_topLeft := by decide +kernel
  odd_edge := by decide +kernel
  side_edge := by decide +kernel
  links_edge := by decide +kernel

/-- **The cube of the points is drawn by the word.** -/
theorem draws_cableWord {n : ℕ} (hn : 0 < n) :
    (PermCube.ofPoints (mirrorSides.points n)).Draws (cableWord n) :=
  mirrorSides.draws hn (fun U V => cableNames n U V)
    (fun h => by rw [numCrossings_code₀]; exact reads_cableWord h)
    (fun h => exists_glue_of_reads h) (fun f U V => map_cableNames f n U V)
    (fun hU hV => cableNames_congr (by rwa [numCrossings_code₀] at hU)
      (by rwa [numCrossings_code₀] at hV))
    (fun h _ _ _ _ hk => lab_mem_cableNames h (by rwa [numCrossings_code₀] at hk))

end CableDrawing

end KhovanovB
