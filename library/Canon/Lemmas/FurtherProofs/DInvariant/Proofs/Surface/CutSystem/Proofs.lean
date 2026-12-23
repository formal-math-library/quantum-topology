import Canon.Bridge.Proofs.Surface.CutSystem.SimplyConnected
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Bridge.Proofs.Surface.CutSystem.Assembly

/-!
# The complex of cut systems is simply connected: proofs

## Main results

* `FurtherProofs.DInvariant.Surface.CutSystem.isSimplyConnectedWith_cells_proved`
-/

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- **Hatcher and Thurston.** On a closed connected orientable surface of genus `g ≥ 1` any two
cut systems are joined by simple moves, and the two-complex with cells along the triangles,
squares and pentagons is simply connected.

Route: departs from Hatcher and Thurston's proof by families of functions on the surface: as in
Wajnryb's elementary proof, curves are simplified by surgery. A homeomorphism reduces the theorem to
a smooth standard surface (`Surface.CutSystem.isSimplyConnectedWith_cells_of_homeomorph`), a loop of
moves is traced by a closed path of smooth systems
(`Canon.CutVertex.exists_isPath_trace`), and such paths are
null-homotopic by induction on the curves they keep (`Canon.CutVertex.isHomotopic`). -/
theorem CutSystem.isSimplyConnectedWith_cells_proved (hS : IsOfType S g 0 0) (hg : 1 ≤ g) :
    (CutSystem.moveGraph S g).IsSimplyConnectedWith (CutSystem.cells S g) := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standardCollar
  obtain ⟨x⟩ := Canon.StandardSurface.nonempty_cutVertex g
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface g))
  exact CutSystem.isSimplyConnectedWith_cells_of_homeomorph e
    (Canon.CutVertex.isSimplyConnectedWith_cells (Canon.StandardCollar.surface g).orientation x)

end FurtherProofs.DInvariant.Surface
