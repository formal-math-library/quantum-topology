/-
Lemmas only: the Euler characteristic of the edge of a first piece is twice that of its sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceTaut
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.EdgeLevels

/-!
# The Euler characteristic of the edge of a first piece

The edge of a link exterior consists of tori, so it has Euler characteristic zero and each signed
part of the edge of a cut along a sheet has that of the sheet; the whole edge of the cut has twice
it.  A model of a piece by a layout carries this to the boundary of the rounded region.

## Main results

* `FloerLinks.Detection.IsLinkExterior.hasEulerChar_cutEdge`
* `FloerLinks.Lattice.IsModel.hasEulerChar_frontier`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Grid.Cubical
open scoped Manifold ContDiff

namespace FloerLinks

namespace Detection.IsLinkExterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- **The edge of a cut of a link exterior along a sheet has twice the Euler characteristic of
the sheet.** -/
theorem hasEulerChar_cutEdge (hX : IsLinkExterior L τ E φ) {ε : ℝ}
    (hadm : E.IsAdmissibleWidth φ ε) {χ : ℤ} (hs : HasEulerChar (E.sheet φ) χ) :
    HasEulerChar {x | E.cutHeight φ ε x = 0} (2 * χ) := by
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutSign φ) :=
    Piece.contMDiff_cutSign hX.isSheet.contMDiff
  obtain ⟨r, r', s, hr, hr', hsheet, hplus, hminus⟩ :=
    hadm.exists_hasEulerChar_cut hX.isSheet (ManifoldOrientation.sphere 3)
  have hrM : IsEmpty E.rMinus := hX.rMinus_eq ▸ (inferInstance : IsEmpty (∅ : Set SphereThree))
  obtain rfl : r = 0 := (hX.rPlus_eq ▸ hr : HasEulerChar E.edge r).unique hX.hasEulerChar_edge
  obtain rfl : r' = 0 := hr'.unique hasEulerChar_of_isEmpty
  obtain rfl : s = χ := hsheet.unique hs
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_hasEulerChar_edgeSplit
    isOrientableManifold_sphere (hadm.2 ε ⟨hadm.1, le_rfl⟩).1 hcs
    (hadm.2 ε ⟨hadm.1, le_rfl⟩).2
  rw [show 0 + s = s from zero_add s] at hplus hminus
  obtain rfl : a = s := ha.unique hminus
  obtain rfl : b = a := hb.unique hplus
  rwa [two_mul]

end Detection.IsLinkExterior

namespace Lattice.IsModel

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- A model carries the Euler characteristic of the edge to the boundary of the rounding. -/
theorem hasEulerChar_frontier (h : IsModel N κ L c₀ P e) {χ : ℤ}
    (hP : HasEulerChar P.edge χ) :
    HasEulerChar (frontier (roundedSide N κ L.sheets c₀)) χ :=
  hP.of_homeomorph ((e.toHomeomorph.image P.edge).trans (Homeomorph.setCongr h.edge))

end Lattice.IsModel

end FloerLinks

end
