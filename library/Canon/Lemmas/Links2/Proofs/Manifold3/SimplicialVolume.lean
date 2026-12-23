/-
The simplicial volume of a three-manifold through its torus decomposition.
-/
import Canon.Bridge.Proofs.JSJ.Decompositions
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Knot.LinkSimplicialVolume
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Lemmas.Knot.HyperbolicLinkPieces

/-!
# The simplicial volume through the torus decomposition

In the proofs a three-manifold `M` has the simplicial volume `s`, `Canon.HasSimplicialVolume M s`,
if `v₃ s` is the total hyperbolic volume of the hyperbolic pieces of a minimal torus decomposition.
On every connected orientable three-manifold without boundary that has such a number, it is the
official `Manifold3.jsjVolume M` divided by the official `v₃`.  For the complement of a link that is
not split, for instance of a knot, it is the official simplicial volume of the link,
`Knot.Link.simplicialVolume`.

## Main results

* `Published2.Links.Manifold3.hasSimplicialVolume_iff`: the two notions agree on every manifold on
  which that of the proofs is defined.
* `Published2.Links.Manifold3.hasSimplicialVolume_complement_iff`: they agree for non-split links.
* `Published2.Links.Manifold3.regularIdealTetrahedronVolume_eq_v3`: the two constants `v₃` agree.
-/

open scoped Manifold
open Set Metric

noncomputable section

namespace Published2.Links.Manifold3

/-- The volume of the regular ideal tetrahedron in the proofs is the official constant `v₃`. -/
theorem regularIdealTetrahedronVolume_eq_v3 :
    Canon.regularIdealTetrahedronVolume = Hyperbolic.v3 := by
  have h : Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
      ENNReal.ofReal Canon.regularIdealTetrahedronVolume :=
    Hyperbolic.TetrahedronAux.volume_tetrahedron
  have h0 : 0 ≤ Canon.regularIdealTetrahedronVolume :=
    le_trans (by norm_num) Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1.le
  rw [Hyperbolic.v3, h, ENNReal.toReal_ofReal h0]

/-- The constant `v₃` is positive. -/
theorem v3_pos : 0 < Hyperbolic.v3 := by
  rw [← regularIdealTetrahedronVolume_eq_v3]
  exact lt_trans (by norm_num) Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1

section

variable {M : Type*} [TopologicalSpace M] [ConnectedSpace M] {s : ℝ}

/-- If a connected orientable three-manifold without boundary has the simplicial volume `s` in the
proofs, then its official total hyperbolic volume is `v₃ s`. -/
theorem jsjVolume_eq_of_hasSimplicialVolume (hM : Manifold3.IsOrientableManifold M)
    (hb : TopManifold.boundary 3 M = ∅) (h : Canon.HasSimplicialVolume M s) :
    Manifold3.jsjVolume M = ENNReal.ofReal (Hyperbolic.v3 * s) := by
  have : T2Space M := hM.1
  have : SecondCountableTopology M := hM.2.1
  have hor : Canon.IsOrientableManifold 3 M := by
    obtain ⟨_, _, _, _, ho⟩ := hM
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ho
  rw [← regularIdealTetrahedronVolume_eq_v3]
  exact Manifold3.jsjVolume_eq_of_hasJSJVolume h (.ofOther hor.1) hb hor hM

/-- **The simplicial volume.**  On a connected orientable three-manifold without boundary that has a
simplicial volume in the proofs, this number is the official total hyperbolic volume of the torus
decomposition divided by `v₃`. -/
theorem hasSimplicialVolume_iff (hM : Manifold3.IsOrientableManifold M)
    (hb : TopManifold.boundary 3 M = ∅) (h : ∃ r, Canon.HasSimplicialVolume M r) :
    Canon.HasSimplicialVolume M s ↔ s = (Manifold3.jsjVolume M).toReal / Hyperbolic.v3 := by
  have key {r : ℝ} (hr : Canon.HasSimplicialVolume M r) :
      r = (Manifold3.jsjVolume M).toReal / Hyperbolic.v3 := by
    have h0 : 0 ≤ Hyperbolic.v3 * r := by
      rw [← regularIdealTetrahedronVolume_eq_v3]
      exact Canon.HasJSJVolume.nonneg hr
    rw [jsjVolume_eq_of_hasSimplicialVolume hM hb hr, ENNReal.toReal_ofReal h0,
      mul_div_cancel_left₀ r v3_pos.ne']
  obtain ⟨r, hr⟩ := h
  exact ⟨key, fun hs => (hs.trans (key hr).symm) ▸ hr⟩

end

section

variable {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- A knot is not split. -/
theorem not_isSplitOn_knot (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬K.IsSplitOn univ := by
  rintro ⟨-, -, -, a, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩
  exact hj.2 (Subsingleton.elim i j ▸ hi.2)

/-- **The simplicial volume of a link.**  If the complement of a link that is not split has a
simplicial volume in the proofs, this number is the official simplicial volume of the link. -/
theorem hasSimplicialVolume_complement_iff (hL : ¬L.IsSplitOn univ) {s : ℝ}
    (h : ∃ r, Canon.HasSimplicialVolume ↥L.complement r) :
    Canon.HasSimplicialVolume ↥L.complement s ↔ s = L.simplicialVolume := by
  have := L.pathConnectedSpace_complement_sphere
  rw [hasSimplicialVolume_iff L.isOrientableManifold3_complement L.boundary_complement_eq_empty h,
    Knot.Link.simplicialVolume, L.finsum_isSplitComponent_eq_of_not_isSplitOn_univ hL]
  exact iff_of_eq (congrArg (fun S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
    s = (Manifold3.jsjVolume ↥S).toReal / Hyperbolic.v3) L.compl_biUnion_univ_eq.symm)

end

end Published2.Links.Manifold3

end
