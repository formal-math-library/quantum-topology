/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMapClosed
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Manifold.Orientation.ModelChange

/-!
# The first homology of a surgery on a knot, over the half-space

The first homology of a surgery on a knot of the 3-sphere is cyclic, also if the result is charted
over the half-space.

## Main results

* `FurtherTheory.GraphHQFT.nonempty_abelianization_of_isSurgeryMap`: its order.
-/

open scoped Manifold ContDiff

namespace FurtherTheory.GraphHQFT

/-- **The first homology of a surgery on a knot**, with the coefficient `p / q` and a parallel that
links the knot `f` times: it is cyclic of order `|p + q f|`. -/
theorem nonempty_abelianization_of_isSurgeryMap {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o g) (hn : n = 1) (c : Fin n) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod (p c + q c * (T.corePair c).sphereLinkingNumber 0 1).natAbs)) := by
  subst hn
  obtain rfl := Subsingleton.elim c 0
  have : BoundarylessManifold (𝓡∂ 3) M := ⟨hg.isInteriorPoint⟩
  let d := Manifold.OverEuclidean.diffeomorph 3 M ∞
  obtain ⟨e⟩ := (hg.comp_diffeomorph d (oM' := Manifold.OverEuclidean.orientation 3 o)
    (Manifold.ModelChange.preserves_equiv _ _ _)).isOrientedDehnSurgery
      |>.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber (d x)
  exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective
    d.toHomeomorph x)).abelianizationCongr.trans e⟩

end FurtherTheory.GraphHQFT
