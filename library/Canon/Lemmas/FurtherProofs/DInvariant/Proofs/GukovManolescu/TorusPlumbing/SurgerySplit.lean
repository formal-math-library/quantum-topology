import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Manifold3.SurgeryMap
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The slam-dunk for surgery maps

If a surgery map has the coefficient `p / q` on the component `j`, then with the meridian of `j`
appended the same manifold is the surgery with the coefficient `0` on `j`, along the tube twisted
`k` times, and `q / (k q - p)` on the meridian.  The map is changed only inside the tube of `j`.

## Main results

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology

open Filter Set

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q : Fin n → ℤ} {g : Y → M}

/-- A surgery map is smooth and preserves orientation at the points off the link. -/
theorem IsSurgeryMap.contMDiffAt_preservesAt (hg : IsSurgeryMap oY T p q oM g) {x : Y}
    (hx : x ∈ L.complement) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x ∧ oY.PreservesAt oM g x := by
  obtain ⟨-, -, h, r, s, -, hgs, ⟨oU, hv, hg'⟩, -⟩ := hg
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x :=
    contMDiffAt_subtype_iff.1 (hgs (⟨x, hx⟩ : L.complement))
  exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
    (hv (⟨x, hx⟩ : L.complement)) (hg' ⟨x, hx⟩) (h1.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩

omit [T2Space Y] in
/-- A map smooth, orientation preserving and injective on an open set, read on that set, is an
open smooth embedding that preserves orientation. -/
theorem isOpenEmbedding_of_preservesAt {U : TopologicalSpace.Opens Y} {f : Y → M}
    (hs : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x) (ho : ∀ x ∈ U, oY.PreservesAt oM f x)
    (hinj : InjOn f U) :
    Topology.IsOpenEmbedding (fun y : U => f y) ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => f y) ∧
      ∃ oU : Manifold.Orientation (𝓡 3) U,
        oU.Preserves oY Subtype.val ∧ oU.Preserves oM (fun y : U => f y) := by
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => f y) := fun y =>
    contMDiffAt_subtype_iff.2 (hs y y.2)
  have h2 : (oY.restrictOpens U).Preserves oM (fun y : U => f y) := fun y =>
    (ho y y.2).comp (g := f) (f := Subtype.val) (oY.restrictOpens_preserves U y)
      ((hs y y.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  refine ⟨.of_continuous_injective_isOpenMap h1.continuous
    (fun a b e => Subtype.ext (hinj a.2 b.2 e)) ?_, h1, _, oY.restrictOpens_preserves U, h2⟩
  exact Manifold.isOpenMap_of_bijective_mfderiv (h1.of_le (by simp)) fun y =>
    SurgeryData.bijective_mfderiv_of_preservesAt (h2 y)

end FurtherProofs.DInvariant.Manifold3

end
