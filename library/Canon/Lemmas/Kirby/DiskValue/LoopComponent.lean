/-
The closed components of Kirby tangles in diagrams of their images.
-/
import Canon.Lemmas.Kirby.DiskValue.Threaded
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.Tangle.ClosedCurves

/-!
# Closed components in the image of a Kirby tangle

## Main results

* `Kirby.CubeTangle.isClosed_undotted_diff`: the rest of the tangle is closed.
* `Kirby.DiskValue.isLoop_image`: the image of a closed component is one in every figure on the
  image of the tangle.
-/

open CategoryTheory Set TangleB
open RibbonGraphB (Figure openCube)

universe v u

variable {X Y : Finset ℝ} {C : Set (ℝ × ℝ × ℝ)}

/-- A Kirby tangle without one of its closed components is closed. -/
theorem Kirby.CubeTangle.isClosed_undotted_diff (K : CubeTangle X Y) (hC : C ∈ K.closedComponents) :
    IsClosed (K.undotted \ C) := by
  obtain ⟨-, -, -, U, hU, rfl⟩ := K.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.1 hC
  exact (congrArg IsClosed sdiff_self_inter).mpr
    (K.toKirbyTangle.isCompact_carrier.isClosed.sdiff hU)

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] {K : CubeTangle X Y}

/-- **The image of a closed component** is a closed component of every figure on the image of the
tangle. -/
theorem isLoop_image (hC : C ∈ K.closedComponents) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : Continuous G) (hGi : Function.Injective G) (hGo : MapsTo G (openBox 1 1) openCube)
    {T : Figure V} (hT : Prod.fst '' T.1 = G '' K.undotted) :
    IsLoop T (G '' C) ∧ G '' C ⊆ openCube := by
  obtain ⟨hb, hc, hC', -⟩ := K.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.1 hC
  have hCK : C ⊆ K.undotted := by
    obtain ⟨j, rfl⟩ := hC
    exact range_subset_iff.2 (K.toKirbyTangle.circle_mem_carrier j)
  have hK := K.toKirbyTangle.isCompact_carrier
  rw [K.width_eq, K.height_eq] at hb
  have hGC : G '' C ⊆ openCube := image_subset_iff.2 (hb.trans hGo)
  refine ⟨⟨hc.isPreconnected.image _ hG.continuousOn, hT ▸ image_mono hCK,
    ((hK.of_isClosed_subset hC' hCK).image hG).isClosed, ?_, fun p hp => (hGC hp).2⟩, hGC⟩
  rw [hT, ← image_sdiff hGi]
  exact ((hK.of_isClosed_subset (K.isClosed_undotted_diff hC) sdiff_subset).image
    hG).isClosed

end Kirby.DiskValue
