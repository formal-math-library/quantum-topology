/-
A manifold as the meridian filling of a knot in it.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FillingSplitting

/-!
# The meridian filling

A manifold is the filling of a knot in it along the meridian: the complement is included and the
new solid torus is the tube.

## Main definitions

* `FloerAnalysis.Surgery.Filling.meridian`: these gluing data.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold3 Manifold3.TunnelFilling

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Filling

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

/-- The manifold as its own filling along the meridian. -/
def meridian (hT : T.PreservesOrientation oY) : Filling oY T 1 0 0 1 Y oY where
  e := Subtype.val
  h := T 0
  isOpenEmbedding := K.complement.isOpen.isOpenEmbedding_subtypeVal
  contMDiff_e := contMDiff_subtype_val
  orientation :=
    ⟨oY.restrictOpens K.complement, oY.restrictOpens_preserves _, oY.restrictOpens_preserves _⟩
  contMDiff_h := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff 0
  preserves_h := hT 0
  cover := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ K.complement
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    · rw [K.mem_complement] at hy
      push Not at hy
      obtain ⟨i, b, hb⟩ := hy
      obtain rfl := Subsingleton.elim i 0
      exact Or.inr ⟨(b, 0), (T.core 0 b).trans hb⟩
  det := by norm_num
  glue y t u θ hy := by
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero] at hy
    exact hy

/-- On the complement the extension of the meridian filling is the identity. -/
theorem extend_meridian (hT : T.PreservesOrientation oY) {y : Y} (hy : y ∈ K.complement) :
    (meridian hT).extend y = y :=
  (meridian hT).extend_apply ⟨y, hy⟩

/-- The lower piece of the meridian filling is the exterior. -/
theorem lowerBody_meridian (hT : T.PreservesOrientation oY) {t : ℕ} {φ : Fin t → E3 → Y} :
    (meridian hT).lowerBody φ = tunnelExterior T φ := by
  refine (image_congr fun y hy => ?_).trans (image_id _)
  exact extend_meridian hT (tunnelExterior_subset_complement hy)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Filling

end
