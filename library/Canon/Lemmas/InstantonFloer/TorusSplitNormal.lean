import Canon.Lemmas.InstantonFloer.TorusSplit
import Canon.Lemmas.InstantonFloer.TorusArc

/-!
# One-sided velocity vectors are local

The one-sided velocity vectors at a point of the curves that run in a set depend only on the
set near the point.
-/

open Set Topology Filter
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

namespace Manifold

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- **One-sided velocity vectors are local.**  The one-sided velocity vectors at a point `x` of
the curves that start at `x` and run in a set do not change when a closed set that misses `x`
is added to the set: a curve that starts at `x` stays off the closed set for a while, and may
be stopped at `x` whenever it enters it. -/
theorem setOf_velocity_union {L T : Set M} {x : M} (hT : IsClosed T) (hx : x ∉ T) :
    {w : TangentSpace I x | ∃ γ : ℝ → M, γ 0 = x ∧ γ '' Ici 0 ⊆ L ∪ T ∧
      HasMFDerivWithinAt 𝓘(ℝ) I γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} =
    {w : TangentSpace I x | ∃ γ : ℝ → M, γ 0 = x ∧ γ '' Ici 0 ⊆ L ∧
      HasMFDerivWithinAt 𝓘(ℝ) I γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  classical
  ext w
  refine ⟨?_, fun ⟨γ, h0, hγ, hd⟩ => ⟨γ, h0, hγ.trans subset_union_left, hd⟩⟩
  rintro ⟨γ, h0, hγ, hd⟩
  have hxL : x ∈ L := (h0 ▸ hγ ⟨0, mem_Ici.2 le_rfl, rfl⟩ : x ∈ L ∪ T).resolve_right hx
  have h0' : (if γ 0 ∈ T then x else γ 0) = γ 0 := by
    rw [if_neg (h0 ▸ hx)]
  refine ⟨fun s => if γ s ∈ T then x else γ s, h0'.trans h0, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    by_cases hsT : γ s ∈ T
    · simpa only [hsT, if_true] using hxL
    · simpa only [hsT, if_false] using (hγ ⟨s, hs, rfl⟩).resolve_right hsT
  · refine hd.congr_of_eventuallyEq ?_ h0'
    have hev : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), γ s ∈ Tᶜ :=
      hd.continuousWithinAt (hT.isOpen_compl.mem_nhds (h0 ▸ hx))
    filter_upwards [hev] with s hs
    exact if_neg hs

end Manifold

namespace InstantonFloer.TorusAxis

open OrientedCylinder Manifold.FlatTorus

/-- In the cylinder over the flat three-torus, at a point of the product of the segment with the
coordinate circle `q₁ = 0, q₂ = 0`, a vector with a component in the second or the third
direction of the torus is not a combination of one-sided velocity vectors of curves that start
at the point and run in the union of the product surface and the two-torus
`t = 3/4, q₁ = 1/2`. -/
theorem notMem_span_union_sideTorus {p : Space 3 (FlatTorus 3)}
    (hp : p ∈ cylinderOver (range (circle 0 0))) (v : EuclideanSpace ℝ (Fin (3 + 1)))
    (hv : v 2 ≠ 0 ∨ v 3 ≠ 0) :
    v ∉ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
      ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧
        γ '' Ici 0 ⊆ cylinderOver (range (circle 0 0)) ∪ sideTorus ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  have h := Manifold.setOf_velocity_union (I := 𝓡∂ (3 + 1))
    (L := cylinderOver (range (circle 0 0))) isClosed_sideTorus
    (fun hs => disjoint_left.1 disjoint_cylinderOver_sideTorus hp hs)
  exact fun hmem => notMem_span_cylinderOver 0 p v hv (h ▸ hmem)

/-- The union of the product surface `[0, 1] × {q₁ = 0, q₂ = 0}` and the two-torus
`t = 3/4, q₁ = 1/2` meets the two ends of the cylinder in the two copies of the coordinate
circle: the two-torus does not reach the ends. -/
theorem preimage_incl_union_sideTorus :
    cylinder.incl ⁻¹' (cylinderOver (range (circle 0 0)) ∪ sideTorus) =
      Sum.inl '' range (circle 0 0) ∪ Sum.inr '' range (circle 0 0) :=
  (preimage_union (f := cylinder.incl) (s := cylinderOver (range (circle 0 0)))
    (t := sideTorus)).trans ((congrArg₂ (· ∪ ·) (preimage_incl_cylinderOver _)
      preimage_incl_sideTorus).trans (union_empty _))

/-- The vertical arc through the origin of the torus runs in the union of the product surface
`[0, 1] × {q₁ = 0, q₂ = 0}` and the two-torus `t = 3/4, q₁ = 1/2`. -/
theorem range_arc_subset_union_sideTorus :
    range (arc (proj 0)) ⊆ cylinderOver (range (circle 0 0)) ∪ sideTorus :=
  (range_arc_subset (proj_mem_range_circle 0 0)).trans subset_union_left

/-- At every point of the vertical arc through the origin of the torus, the vertical vector in
the second direction of the torus is not a combination of one-sided velocity vectors of curves
that start at the point and run in the union of the product surface and the two-torus
`t = 3/4, q₁ = 1/2`. -/
theorem vertical_notMem_span_union_sideTorus (t : unitInterval) :
    vertical (EuclideanSpace.single 1 1) (arc (proj 0) t) ∉
      Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
        ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = arc (proj 0) t ∧
          γ '' Ici 0 ⊆ cylinderOver (range (circle 0 0)) ∪ sideTorus ∧
          HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} :=
  notMem_span_union_sideTorus
    (range_arc_subset (proj_mem_range_circle 0 0) (mem_range_self t)) _ (Or.inl (by
      change modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (1 : Fin 3).succ ≠ 0
      rw [modelEquiv_apply_succ]
      simp))

/-- The lower half of the cylinder pulls the union of the product surface
`[0, 1] × {q₁ = 0, q₂ = 0}` and the two-torus `t = 3/4, q₁ = 1/2` back to the product
surface: the two-torus lies in the upper half. -/
theorem preimage_lowerHalf_union_sideTorus :
    (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) ⁻¹'
        (cylinderOver (range (circle 0 0)) ∪ sideTorus) = cylinderOver (range (circle 0 0)) :=
  (preimage_union (f := (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)))
    (s := cylinderOver (range (circle 0 0))) (t := sideTorus)).trans
    ((congrArg₂ (· ∪ ·) (preimage_lowerHalf_cylinderOver _) preimage_lowerHalf_sideTorus).trans
      (union_empty _))

/-- The upper half of the cylinder carries the product surface `[0, 1] × {q₁ = 0, q₂ = 0}`
into the union of the product surface and the two-torus `t = 3/4, q₁ = 1/2`. -/
theorem subset_preimage_upperHalf_union_sideTorus :
    cylinderOver (range (circle 0 0)) ⊆
      (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) ⁻¹'
        (cylinderOver (range (circle 0 0)) ∪ sideTorus) :=
  (preimage_upperHalf_cylinderOver (range (circle 0 0))).symm.subset.trans
    (preimage_mono subset_union_left)

/-- The diffeomorphism of the cylinder onto `ℝ³ / ℤ³ × [0, 1]` carries the union of the product
surface `[0, 1] × {q₁ = 0, q₂ = 0}` and the two-torus `t = 3/4, q₁ = 1/2` onto a set that
contains the product of the coordinate circle with the segment. -/
theorem prod_subset_image_union_sideTorus :
    range (circle 0 0) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ⊆
      cylinderDiffeomorph '' (cylinderOver (range (circle 0 0)) ∪ sideTorus) :=
  (image_cylinderOver (range (circle 0 0))).symm.subset.trans (image_mono subset_union_left)

/-- A coordinate circle of the flat three-torus is connected. -/
theorem isPreconnected_range_circle (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    IsPreconnected (range (circle j a)) := by
  rw [range_circle, ← range_curve]
  exact isPreconnected_range (contMDiff_curve j a).continuous

end InstantonFloer.TorusAxis
