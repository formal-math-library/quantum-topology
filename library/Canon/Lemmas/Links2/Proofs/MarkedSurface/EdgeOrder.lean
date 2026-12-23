/-
The order of two points along a boundary edge.
-/
import Canon.Bridge.Proofs.Export.Skein.BoundaryOrder
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder

/-!
# The order along a boundary edge of a marked surface

In the proofs a boundary point of a marked surface comes before another one when a path in the
boundary, along the induced orientation and off the marked points, leads from the first to the
second. Officially it does when an oriented chart at the boundary shows the two in this order. On a
boundary circle with a marked point the two notions agree.

## Main results

* `Published2.Links.MarkedSurface.boundaryPrecedes_iff`
-/

noncomputable section

open Set Canon.Skein Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

variable (S) in
/-- The orientation of a marked surface without its marked points. -/
abbrev puncturedOrientation : Manifold.Orientation (𝓡∂ 2) S.punctured :=
  .ofOther S.puncturedOrientation

/-- The surface without its marked points has the orientation of the marked surface. -/
theorem preserves_val :
    (puncturedOrientation S).Preserves (.ofOther S.orientation) Subtype.val :=
  (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (S.orientation.isOrientationPreserving_restrict S.punctured)

/-- Two points of which one comes before the other lie on one boundary edge. -/
theorem sameBoundaryEdge {x y : S.punctured} (h : S.BoundaryPrecedes x y) :
    SameBoundaryEdge x y := by
  obtain ⟨γ, s, t, hγ, hs, hst, ht, hx, hy, hb⟩ := h
  have hI : Icc s t ⊆ Ioo 0 1 := fun u hu => ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
  have hc : Continuous fun u : Icc s t => (⟨γ u, (hb u (hI u.2)).1⟩ : S.punctured) :=
    ((hγ.continuousOn.mono hI).domRestrict).subtype_mk _
  have : PreconnectedSpace (Icc s t) := Subtype.preconnectedSpace isPreconnected_Icc
  refine (isPreconnected_range hc).subset_connectedComponentIn
    ⟨⟨s, left_mem_Icc.2 hst.le⟩, Subtype.ext hx⟩ ?_ ⟨⟨t, right_mem_Icc.2 hst.le⟩, Subtype.ext hy⟩
  rintro _ ⟨u, rfl⟩
  exact ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb u (hI u.2)).2.1

/-- Along a half-disc the points of the boundary follow each other in the order of the proofs. -/
theorem boundaryPrecedes_of_isOrientedHalfDisc {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : Skein.IsOrientedHalfDisc (puncturedOrientation S) ψ) {a b : ℝ} (hab : b < a) :
    S.BoundaryPrecedes (ψ (bpt a)) (ψ (bpt b)) :=
  Export.boundaryPrecedes_of_isOrientedHalfDisc (ψ := fun z => (ψ z : S.carrier))
    ⟨contMDiff_subtype_val.comp hψ.1, Manifold.Orientation.Preserves.comp preserves_val hψ.2.1
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
      (hψ.1.mdifferentiable (n := ∞) (by simp)), Subtype.val_injective.comp_injOn hψ.2.2.1,
      fun z => ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val (x := ψ z)).symm.trans
        (hψ.2.2.2 z)⟩ (fun _ => (ψ _).2) hab

/-- **The order along a boundary edge.** On a boundary circle with a marked point the order of the
proofs is the official one. -/
theorem boundaryPrecedes_iff {x y : S.punctured} (hx : HasMarkedCircle x) :
    S.BoundaryPrecedes x y ↔ Skein.BoundaryPrecedes (puncturedOrientation S) x y := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hs⟩ := exists_edgeChart_finite (o := S.puncturedOrientation)
      (sameBoundaryEdge h).mem_boundary (finite_singleton y) (by simpa using sameBoundaryEdge h)
    obtain ⟨v, rfl⟩ := hψ.eq_edgePoint (sameBoundaryEdge h).mem_boundary (hs (mem_insert _ _))
    obtain ⟨w, rfl⟩ := hψ.eq_edgePoint (sameBoundaryEdge h).symm.mem_boundary
      (hs (mem_insert_of_mem _ rfl))
    have hwv := (hψ.boundaryPrecedes_iff hx).1 h
    obtain ⟨ψ', hψ', -, he⟩ := hψ.exists_rescale v (sub_pos.2 hwv)
    refine ⟨ψ', Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hψ', bpt 0, ?_, bpt (-1), ?_,
      bpt_val_zero _, bpt_val_zero _, by simp [bpt_val_one], ?_, ?_⟩
    · intro k
      fin_cases k <;> simp [bpt]
    · intro k
      fin_cases k <;> simp [bpt]
    · rw [← Export.edgePoint_eq_bpt, he]
      simp
    · rw [← Export.edgePoint_eq_bpt, he]
      congr 2
      ring
  · rintro ⟨ψ, hψ, v, -, w, -, hv, hw, hlt, rfl, rfl⟩
    rw [eq_bpt hv, eq_bpt hw]
    exact boundaryPrecedes_of_isOrientedHalfDisc hψ hlt

end Published2.Links.MarkedSurface
