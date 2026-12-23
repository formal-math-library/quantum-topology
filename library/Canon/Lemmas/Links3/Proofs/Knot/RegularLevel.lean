import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Published3.Knot.RegularLevel

/-!
# Regular levels of a spanning surface

The proofs call a plane `x₀ = c` regular for a spanning surface and its edge if some curve of the
surface, or of the edge, leaves the plane at each common point.  Officially some vector of the
tangent cone does.  The tangent cones of a spanning surface and of its edge consist of velocities of
curves up to sign, so that the two notions agree.

## Main results

* `Published3.Links.RegularLevel.mem_tangentConeAt`: velocities of curves are tangent vectors.
* `Published3.Links.RegularLevel.isRegularLevel_iff`: the regular levels agree.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Published3.Links.RegularLevel

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {p w : EuclideanSpace ℝ (Fin 3)}

/-- The velocity of a curve in a set belongs to the tangent cone. -/
theorem mem_tangentConeAt (h : Knot.IsVelocityIn F p w) : w ∈ tangentConeAt ℝ F p := by
  obtain ⟨γ, rfl, hγ, hd⟩ := h
  exact Knot.posTangentConeAt_subset_tangentConeAt
    (Knot.mem_posTangentConeAt_of_hasDerivWithinAt hγ hd)

/-- Along the edge of a surface every vector of the tangent cone of the edge is the velocity of a
curve in the edge. -/
theorem isVelocityIn_edge (h : Knot.IsSurfaceWithEdgeAt F C p) (hp : p ∈ C)
    (hw : w ∈ tangentConeAt ℝ C p) : Knot.IsVelocityIn C p w := by
  obtain ⟨φ, hφ, hpφ, -, hC⟩ := h
  have key (i : Fin 3) (hi : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}, y i = 0) :
      fderiv ℝ φ p w i = 0 := by
    refine Knot.fderiv_eq_zero_of_mem_tangentConeAt ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
        (Knot.differentiableAt_chart hφ hpφ).hasFDerivAt) ?_ hw
    filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hpφ), self_mem_nhdsWithin]
      with x hx hxC
    exact (hi _ (Knot.chart_mem_of_mem hC hx hxC)).trans
      (hi _ (Knot.chart_mem_of_mem hC hpφ hp)).symm
  exact (Knot.isVelocityIn_iff_of_isEdgeChart hφ hC hpφ hp).2
    ⟨key 0 fun _ h => h.1, key 1 fun _ h => h.2⟩

/-- **The regular levels of a spanning surface** in the proofs are those of the first coordinate. -/
theorem isRegularLevel_iff (h : Knot.IsSpanning C F) (c : ℝ) :
    Knot.IsRegularLevel C F c ↔
      IsRegularLevel (fun x : EuclideanSpace ℝ (Fin 3) => x 0) F C c := by
  have hd (x v : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) x v = v 0 :=
    congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => f v)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv
  simp only [Knot.IsRegularLevel, IsRegularLevel, hd]
  refine and_congr (forall₃_congr fun p hp _ => ⟨fun ⟨w, hw, h0⟩ => ⟨w, mem_tangentConeAt hw, h0⟩,
    fun ⟨w, hw, h0⟩ => ?_⟩) (forall₃_congr fun p hp _ =>
      exists_congr fun w => and_congr_left fun _ => ⟨mem_tangentConeAt,
        isVelocityIn_edge (h.edge p hp) hp⟩)
  by_contra! hF
  have hchart : Knot.IsSurfaceAt F p ∨ Knot.IsSurfaceWithEdgeAt F C p := by
    by_cases hC : p ∈ C
    · exact Or.inr (h.edge p hC)
    · exact Or.inl (h.interior p ⟨hp, hC⟩)
  have he (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ (EuclideanSpace.single 0 1) v = v 0 := by
    simp [EuclideanSpace.inner_single_left]
  exact h0 ((he w).symm.trans (Knot.inner_eq_zero_of_mem_tangentConeAt hp hchart
    (fun γ v hγ h0 hv => (he v).trans (hF v ⟨γ, h0, hγ, hv⟩)) hw))

end Published3.Links.RegularLevel
