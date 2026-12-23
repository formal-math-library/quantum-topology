/-
The boundary circle of an oriented neighbourhood of a knot is a meridian.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.Quandle.KnotGroup
import Canon.Lemmas.Knot.Quandle.NeighbourhoodIndependence

/-!
# The boundary circle of an oriented neighbourhood

An oriented neighbourhood `ν : S¹ × ℂ → S³` of a smooth knot need not be smooth.  Still its boundary
circle `t ↦ ν (1, exp (2πit))` is a meridian of the knot: in the complement it can be moved to the
meridian of a smooth tube that preserves orientation, and this one has linking number `1` with the
knot by `Knot.Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair`.

* `Knot.IsOrientedNeighbourhood.isMeridian`
-/

open Metric Set Topology unitInterval
open scoped Manifold

namespace Knot.IsOrientedNeighbourhood

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The boundary circles of two oriented neighbourhoods of one oriented knot can be moved to each
other in the complement. -/
theorem exists_path_boundaryCircle (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k ν') {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : C = (range k)ᶜ) {x x' : ↥C} (γ : Path x x) (γ' : Path x' x')
    (hγ : ∀ t : I, (γ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (1, (Circle.exp (2 * Real.pi * t) : ℂ)))
    (hγ' : ∀ t : I, (γ' t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν' (1, (Circle.exp (2 * Real.pi * t) : ℂ))) :
    ∃ δ : Path x x', FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
  subst hC
  obtain rfl : x = h.isTube.boundaryTorus (1, 1) := Subtype.ext (by
    rw [← γ.source, hγ]
    simp [IsTube.boundaryTorus, torusInclusion])
  obtain rfl : x' = h'.isTube.boundaryTorus (1, 1) := Subtype.ext (by
    rw [← γ'.source, hγ']
    simp [IsTube.boundaryTorus, torusInclusion])
  obtain ⟨δ, hδ, -⟩ := h.exists_path_peripheral_of_same_knot h'
  have e : γ = (torusMeridianLoop (1, 1)).map h.isTube.boundaryTorus.continuous :=
    Path.ext (funext fun t => Subtype.ext ((hγ t).trans (by
      show _ = ν (1, ((1 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ))
      rw [one_mul])))
  have e' : γ' = (torusMeridianLoop (1, 1)).map h'.isTube.boundaryTorus.continuous :=
    Path.ext (funext fun t => Subtype.ext ((hγ' t).trans (by
      show _ = ν' (1, ((1 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ))
      rw [one_mul])))
  rw [e, e']
  exact ⟨δ, hδ⟩

/-- **The boundary circle of an oriented neighbourhood links the knot once, positively**: it is a
meridian of the knot, the class of the meridian of a smooth tube that preserves orientation. -/
theorem isMeridian {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsOrientedNeighbourhood (fun z : Circle => K 0 (Complex.arg (z : ℂ))) ν)
    {x : K.complement} (γ : Path x x)
    (hγ : ∀ t : I, (γ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (1, (Circle.exp (2 * Real.pi * t) : ℂ))) :
    K.IsMeridian 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
  have h' : IsOrientedNeighbourhood (fun z : Circle => K 0 (Complex.arg (z : ℂ)))
      (fun p => T 0 (Complex.arg (p.1 : ℂ), p.2)) :=
    ⟨T.isOpenEmbedding_apply_arg, fun _ => T.core 0 _, T.preservesOrientation_apply_arg hT⟩
  refine ⟨T, hT, h'.exists_path_boundaryCircle h ?_ (T.torusLoop 0 1 0) γ (fun t => ?_) hγ⟩
  · rw [Tube.coe_complement_knot]
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨t, rfl⟩
      exact ⟨Circle.exp t, by
        simpa only [T.core] using T.apply_arg_exp 0 t 0⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
  · show T 0 _ = T 0 _
    simp [Circle.coe_exp]

end Knot.IsOrientedNeighbourhood
