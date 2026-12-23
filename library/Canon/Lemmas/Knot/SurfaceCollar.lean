import Canon.Lemmas.Knot.CollarCoordinates
import Canon.Lemmas.Manifold.StripCollar

/-!
# The collar of the boundary circle of a surface

Let `F` be a subset of `ℝ³` with a structure of smooth surface with boundary for which the
inclusion is a smooth domain, and let `F` be, near every point of a knot `K`, a smooth surface
with boundary curve `K`.  The strip coordinates along the knot
(`Knot.exists_collarCoordinates`) then give a collar of the knot in `F`: an injective local
diffeomorphism of the product `[0, ∞) × S¹` of the half line and the circle into `F` which maps
`{0} × S¹` onto the knot, the point of angle `t` of the circle to the point `K t`
(`Knot.exists_collar_of_isSmoothDomain`).
-/

open scoped Manifold ContDiff Topology
open Set Real

namespace Knot

open Manifold

/-- **The collar of the boundary circle.**  Let `F` carry a structure of smooth surface with
boundary for which the inclusion into `ℝ³` is a smooth domain, and let `F` be, near every point
of the knot `K`, a smooth surface with boundary curve `K`.  Then the knot has a collar in `F`:
an injective local diffeomorphism of `[0, ∞) × S¹` into `F` which maps `{0} × S¹` onto the
knot, and the point of `{0} × S¹` of angle `t` to the point `K t` of the knot. -/
theorem exists_collar_of_isSmoothDomain {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) :
    ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      c '' {p | p.1.1 0 = 0} = Subtype.val ⁻¹' K.carrier ∧
      ∀ t : ℝ, (c (halfLineMk 0, Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K 0 t := by
  obtain ⟨ε, β, h, U, hε, hU, hβ, hper, hK, hmem, hinj, hh, hloc⟩ :=
    exists_collarCoordinates hedge
  obtain ⟨c, hc, hci, hcv⟩ := hsd.exists_collar_of_strip hε hU hβ hper hmem hinj hh hloc
  have hbot : ∀ t : ℝ, (c (halfLineMk 0, Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K 0 t := by
    intro t
    rw [hcv, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, zero_div, hK]
    exact eq_of_circleExp_eq (K.periodic 0) (Circle.exp_arg _)
  refine ⟨c, hc, hci, Subset.antisymm ?_ fun x hx => ?_, hbot⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h0 : halfLineCoord p.1 = 0 := hp
    rw [mem_preimage, hcv, h0, mul_zero, zero_div, hK]
    exact mem_iUnion.2 ⟨0, mem_range_self _⟩
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    refine ⟨(halfLineMk 0, Circle.exp t), ?_, Subtype.ext ?_⟩
    · exact halfLineCoord_mk_of_nonneg le_rfl
    · rw [hbot, ← ht, Subsingleton.elim i 0]

end Knot
