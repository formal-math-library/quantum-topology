/-
The ball with a handle is balanced if the ball is.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Sutures
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The sutures of the ball with a handle are balanced

## Main results

* `FurtherProofs.InstantonKnot.Handle.isPreconnected_interior`
* `FurtherProofs.InstantonKnot.Handle.isBalanced_sutures`
-/

open Set Manifold Sutured Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {γ : SuturedManifold (ClosedBall.orientation 3)}

/-- The interior of the ball with a handle is connected. -/
theorem isPreconnected_interior : IsPreconnected ((𝓡∂ 3).interior piece) := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert isConnected_setOf_level.isPreconnected using 1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2.1, isInteriorPoint_iff.1 hx⟩
  · exact fun h => ⟨⟨p, h.1, sub_nonneg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.2).le⟩,
      isInteriorPoint_iff.2 h.2, rfl⟩

instance : PreconnectedSpace piece :=
  ⟨((𝓡∂ 3).dense_interior (M := piece)).closure_eq ▸ isPreconnected_interior.closure⟩

theorem lt_norm {x : ClosedBall 3} (hx : x ∈ (𝓡∂ 3).boundary (ClosedBall 3)) : 3 / 4 < ‖x.val‖ := by
  rw [(ClosedBall.isBoundaryPoint_iff _).1 hx]
  norm_num

/-- A part of the boundary of the ball, in the ball with a handle. -/
def homeomorph {S : Set (ClosedBall 3)} (hS : S ⊆ (𝓡∂ 3).boundary (ClosedBall 3)) :
    S ≃ₜ toBall ⁻¹' S where
  toFun x := ⟨ofBall x (lt_norm (hS x.2)), x.2⟩
  invFun x := ⟨toBall x, x.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (ofBall_toBall (lt_norm (x := toBall x) (hS x.2)))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_const.prodMk (ClosedBall.contMDiff_val.continuous.comp continuous_subtype_val)
  continuous_invFun := by
    exact (contMDiff_toBall.continuous.comp continuous_subtype_val).subtype_mk _

theorem annuli_sutures (hγ : γ.tori = ∅) : (sutures γ hγ).annuli = toBall ⁻¹' γ.annuli := by
  rw [SuturedManifold.annuli, SuturedManifold.annuli, preimage_iUnion]
  simp only [preimage_toBall_image_collar]
  rfl

/-- **The sutures of the ball with a handle are balanced if those of the ball are.** -/
theorem isBalanced_sutures (hγ : γ.tori = ∅) (h : γ.IsBalanced) : (sutures γ hγ).IsBalanced := by
  have hR : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary (ClosedBall 3) := by
    rw [γ.boundary_eq]
    exact subset_union_left.trans subset_union_left
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨b, -, hb⟩ := h.1 (toBall x)
    rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter, ← preimage_toBall_boundary]
    exact ⟨ofBall b (lt_norm hb), hb⟩
  · exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (homeomorph (subset_union_left.trans hR))).symm.trans (h.2.1.trans
        (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
          (homeomorph (subset_union_right.trans hR))))
  · rw [← preimage_toBall_boundary] at hx ⊢
    obtain ⟨b, hb, hb'⟩ := h.2.2 _ hx
    have hS := connectedComponentIn_subset ((𝓡∂ 3).boundary (ClosedBall 3)) (toBall x)
    have : PreconnectedSpace (connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3)) (toBall x)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    rw [annuli_sutures]
    refine ⟨ofBall b (lt_norm (hS hb)), (isPreconnected_range (continuous_subtype_val.comp
      (homeomorph hS).continuous)).subset_connectedComponentIn ?_ ?_ ⟨⟨b, hb⟩, rfl⟩, hb'⟩
    · exact ⟨⟨_, mem_connectedComponentIn hx⟩, ofBall_toBall (lt_norm (x := toBall x) hx)⟩
    · exact range_subset_iff.2 fun y => hS y.2

end FurtherProofs.InstantonKnot.Handle

end
