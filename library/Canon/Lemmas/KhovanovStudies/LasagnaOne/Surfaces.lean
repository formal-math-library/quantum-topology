/-
The links of a split union.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.SphereBridge

/-!
# The links of a split union

The two links of a split union lie in two hemispheres, and their components add.

## Main results

* `KhovanovStudies.LasagnaOne.apply_zero_of_splitUnion`
* `KhovanovStudies.LasagnaOne.numComponents_splitUnion`
-/

open scoped Manifold ContDiff
open Metric Set Lasagna Knot FoamCat

noncomputable section

namespace KhovanovStudies.LasagnaOne

/-- A vertically framed link is the image of its link. -/
theorem carrier_eq_image {n : ℕ} {K : SphereLink} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsVerticalLink K L) : K.carrier = stereoInv '' L.carrier := by
  ext p
  simp only [OrientedFramedLink.carrier, h.1, mem_image, mem_ofPred_eq, Link.mem_carrier]
  constructor
  · rintro ⟨v, ⟨i, t, a, -, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-- The first coordinate keeps its sign on the sphere. -/
theorem stereoInv_apply_zero_sign (x : EuclideanSpace ℝ (Fin 3)) :
    (x 0 < 0 → (stereoInv x : EuclideanSpace ℝ (Fin 4)) 0 < 0) ∧
      (0 < x 0 → 0 < (stereoInv x : EuclideanSpace ℝ (Fin 4)) 0) := by
  have h : (stereoInv x : EuclideanSpace ℝ (Fin 4)) 0 = (‖x‖ ^ 2 + 1)⁻¹ * (2 * x 0) := by
    rw [stereoInv_coe]
    simp [stereoVec]
  have hpos : 0 < (‖x‖ ^ 2 + 1)⁻¹ := by positivity
  constructor <;> intro hx <;> rw [h]
  · exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg zero_lt_two hx)
  · exact mul_pos hpos (mul_pos zero_lt_two hx)

variable {X Y Z : DrawnLink} {L : Bool → SphereLink} {T : SphereLink}

/-- The links of a split union lie in two hemispheres. -/
theorem apply_zero_of_splitUnion (hX : IsVerticalLink (L false) X.link)
    (hY : IsVerticalLink (L true) Y.link) (hU : IsSplitUnion X Y Z) (b : Bool)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ (L b).carrier) :
    if b then 0 < (p : EuclideanSpace ℝ (Fin 4)) 0 else (p : EuclideanSpace ℝ (Fin 4)) 0 < 0 := by
  cases b
  · rw [carrier_eq_image hX] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (stereoInv_apply_zero_sign x).1 (hU.1 x hx)
  · rw [carrier_eq_image hY] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (stereoInv_apply_zero_sign x).2 (hU.2.1 x hx)

/-- **The components of a split union add.** -/
theorem numComponents_splitUnion (hU : IsSplitUnion X Y Z) :
    Z.numComponents = X.numComponents + Y.numComponents := by
  have hd : Disjoint X.link.carrier Y.link.carrier :=
    disjoint_left.2 fun x hx hy => (hU.1 x hx).not_gt (hU.2.1 x hy)
  have hX : ∀ i, range (X.link i) ⊆ X.link.carrier := subset_iUnion _
  have hY : ∀ i, range (Y.link i) ⊆ Y.link.carrier := subset_iUnion _
  have h := FinitePieces.card_connectedComponents
    (C := Sum.elim (fun i => range (X.link i)) fun i => range (Y.link i)) (by
      rintro (i | i)
      exacts [X.link.isConnected_range i, Y.link.isConnected_range i]) (by
      rintro (i | i)
      exacts [(X.link.isCompact_range i).isClosed, (Y.link.isCompact_range i).isClosed]) (by
      rintro (i | i) (j | j) hij
      · exact X.link.pairwise_disjoint_range fun e => hij (congrArg _ e)
      · exact hd.mono (hX i) (hY j)
      · exact hd.symm.mono (hY i) (hX j)
      · exact Y.link.pairwise_disjoint_range fun e => hij (congrArg _ e))
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, iUnion_sum] at h
  rw [← h, ← Z.link.card_connectedComponents_carrier, hU.2.2.1]
  rfl

end KhovanovStudies.LasagnaOne

end
