/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Retiled

/-!
# The squares of a coloured graph on an end

A coloured surface that is an end of a coloured graph is parametrised near a marked point by the
square across the end of the arc there.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_isPatch`: the parametrisation.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredSurface.EndIso

open FurtherTheorems.GraphHQFT.Thickening

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

/-- The square across the end of the arc at a marked point. -/
def square (a : M.marks) : EuclideanSpace ℝ (Fin 2) → P.space.W :=
  face (P.graph.arc (r.tip a).1) (r.tip a).2

/-- The square is not on the other end. -/
theorem mapsTo_square (a : M.marks) : MapsTo (r.square a) tile (range (endIncl P.space (!o)))ᶜ := by
  have hA := fun q (hq : q ∈ tile) =>
    isThick_face (P.graph.isThick_arc _) (r.tip_notMem a) (mem_box_of_tile _ hq)
  have hc : IsPreconnected (r.square a '' tile) := convex_tile.isPreconnected.image _ fun q hq =>
    (hA q hq).1.continuousAt.continuousWithinAt
  have hb : r.square a '' tile ⊆ range (endIncl P.space o) ∪ range (endIncl P.space (!o)) := by
    rintro _ ⟨q, hq, rfl⟩
    have h : r.square a q ∈ (𝓡∂ (2 + 1)).boundary P.space.W := (hA q hq).2.1.self_of_nhds
    rw [← P.space.range_union] at h
    cases o
    exacts [h, h.symm]
  have hd : Disjoint (range (endIncl P.space o)) (range (endIncl P.space (!o))) := by
    cases o
    exacts [P.space.disjoint_range, P.space.disjoint_range.symm]
  have hcl : ∀ o, IsClosed (range (endIncl P.space o)) := fun o => by
    cases o
    exacts [P.space.isClosedEmbedding₀.isClosed_range, P.space.isClosedEmbedding₁.isClosed_range]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _ (hcl _) (hcl _) hb
    (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact fun q hq => disjoint_left.1 hd (h (mem_image_of_mem _ hq))
  · exact (disjoint_left.1 hd ⟨_, r.toFun_mark a⟩ (h (mem_image_of_mem _ tileMid_mem))).elim

/-- **The surface is parametrised by the square** across the end of the arc at a marked point.  The
tangent direction of the point is that of the framing, and by its sign the parametrisation preserves
or reverses the orientation. -/
theorem exists_isPatch (a : M.marks) :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → M.M) (U : Set (EuclideanSpace ℝ (Fin 2)))
      (D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsPatch (𝓡 2) Q U ∧ tile ⊆ U ∧ Q tileMid = a ∧ (∀ q ∈ U, r.toFun (Q q) = r.square a q) ∧
      (∀ q ∈ U, HasMFDerivAt (𝓡 2) (𝓡 2) Q q (D q)) ∧
      (∃ l > (0 : ℝ), (M.direction a).someVector = l • D tileMid (EuclideanSpace.single 1 1)) ∧
      ∀ q ∈ tile, 0 < cond (M.sign a) (-1) 1 * (((M.orientation.sign (Q q) : ℤ) : ℝ) *
        LinearMap.det (D q).toLinearMap) := by
  have hF : face (P.graph.arc (r.tip a).1 ∘ endHalf (r.tip a).2) (r.tip a).2 = r.square a :=
    face_endHalf _ _
  have hA := isThick_endHalf (P.graph.isThick_arc _) (r.tip_notMem a)
  obtain ⟨c, -, -, hc, hci, hc₀, -⟩ := exists_collar_faces (fun _ : Unit => hA)
    (fun i j h => (h rfl).elim) r.contMDiff r.injective r.mem_boundary r.injective_mfderiv
  have hO : IsClosed (range (endIncl P.space (!o))) := by
    cases o
    exacts [P.space.isClosedEmbedding₁.isClosed_range, P.space.isClosedEmbedding₀.isClosed_range]
  obtain ⟨Q, U, hQ, hU, hQU⟩ := exists_isPatch_face (i := r.toFun) hA hc hci hc₀ hO.isOpen_compl (by
    rintro w ⟨hw, hw'⟩
    rw [r.range_toFun]
    rw [← P.space.range_union] at hw'
    cases o
    exacts [hw'.resolve_right hw, hw'.resolve_left hw]) (hF ▸ r.mapsTo_square a)
  rw [hF] at hQU
  replace hQU : ∀ q ∈ U, r.toFun (Q q) = r.square a q := fun q hq => (hQU q hq).1
  let D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun q => mfderiv (𝓡 2) (𝓡 2) Q q
  have hD : ∀ q ∈ U, HasMFDerivAt (𝓡 2) (𝓡 2) Q q (D q) := fun q hq =>
    ((hQ.contMDiffOn.contMDiffAt (hQ.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt
  let R : M.M → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) := fun m =>
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun m
  have hR : ∀ m, HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) r.toFun m (R m) := fun m =>
    ((r.contMDiff m).mdifferentiableAt (by simp)).hasMFDerivAt
  have hJ : ∀ q ∈ U, HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (r.square a) q ((R (Q q)).comp (D q)) :=
    fun q hq => (HasMFDerivAt.comp (g := r.toFun) q (hR _) (hD q hq)).congr_of_eventuallyEq
      (eventually_of_mem (hQ.isOpen.mem_nhds hq) fun q hq => (hQU q hq).symm)
  have hm : Q tileMid = a := r.injective ((hQU _ (hU tileMid_mem)).trans (r.toFun_mark a).symm)
  refine ⟨Q, U, D, hQ, hU, hm, hQU, hD, ?_, fun q hq => ?_⟩
  · have hJ₀ := hJ _ (hU tileMid_mem)
    rw [hm] at hJ₀
    have hv : velocity (P.graph.rise (.inl (r.tip a).1) (1 / 2, level (r.tip a).2)) =
        R (a : M.M) (D tileMid (EuclideanSpace.single 1 1)) := by
      refine (velocity_face hJ₀.mdifferentiableAt).trans ((DFunLike.congr_fun hJ₀.mfderiv _).trans
        (congrArg (fun v => R (a : M.M) (D tileMid v)) ?_))
      ext i
      fin_cases i <;> simp
    have hd := r.direction_eq a
    have h₀ := P.graph.velocity_end_ne_zero (r.tip_notMem a)
    rw [hv] at hd h₀
    exact ((r.injective_mfderiv a).sameRay_map_iff (R := ℝ)).1 hd
      |>.exists_pos_right (M.direction a).someVector_ne_zero fun h => h₀ ((congrArg (R _) h).trans
        (map_zero (R _)))
  · have h₁ : 0 < cond o 1 (-1) * ((((P.space.orientation.sign (r.toFun (Q q)) *
        M.orientation.sign (Q q) : ℤˣ) : ℤ) : ℝ) * boundaryOrientationDet (R (Q q))) :=
      r.orientation_pos (Q q)
    have h₂ : boundaryOrientationDet ((R (Q q)).comp (D q)) =
        LinearMap.det (D q).toLinearMap * boundaryOrientationDet (R (Q q)) :=
      boundaryOrientationDet_comp_right (fun v =>
        Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary (hR _).mdifferentiableAt
          (r.mem_boundary _) v) (D q)
    have h₃ : 0 < cond (r.tip a).2 (-1) 1 * (((P.space.orientation.sign (r.square a q) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (r.square a) q)) :=
      (isThick_face (P.graph.isThick_arc _) (r.tip_notMem a) (mem_box_of_tile _ hq)).2.2
    rw [(hJ q (hU hq)).mfderiv, ← hQU q (hU hq)] at h₃
    erw [h₂] at h₃
    have hσ := ManifoldOrientation.coe_sign_mul_self (P.space.orientation.sign (r.toFun (Q q)))
    have he : (cond ((r.tip a).2 == o) (-1) 1 : ℝ) = cond o 1 (-1) * cond (r.tip a).2 (-1) 1 := by
      cases o <;> cases (r.tip a).2 <;> simp
    rw [Units.val_mul, Int.cast_mul] at h₁
    refine pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos h₁ h₃) ?_) (mul_self_nonneg
      (boundaryOrientationDet (R (Q q))))
    rw [r.sign_eq, he]
    linear_combination (cond o 1 (-1) * cond (r.tip a).2 (-1) 1 *
      ((M.orientation.sign (Q q) : ℤ) : ℝ) * LinearMap.det (D q).toLinearMap *
        boundaryOrientationDet (R (Q q)) ^ 2) * hσ

end FurtherTheory.GraphHQFT.ColouredSurface.EndIso

end
