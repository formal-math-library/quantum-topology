/-
A small circle beside a framed tangle can be moved where the tangle does not stand in its way.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.Homfly.CircleBeside.DiscMoves
import Canon.Lemmas.Homfly.TanglePush
import Canon.Lemmas.Skein.SqrtSign

/-!
# The place of a small circle

Two framed tangles over a plane surface consist of the tangle `T` and a trivial circle in an
oriented coordinate cube that misses `T`.  They are isotopic if the centres of the cubes lie in one
connected part of the complement of `T`.

## Main results

* `Homfly.points_of_showsPicture`: the framed points of a tangle with one more picture.
* `Homfly.mk_eq_of_trivialCircle`: the isotopy.
-/

noncomputable section

namespace Homfly

open Set Function Manifold Metric Skein
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {L L' : FramedCurves} {φ : R3 → R3} {P : Set (R3 × R3 × R3)}

/-- The points of a framed tangle form a compact set. -/
theorem IsSurfaceTangle.isCompact_fst_points (hL : IsSurfaceTangle F Qin Qout L) :
    IsCompact (Prod.fst '' L.points) := by
  simp only [FramedCurves.points, image_union, image_iUnion, fst_image_framedPointsOn]
  refine (isCompact_iUnion fun i => isCompact_Icc.image (hL.1 i).1.continuous).union
    (isCompact_iUnion fun j => ?_)
  rw [image_univ, ← (hL.2.1 j).2.2.1.image_Icc one_pos 0]
  exact isCompact_Icc.image (hL.2.1 j).1.continuous

/-- Curves that show a picture where `L` shows nothing, and agree with `L` elsewhere, have the
framed points of `L` and of the picture. -/
theorem points_of_showsPicture (h : ShowsPicture φ ∅ L) (h' : ShowsPicture φ P L')
    (ha : AgreeOff φ L L') :
    L'.points = L.points ∪ pushPoints φ '' (P ∩ Prod.fst ⁻¹' standardBall) := by
  have h0 : L.points ∩ Prod.fst ⁻¹' (φ '' standardBall) = ∅ := by simpa [ShowsPicture] using h
  have h1 : L.points \ Prod.fst ⁻¹' (φ '' standardBall) = L.points := by
    rw [← inter_union_sdiff L.points (Prod.fst ⁻¹' (φ '' standardBall)), h0]
    simp
  rw [← sdiff_union_inter L'.points (Prod.fst ⁻¹' (φ '' standardBall)), ← ha, h1]
  exact congrArg _ h'

/-- The points of the trivial circle lie in the closed unit ball. -/
theorem mem_closedBall_of_mem_trivialCircle {q : R3 × R3 × R3} (hq : q ∈ trivialCircle) :
    q.1 ∈ closedBall (0 : R3) 1 := by
  obtain ⟨t, -, a, e, b, -, -, rfl⟩ := hq
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  show ‖Knot.unknotCurve t 0‖ ^ 2 + ‖Knot.unknotCurve t 1‖ ^ 2 + ‖Knot.unknotCurve t 2‖ ^ 2 ≤ 1
  simp [Knot.unknotCurve]

/-- **The place of a small circle.**  Two framed tangles consist of `T` and a trivial circle in a
coordinate cube that misses `T`. They are isotopic if the centres of the cubes lie in a connected
set over the surface that misses `T`. -/
theorem mk_eq_of_trivialCircle {T T₁ T₂ : {L // IsSurfaceTangle F Qin Qout L}} {φ₁ φ₂ : R3 → R3}
    (hφ₁ : IsChartIn (thickening F) φ₁) (h₁ : ShowsPicture φ₁ ∅ T.1)
    (h₁' : ShowsPicture φ₁ trivialCircle T₁.1) (ha₁ : AgreeOff φ₁ T.1 T₁.1)
    (hφ₂ : IsChartIn (thickening F) φ₂) (h₂ : ShowsPicture φ₂ ∅ T.1)
    (h₂' : ShowsPicture φ₂ trivialCircle T₂.1) (ha₂ : AgreeOff φ₂ T.1 T₂.1)
    {U : Set R3} (hU : IsPreconnected U) (hUF : U ⊆ thickening F)
    (hUT : Disjoint U (Prod.fst '' T.1.points)) (h0₁ : φ₁ 0 ∈ U) (h0₂ : φ₂ 0 ∈ U) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) T₁ = Quot.mk _ T₂ := by
  have h00 : (0 : R3) ∈ standardBall := fun k => by simp
  let W := thickening F \ Prod.fst '' T.1.points
  have hW : IsOpen W := (isOpen_thickening F).sdiff T.2.isCompact_fst_points.isClosed
  have hmiss : ∀ {φ : R3 → R3}, IsChartIn (thickening F) φ → ShowsPicture φ ∅ T.1 →
      φ '' standardBall ⊆ W := by
    intro φ hφ h
    refine fun p hp => ⟨hφ.2 hp, ?_⟩
    rintro ⟨q, hq, rfl⟩
    have h0 : T.1.points ∩ Prod.fst ⁻¹' (φ '' standardBall) = ∅ := by simpa [ShowsPicture] using h
    exact h0.subset ⟨hq, hp⟩
  let C := connectedComponentIn W (φ₁ 0)
  have hUW : U ⊆ W := fun p hp => ⟨hUF hp, fun h => disjoint_left.1 hUT hp h⟩
  have hC : C ⊆ thickening F := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hc : ∀ {φ : R3 → R3}, IsChartIn (thickening F) φ → ShowsPicture φ ∅ T.1 → φ 0 ∈ U →
      IsChartIn C φ := by
    intro φ hφ h h0
    refine ⟨hφ.1, ?_⟩
    have h1 := (convex_standardBall.isPreconnected.image φ
      hφ.1.1.continuous.continuousOn).subset_connectedComponentIn ⟨0, h00, rfl⟩ (hmiss hφ h)
    have h2 := hU.subset_connectedComponentIn h0₁ hUW h0
    rwa [← connectedComponentIn_eq h2] at h1
  obtain ⟨Θ, hΘ, he⟩ := (hc hφ₁ h₁ h0₁).carries hW.connectedComponentIn
    isPreconnected_connectedComponentIn (hc hφ₂ h₂ h0₂)
  have hCT : ∀ q ∈ T.1.points, q.1 ∉ C := fun q hq h =>
    (connectedComponentIn_subset _ _ h).2 ⟨q, hq, rfl⟩
  have hend : Disjoint T₁.1.ends C := by
    have e : T₁.1.ends = T.1.ends := by
      rw [FramedCurves.ends, FramedCurves.ends, T₁.2.2.2.2.2.2.2.2.1, T₁.2.2.2.2.2.2.2.2.2.1,
        T.2.2.2.2.2.2.2.2.1, T.2.2.2.2.2.2.2.2.2.1]
    rw [e, disjoint_left]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hCT _ (Or.inl (mem_iUnion.2 ⟨i, 0, ⟨le_rfl, zero_le_one⟩, 1, 1, 0, one_pos, one_pos,
        rfl⟩))
    · exact hCT _ (Or.inl (mem_iUnion.2 ⟨i, 1, ⟨zero_le_one, le_rfl⟩, 1, 1, 0, one_pos, one_pos,
        rfl⟩))
  rw [mk_carry hΘ hC T₁ hend]
  refine IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_
  have hin : trivialCircle ∩ Prod.fst ⁻¹' standardBall = trivialCircle :=
    inter_eq_left.2 fun q hq k => by
      have h2 : |q.1 k| ≤ ‖q.1‖ := by simpa using PiLp.norm_apply_le q.1 k
      linarith [mem_closedBall_zero_iff.1 (mem_closedBall_of_mem_trivialCircle hq)]
  rw [points_carry ((hΘ.contDiff 1).differentiable (by simp)) T₁.2,
    points_of_showsPicture h₁ h₁' ha₁, points_of_showsPicture h₂ h₂' ha₂, image_union, hin,
    image_image]
  refine congrArg₂ _ ?_ (image_congr fun q hq => ?_)
  · refine (image_congr fun q hq => ?_).trans (image_id _)
    obtain ⟨h1, h2⟩ := apply_and_fderiv_of_notMem hΘ 1 (hCT q hq)
    simp [pushPoints, h1, h2]
  · have h1 : (fun x => Θ 1 (φ₁ x)) =ᶠ[𝓝 q.1] φ₂ :=
      eventually_nhdsSet_iff_forall.1 he _ (mem_closedBall_of_mem_trivialCircle hq)
    rw [← pushPoints_comp ((hΘ.contDiff 1).differentiable (by simp) _)
      (hφ₁.1.1.contDiff.differentiable (by simp) _)]
    have h2 : (Θ 1 ∘ φ₁) q.1 = φ₂ q.1 := h1.eq_of_nhds
    have h3 : fderiv ℝ (Θ 1 ∘ φ₁) q.1 = fderiv ℝ φ₂ q.1 := h1.fderiv_eq
    simp only [pushPoints, h2, h3]

end Homfly
