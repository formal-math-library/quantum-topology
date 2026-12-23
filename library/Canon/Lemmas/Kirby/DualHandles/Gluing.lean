/-
The part of the closed ball next to the 2-handle.
-/
import Canon.Lemmas.Kirby.DualHandles.Ring
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularSublevelChart

/-!
# The near part of the ball

The part `r < 3/5` of the closed ball of `ℂ²` contains the 2-handle that complements the ring, and
meets the ring in an open piece.  It is a smooth manifold with boundary, with a default value for
the points that do not lie in it.

## Main definitions

* `Kirby.DualHandles.nearPiece`: the part `r < 3/5` of the closed ball.
* `Kirby.DualHandles.nearOverlap`: its part `11/20 < r`, which lies in the ring.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

/-- The part `r < 3/5` of the closed ball. -/
def nearPiece : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1 ∩ {x | ‖zPart x‖ < 3 / 5}

/-- The set `r < 3/5` is open. -/
theorem isOpen_near : IsOpen {x : EuclideanSpace ℝ (Fin 4) | ‖zPart x‖ < 3 / 5} :=
  isOpen_lt contDiff_zPart.continuous.norm continuous_const

/-- An open subset of the closed ball is covered by charts of a smooth domain. -/
theorem exists_domainChart_ballInter {O : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O)
    (p : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ O)) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ O),
      (p : EuclideanSpace ℝ (Fin 4)) ∈ c.source := by
  obtain ⟨p, hp, hpO⟩ := p
  rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
  · exact Manifold.DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin
      (mem_interior.2 ⟨ball 0 1 ∩ O, fun x hx => ⟨ball_subset_closedBall hx.1, hx.2⟩,
        isOpen_ball.inter hO, mem_ball_zero_iff.2 h, hpO⟩)
  · refine Manifold.DomainChart.exists_of_regular finrank_euclideanSpace_fin hO hpO
      (F := fun x => 1 - ‖x‖ ^ 2) (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn ?_
      fun x hx => ?_
    · intro h0
      have h1 := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1
      rw [h1.fderiv] at h0
      have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L p) h0
      simp [h] at h2
    · rw [Set.mem_inter_iff, mem_closedBall_zero_iff, sub_nonneg,
        sq_le_one_iff₀ (norm_nonneg _)]
      exact and_iff_left hx

/-- Charts of the near part. -/
theorem exists_domainChart_near (p : nearPiece) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) nearPiece, (p : EuclideanSpace ℝ (Fin 4)) ∈ c.source :=
  exists_domainChart_ballInter isOpen_near p

instance : ChartedSpace (EuclideanHalfSpace 4) nearPiece :=
  Manifold.DomainChart.chartedSpace exists_domainChart_near

instance : IsManifold (𝓡∂ 4) ∞ nearPiece :=
  Manifold.DomainChart.isManifold exists_domainChart_near

instance : IsManifold (𝓡∂ 4) 1 nearPiece := IsManifold.of_le (n := ∞) (by simp)

/-- The centre lies in the near part. -/
theorem zero_mem_nearPiece : (0 : EuclideanSpace ℝ (Fin 4)) ∈ nearPiece :=
  ⟨mem_closedBall_self zero_le_one, by
    show ‖zPart 0‖ < 3 / 5
    rw [zPart, map_zero, Prod.fst_zero, norm_zero]
    norm_num⟩

open Classical in
/-- A point of the near part, with a default value. -/
def toNear (x : EuclideanSpace ℝ (Fin 4)) : nearPiece :=
  if h : x ∈ nearPiece then ⟨x, h⟩ else ⟨0, zero_mem_nearPiece⟩

/-- In the near part the point is the given one. -/
theorem val_toNear {x : EuclideanSpace ℝ (Fin 4)} (h : x ∈ nearPiece) :
    (toNear x : EuclideanSpace ℝ (Fin 4)) = x := by
  rw [toNear, dif_pos h]

/-- The overlap on the near side. -/
def nearOverlap : TopologicalSpace.Opens nearPiece :=
  ⟨{x | 11 / 20 < ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖},
    isOpen_lt continuous_const (contDiff_zPart.continuous.comp continuous_subtype_val).norm⟩

/-- Points of the overlap on the near side lie in the ring. -/
theorem mem_ring_of_mem_nearOverlap {x : nearPiece} (hx : x ∈ nearOverlap) :
    (x : EuclideanSpace ℝ (Fin 4)) ∈ solidRing :=
  (mem_ring_iff_of_half_le (by
    linarith [(show 11 / 20 < ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ from hx)])).2
    (mem_closedBall_zero_iff.1 x.2.1)

/-- A map into a piece with the standard orientation preserves the orientation at a point if,
followed by the inclusion, it is near that point a map of positive determinant after a map that
preserves the orientation. -/
theorem preservesAt_of_factor {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J 1 M] {oM : Manifold.Orientation J M}
    {A : Set (EuclideanSpace ℝ (Fin 4))} [ChartedSpace (EuclideanHalfSpace 4) A]
    [IsManifold (𝓡∂ 4) 1 A] {oA : Manifold.Orientation (𝓡∂ 4) A}
    (hA : oA.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hAd : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : A → EuclideanSpace ℝ (Fin 4)))
    {j : M → EuclideanSpace ℝ (Fin 4)} {G : M → A}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {x : M}
    (hj : oM.PreservesAt (Manifold.Orientation.euclidean 4) j x)
    (hjd : MDifferentiableAt J (𝓡 4) j x) (hG : MDifferentiableAt J (𝓡∂ 4) G x)
    (hF : DifferentiableAt ℝ F (j x)) (hdet : 0 < (fderiv ℝ F (j x)).det)
    (h : Subtype.val ∘ G =ᶠ[𝓝 x] F ∘ j) : oM.PreservesAt oA G x :=
  Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hA _)
    ((Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet) hj
      hF.mdifferentiableAt hjd).congr_of_eventuallyEq h.symm)
    ((hAd _).mdifferentiableAt (by simp)) hG

end Kirby.DualHandles
