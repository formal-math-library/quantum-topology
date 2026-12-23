/-
Motions of a surface which span over a compact set.
-/
import Canon.Bridge.Proofs.Skein.Marked.Push

/-!
# Spanning motions over compact sets

`Skein.MarkedBridge.exists_spanning_motion` gives a compact surface a motion whose velocities span
at every point.  On any surface there is a motion with finitely many parameters which spans at the
points of a given compact set.

## Main results

* `Published2.Links.StatedTangle.exists_moves_nhds`: two moves which span near a point.
* `Published2.Links.StatedTangle.exists_motion_spanning`: a motion which spans over a compact set.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The images of nonzero multiples of the two coordinate vectors under a bijective linear map span
the plane. -/
private theorem exists_smul_add_smul_eq
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : Bijective L) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ r s : ℝ,
      r • L (a • EuclideanSpace.single 0 1) + s • L (b • EuclideanSpace.single 1 1) = w := by
  obtain ⟨v, rfl⟩ := hL.2 w
  refine ⟨v 0 / a, v 1 / b, ?_⟩
  rw [← map_smul, ← map_smul, ← map_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha,
    div_mul_cancel₀ _ hb]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Near every point of a surface there are two moves whose velocities span the plane at interior
points; that of the second vanishes nowhere. -/
theorem exists_moves_nhds (o : ManifoldOrientation (𝓡∂ 2) F) (x : F) :
    ∃ (O : Set F) (p q : ℝ × F → F), O ∈ 𝓝 x ∧ IsMotion p ∧ IsMotion q ∧
      ∀ y ∈ O, ((𝓡∂ 2).IsInteriorPoint y →
        ∀ w, ∃ r s : ℝ, r • pushVec p y 1 + s • pushVec q y 1 = w) ∧ pushVec q y 1 ≠ 0 := by
  have hne : ∀ {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}, Bijective L →
      ∀ {b : ℝ}, b ≠ 0 → L (b • EuclideanSpace.single 1 1) ≠ 0 := fun hL b hb h =>
    hb ((smul_eq_zero.1 (hL.1 (h.trans (map_zero _).symm))).resolve_right (by simp))
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · obtain ⟨ψ, hψ, hψ0⟩ := StatedClosed.exists_isPositivePlaneChart (o := o) hx
    have hd : ∀ p, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ p) := fun p =>
      StatedClosed.IsPositivePlaneChart.bijective_differential hψ p
    obtain ⟨a, p, ha, hp, hpv⟩ := exists_planeMove hψ.1 hψ.2.1 hd (EuclideanSpace.single 0 1)
    obtain ⟨b, q, hb, hq, hqv⟩ := exists_planeMove hψ.1 hψ.2.1 hd (EuclideanSpace.single 1 1)
    refine ⟨ψ '' Metric.ball 0 1, p, q,
      (hψ.1.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, by simp, hψ0⟩, hp, hq, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' := Metric.ball_subset_closedBall hz
    rw [hpv z hz', hqv z hz']
    exact ⟨fun _ w => exists_smul_add_smul_eq (hd z) ha.ne' hb.ne' w, hne (hd z) hb.ne'⟩
  · obtain ⟨ψ, hψ, hψ0, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hx
      (W := univ) Filter.univ_mem
    obtain ⟨b, q, hb, hq, hqv⟩ := exists_halfPlaneMove hψ.1 hψ.2.1 hψ.bijective_differential
      contDiff_squareBump (fun v hv => squareBump_eq_zero hv)
      (EuclideanSpace.single 1 1) (k := fun _ => 0) (fun v => by simp) (fun v => by simp)
    obtain ⟨a, p, ha, hp, hpv⟩ := exists_halfPlaneMove hψ.1 hψ.2.1 hψ.bijective_differential
      (u := fun v => v 0 * squareBump v) ((contDiff_piLp_apply 2).mul contDiff_squareBump)
      (fun v hv => by simp [squareBump_eq_zero hv])
      (EuclideanSpace.single 0 1) (k := squareBump) (fun v => by simp) fun v => by
        rw [squareBump, abs_mul, abs_of_nonneg slideBump.nonneg, abs_of_nonneg slideBump.nonneg]
        exact mul_le_one₀ slideBump.le_one slideBump.nonneg slideBump.le_one
    refine ⟨ψ '' ((𝓡∂ 2) ⁻¹' Metric.ball 0 1), p, q,
      (hψ.1.isOpenMap _ (Metric.isOpen_ball.preimage (𝓡∂ 2).continuous)).mem_nhds
        ⟨halfPlanePoint 0, ?_, hψ0⟩, hp, hq, ?_⟩
    · show (halfPlanePoint 0).1 ∈ Metric.ball _ _
      rw [val_halfPlanePoint (by simp)]
      simp [EuclideanSpace.norm_eq]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : squareBump ((𝓡∂ 2) z) = 1 := squareBump_eq_one (Metric.ball_subset_closedBall hz)
    have hd := hψ.bijective_differential z
    simp only [hpv z, hqv z, h1, mul_one]
    refine ⟨fun hint w => exists_smul_add_smul_eq hd (mul_ne_zero ha.ne' fun h0 => ?_) hb.ne' w,
      hne hd hb.ne'⟩
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hψ.isBoundaryPoint h0) hint

/-- **A surface has a motion with finitely many parameters which spans over a given compact
set.** -/
theorem exists_motion_spanning (o : ManifoldOrientation (𝓡∂ 2) F) {K : Set F} (hK : IsCompact K) :
    ∃ (N : ℕ) (P : (Fin N → ℝ) × F → F), IsMotion P ∧ ∀ x ∈ K, IsSpanningAt P x := by
  choose O p q hO hp hq hspan using exists_moves_nhds o
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover O fun x _ => hO x
  let e := Fintype.equivFin (t × Bool)
  obtain ⟨P, hP, hPl⟩ := exists_motion_of_moves
    (fun k => cond (e.symm k).2 (p (e.symm k).1) (q (e.symm k).1)) fun k => by
      cases (e.symm k).2
      exacts [hq _, hp _]
  refine ⟨_, P, hP, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  have hkp : pushVec P y (Pi.single (e (⟨x, hx⟩, true)) 1) = pushVec (p x) y 1 := by
    rw [pushVec_single hP hPl]
    simp
  have hkq : pushVec P y (Pi.single (e (⟨x, hx⟩, false)) 1) = pushVec (q x) y 1 := by
    rw [pushVec_single hP hPl]
    simp
  obtain ⟨h1, h2⟩ := hspan x y hyx
  refine ⟨fun hint w => ?_, ⟨Pi.single (e (⟨x, hx⟩, false)) 1, by rwa [hkq]⟩⟩
  obtain ⟨r, s, hrs⟩ := h1 hint w
  exact ⟨r • Pi.single (e (⟨x, hx⟩, true)) 1 + s • Pi.single (e (⟨x, hx⟩, false)) 1, by
    rw [map_add, map_smul, map_smul, hkp, hkq, hrs]⟩

end Published2.Links.StatedTangle
