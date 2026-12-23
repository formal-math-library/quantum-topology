/-
The surface without the centres of banded points is embedded in the surface without their intervals.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneHeight
import Canon.Lemmas.FurtherNotions.PointAction.ThinCharts

/-!
# Filling the intervals of banded points

The intervals of the banded points of a surface lie in disjoint embedded planes that miss a given
closed set off the intervals.  So the surface without the centres of the intervals is embedded in
the surface without the intervals, by a map that fixes the closed set.

## Main results

* `FurtherNotions.PointAction.exists_fill_intervals`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric Function

noncomputable section

namespace FurtherNotions.PointAction

/-- **The surface without the centres in the surface without the intervals.**  A closed set off the
intervals is fixed by a map which embeds the surface without the centres in the surface without the
intervals. -/
theorem exists_fill_intervals {S : ExtendedSurface} (P : WRT.BandedPoints S)
    {K : Set S.surface.carrier} (hK : IsClosed K) (hKP : Disjoint K (intervalSet P)) :
    ∃ s : S.surface.carrier → S.surface.carrier,
      (∀ x ∉ markedPoints P, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ s x) ∧
      (∀ x ∉ markedPoints P, S.surface.orientation.PreservesAt S.surface.orientation s x) ∧
      InjOn s (markedPoints P)ᶜ ∧ (∀ x ∉ markedPoints P, s x ∉ intervalSet P) ∧
      ∀ x ∈ K, s x = x := by
  rcases isEmpty_or_nonempty (Fin P.count) with hP | hP
  · exact ⟨id, fun x _ => (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).isLocalDiffeomorph x,
      fun x _ => Manifold.Orientation.preservesAt_id _ x, injOn_id _,
      fun x _ h => by simp [mem_intervalSet] at h, fun x _ => rfl⟩
  obtain ⟨E, hE, hEi, hEd, hEo, hEt⟩ := exists_intervalCharts P
  obtain ⟨ψ, hψ, hψi, hψr, hψt⟩ := exists_thin_plane (U := ⋂ i, E i ⁻¹' Kᶜ)
    (isOpen_iInter_of_finite fun i => hK.isOpen_compl.preimage (hE i).contMDiff.continuous)
    (fun t ht => mem_iInter.2 fun i hi => disjoint_left.1 hKP hi
      ((mem_intervalSet P).2 ⟨i, t, ht, (hEt i t ht).symm⟩)) 0 (one_half_pos (α := ℝ))
  let b := Complex.orthonormalBasisOneI.repr
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => ψ (b.symm v)
  have hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ := fun v =>
    (b.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hψ _)
  have hφi : Injective φ := hψi.comp b.symm.injective
  have hφ0 : φ 0 = !₂[0, 0] := by simpa [φ] using hψt 0 (by norm_num)
  have hφt : ∀ t ∈ Icc (-1 : ℝ) 1, !₂[t, 0] ∈ φ '' closedBall 0 (1 / 2) := fun t ht =>
    ⟨b ((0 + 1 / 2 * t : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, Complex.norm_real, zero_add,
        norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.2 ht),
      (congrArg ψ (b.symm_apply_apply _)).trans (hψt t ht)⟩
  obtain ⟨ν, hν⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hφ
    (Manifold.Orientation.euclidean 2)
  have hc : ∀ i, P.interval i 0 = E i (φ 0) := fun i => by
    rw [hφ0, ← hEt i 0 (by norm_num)]
  have hci : Injective fun i => P.interval i 0 := fun i j h =>
    (P.interval_injective i j 0 (by norm_num) 0 (by norm_num) h).1
  let c : S.surface.carrier → Fin P.count := invFun fun i => P.interval i 0
  have hcc : ∀ i, c (P.interval i 0) = i := leftInverse_invFun hci
  let D : ColouredCylinder.PlaneSystem S.surface (markedPoints P) :=
    { disc := fun p v => E (c p) (φ v)
      orient := ν
      isLocalDiffeomorph_disc := fun p v => (hφ v).comp _ _ (hE _ _)
      injective_disc := fun p => (hEi _).comp hφi
      preserves_disc := fun p v => (hEo _ _).comp (hν v)
        ((hE _).contMDiff.mdifferentiable (by simp) _) (hφ.contMDiff.mdifferentiable (by simp) v)
      disc_zero := by
        rintro _ ⟨i, rfl⟩
        simp only [hcc]
        exact (hc i).symm
      eq_of_disc_eq := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ v w h
        simp only [hcc] at h
        have hij : i = j := by
          by_contra hij
          exact disjoint_left.1 (hEd hij) (mem_range_self (φ v)) ⟨φ w, h.symm⟩
        rw [hij] }
  obtain ⟨r, hrd, hro, hri, hrr, hrn, -⟩ := D.exists_shrink (finite_markedPoints P)
  refine ⟨r, hrd, hro, hri, fun x hx h => ?_, fun x hx => hrn x fun h => ?_⟩
  · obtain ⟨i, t, ht, e⟩ := (mem_intervalSet P).1 h
    have h1 : 0 < D.height (r x) := hrr.le (mem_image_of_mem r hx)
    obtain ⟨v, hv, e'⟩ := hφt t ht
    rw [← e, ← hEt i t ht, ← e'] at h1
    have h2 : E i (φ v) = D.disc (P.interval i 0) v := by
      change _ = E (c (P.interval i 0)) (φ v)
      rw [hcc]
    rw [h2, D.height_disc ⟨i, rfl⟩, ColouredCylinder.rim_pos_iff] at h1
    rw [mem_closedBall_zero_iff] at hv
    nlinarith [norm_nonneg v]
  · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs h
    exact mem_iInter.1 (hψr (mem_range_self (b.symm v))) (c p) hx

end FurtherNotions.PointAction
