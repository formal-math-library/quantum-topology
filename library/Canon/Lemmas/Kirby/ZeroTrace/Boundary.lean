/-
The boundary of a 0-trace is the surgered sphere, and it determines the framing.
-/
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Canon.Lemmas.Manifold.ChartSign

/-!
# The boundary of a 0-trace

A 0-trace with boundary charts has as boundary the image of the surgered sphere of its tube.  A
homeomorphism between the traces of two tubes that carries one surgered sphere into the other
restricts to a homeomorphism of them, so by the first homology group of the surgered sphere the
linking numbers of the parallels have one absolute value.

## Main results

* `Kirby.TraceGluing.boundary_eq`: the boundary is the surgered sphere.
* `Kirby.natAbs_sphereLinkingNumber_eq`: the comparison of two tubes.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

namespace TraceGluing

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  (G : TraceGluing T W)

include G

/-- The open ball maps to interior points. -/
theorem isInteriorPoint_ball {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    (𝓡∂ 4).IsInteriorPoint (G.ball p) := by
  refine Manifold.isInteriorPoint_of_chart (D := Metric.ball 0 1) rfl isOpen_ball
    (G.continuousOn_ball.mono ball_subset_closedBall) (G.injOn_ball.mono ball_subset_closedBall)
    (fun U hU hUo => ?_) (mem_ball_zero_iff.2 hp)
  have he : G.ball '' U = G.toHomeomorph ''
      (Trace.ball (attachingMap T) '' (Subtype.val ⁻¹' U)) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, ball_subset_closedBall (hU hu)⟩, hu, (G.ball_eq ⟨u, _⟩).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, G.ball_eq u⟩
  rw [he, G.toHomeomorph.isOpen_image, ← (Trace.isQuotientMap_mk (attachingMap T)).isOpen_preimage]
  refine isOpen_sum_iff.2 ⟨?_, ?_⟩
  · convert hUo.preimage continuous_subtype_val using 1
    ext u
    exact ⟨fun ⟨v, hv, e⟩ => Trace.ball_injective (attachingMap T) e ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨i, q⟩ ⟨v, hv, e⟩
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨ha, hp⟩ := (Trace.ball_eq_handle_iff_exists (attachingMap T)).1 e
    have h1 := mem_ball_zero_iff.1 (hU hv)
    rw [hp, norm_eq_of_mem_sphere] at h1
    exact lt_irrefl _ h1

/-- The open bidisc maps to interior points. -/
theorem isInteriorPoint_handle {q : ℂ × ℂ} (h1 : ‖q.1‖ < 1) (h2 : ‖q.2‖ < 1) :
    (𝓡∂ 4).IsInteriorPoint (G.handle q) := by
  refine Manifold.isInteriorPoint_of_chart (F := ℂ × ℂ) (D := Metric.ball 0 1 ×ˢ Metric.ball 0 1)
    (by simp [Complex.finrank_real_complex]) (isOpen_ball.prod isOpen_ball)
    (G.continuousOn_handle.mono (prod_mono ball_subset_closedBall ball_subset_closedBall))
    (G.injOn_handle.mono (prod_mono ball_subset_closedBall ball_subset_closedBall))
    (fun U hU hUo => ?_) ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩
  have he : G.handle '' U = G.toHomeomorph ''
      (Trace.handle (attachingMap T) 0 '' {u | ((u.1 : ℂ), (u.2 : ℂ)) ∈ U}) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨(⟨u.1, ball_subset_closedBall (hU hu).1⟩, ⟨u.2, ball_subset_closedBall (hU hu).2⟩),
        hu, (G.handle_eq (⟨u.1, _⟩, ⟨u.2, _⟩)).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨((u.1 : ℂ), (u.2 : ℂ)), hu, G.handle_eq u⟩
  rw [he, G.toHomeomorph.isOpen_image, ← (Trace.isQuotientMap_mk (attachingMap T)).isOpen_preimage]
  refine isOpen_sum_iff.2 ⟨?_, ?_⟩
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem ?_
    rintro v ⟨u, hu, e⟩
    obtain ⟨ha, -⟩ := (Trace.ball_eq_handle_iff_exists (attachingMap T)).1 e.symm
    exact (mem_ball_zero_iff.1 (hU hu).1).ne ha
  · have hc : Continuous fun v : Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
        ((v.2.1 : ℂ), (v.2.2 : ℂ)) := by fun_prop
    convert hUo.preimage hc using 1
    ext ⟨i, v⟩
    obtain rfl := Subsingleton.elim i 0
    constructor
    · rintro ⟨u, hu, e⟩
      have h := congrArg G.toHomeomorph e
      rw [← G.handle_eq] at h
      have h' := h.trans (G.handle_eq v).symm
      have hm : ∀ w : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
          ((w.1 : ℂ), (w.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
        fun w => ⟨w.1.2, w.2.2⟩
      exact show ((v.1 : ℂ), (v.2 : ℂ)) ∈ U from G.injOn_handle (hm u) (hm v) h' ▸ hu
    · exact fun hv => ⟨v, hv, rfl⟩

/-- The boundary of the trace is the surgered sphere. -/
theorem boundary_eq [IsManifold (𝓡∂ 4) ∞ W] :
    (𝓡∂ 4).boundary W = G.toHomeomorph '' Trace.surgeredSphere (attachingMap T) := by
  refine Subset.antisymm (fun x hx => ?_) G.surgeredSphere_subset_boundary
  by_contra h
  rw [← ModelWithCorners.compl_interior] at hx
  refine hx ?_
  rcases G.cases_of_notMem_surgeredSphere h with
    ⟨p, hp, rfl⟩ | ⟨a, b, hb, rfl⟩ | ⟨q, h1, h2, rfl⟩
  · exact G.isInteriorPoint_ball hp
  · exact G.isInteriorPoint_seam a hb
  · exact G.isInteriorPoint_handle h1 h2

end TraceGluing

/-- If a homeomorphism of the traces of two tubes of knots carries one surgered sphere into the
other, the parallels of the two tubes have linking numbers of one absolute value. -/
theorem natAbs_sphereLinkingNumber_eq
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T' : Knot.Tube K'}
    (ψ : Trace (attachingMap T) ≃ₜ Trace (attachingMap T'))
    (hψ : MapsTo ψ (Trace.surgeredSphere (attachingMap T))
      (Trace.surgeredSphere (attachingMap T'))) :
    ((T.corePair 0).sphereLinkingNumber 0 1).natAbs =
      ((T'.corePair 0).sphereLinkingNumber 0 1).natAbs := by
  obtain ⟨e⟩ := Trace.nonempty_homeomorph_surgeredSphere_of_mapsTo T T' ψ hψ
  obtain ⟨E⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T (Homeomorph.refl _)
  obtain ⟨E'⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T' e
  have h := Nat.card_congr (E.symm.trans E').toEquiv
  rwa [Nat.card_zmod, Nat.card_zmod] at h

end Kirby
