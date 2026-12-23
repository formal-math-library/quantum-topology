/-
Boundary points of a manifold homeomorphic to the trace of a tube.
-/
import Canon.Lemmas.Kirby.DiscPoint
import Canon.Lemmas.Kirby.SurgeryFilling

/-!
# Boundary points of a manifold homeomorphic to the trace of a tube

In the trace of a tube of a link the points of the sphere outside the closed tube have open
neighbourhoods in the ball, and the points `(a, b)` of the handle with `|a| < 1` in the handle.
So a homeomorphism carries the surgered sphere into the closure of the boundary of the target.

## Main results

* `Kirby.map_handle_mem_boundary`, `Kirby.map_ball_mem_boundary_of_notMem_closedTube`: the points
  of the surgered sphere off the seam go to boundary points.
* `Kirby.image_surgeredSphere_subset_closure_boundary`: the surgered sphere goes into the closure
  of the boundary.
-/

open scoped Manifold Topology
open Metric Set Function Module Topology

noncomputable section

namespace Kirby

open UnknotZeroTrace (R4 R3 R2)

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : R4) 1) n}
  (T : Knot.Tube K) {X : Type*} [TopologicalSpace X] (φ : Trace (attachingMap T) ≃ₜ X)

/-- Points of the sphere outside the closed tube go to boundary points. -/
theorem map_ball_mem_boundary_of_notMem_closedTube
    (x : sphere (0 : R4) 1) (hx : x ∉ T.closedTube) :
    φ (Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∈
      TopManifold.boundary 4 X := by
  set C : Set (closedBall (0 : R4) 1) :=
    (fun y : sphere (0 : R4) 1 => (⟨y, sphere_subset_closedBall y.2⟩ : closedBall (0 : R4) 1)) ''
      T.closedTube
  have hC : IsClosed C := (T.isCompact_closedTube.image
    (Continuous.subtype_mk continuous_subtype_val _)).isClosed
  have hopen : IsOpenEmbedding fun p : (Cᶜ : Set (closedBall (0 : R4) 1)) =>
      Trace.ball (attachingMap T) p := by
    refine .of_continuous_injective_isOpenMap
      ((Trace.continuous_ball (attachingMap T)).comp continuous_subtype_val)
      ((Trace.ball_injective (attachingMap T)).comp Subtype.val_injective) fun U hU => ?_
    have hU' : IsOpen (Subtype.val '' U) := hC.isOpen_compl.isOpenMap_subtype_val U hU
    rw [← (Trace.isQuotientMap_mk (attachingMap T)).isOpen_preimage]
    have he : Trace.mk (attachingMap T) ⁻¹'
          ((fun p : (Cᶜ : Set _) => Trace.ball (attachingMap T) p) '' U) =
        Sum.inl '' (Subtype.val '' U) := by
      ext z
      constructor
      · rintro ⟨p, hp, hpz⟩
        rcases z with q | ⟨i, q⟩
        · exact ⟨q, ⟨p, hp, Trace.ball_injective (attachingMap T) hpz⟩, rfl⟩
        · obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff_exists (attachingMap T)).1 hpz
          refine absurd ⟨(attachingMap T) i (⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩, q.2), ?_, ?_⟩ p.2
          · exact mem_iUnion.2 ⟨i, (Complex.arg (q.1 : ℂ), (q.2 : ℂ)), ⟨mem_univ _, q.2.2⟩, rfl⟩
          · exact Subtype.ext h2.symm
      · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [he]
    exact isOpenMap_inl _ hU'
  have hmem : (⟨x, sphere_subset_closedBall x.2⟩ : closedBall (0 : R4) 1) ∈ Cᶜ := by
    rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := Subtype.ext (Subtype.mk.inj hyx)
    exact hx (hyx' ▸ hy)
  refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (φ.isOpenEmbedding.comp hopen)
    (⟨_, hmem⟩ : (Cᶜ : Set _))).2 ?_
  rw [TopManifold.boundary_subtype_of_isOpen hC.isOpen_compl, TopManifold.boundary_closedBall]
  exact mem_sphere_zero_iff_norm.1 x.2

/-- Points `(a, b)` of the handle with `|a| < 1` and `|b| = 1` go to boundary points. -/
theorem map_handle_mem_boundary (i : Fin n) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
    (ha : ‖(q.1 : ℂ)‖ < 1) (hb : ‖(q.2 : ℂ)‖ = 1) :
    φ (Trace.handle (attachingMap T) i q) ∈ TopManifold.boundary 4 X := by
  let inc : ball (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    Prod.map (inclusion ball_subset_closedBall) id
  have hinc : IsOpenEmbedding inc :=
    ((IsOpenEmbedding.inclusion ball_subset_closedBall
      (isOpen_ball.preimage continuous_subtype_val)).prodMap IsOpenEmbedding.id)
  have hopen : IsOpenEmbedding fun p : ball (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      Trace.handle (attachingMap T) i (inc p) := by
    refine .of_continuous_injective_isOpenMap
      ((Trace.continuous_handle (attachingMap T) i).comp hinc.continuous)
      (fun p p' h =>
        hinc.injective (Trace.handle_injective (attachingMap T) (attachingMap_injective T) h).2)
      fun U hU => ?_
    have hU' : IsOpen (inc '' U) := hinc.isOpenMap U hU
    rw [← (Trace.isQuotientMap_mk (attachingMap T)).isOpen_preimage]
    have he : Trace.mk (attachingMap T) ⁻¹'
          ((fun p => Trace.handle (attachingMap T) i (inc p)) '' U) =
        Sum.inr '' ({i} ×ˢ (inc '' U)) := by
      ext z
      constructor
      · rintro ⟨p, hp, hpz⟩
        rcases z with r | ⟨j, r⟩
        · obtain ⟨h1, -⟩ := (Trace.ball_eq_handle_iff_exists (attachingMap T)).1 hpz.symm
          exact absurd h1 (ne_of_lt (mem_ball_zero_iff.1 p.1.2))
        · exact ⟨(j, r), ⟨Set.mem_singleton_iff.2
            ((Trace.handle_injective (attachingMap T) (attachingMap_injective T) hpz).1).symm,
            p, hp, (Trace.handle_injective (attachingMap T) (attachingMap_injective T) hpz).2⟩, rfl⟩
      · rintro ⟨⟨j, r⟩, ⟨hj, p, hp, hpr⟩, rfl⟩
        exact ⟨p, hp, by
          rw [show j = i from hj]
          exact congrArg (Trace.handle (attachingMap T) i) hpr⟩
    rw [he]
    exact isOpenMap_inr _ ((isOpen_discrete _).prod hU')
  have hqe : inc (⟨q.1, mem_ball_zero_iff.2 ha⟩, q.2) = q := rfl
  rw [← hqe]
  refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (φ.isOpenEmbedding.comp hopen) _).2 ?_
  have h1 : ∃ χ : OpenPartialHomeomorph (ball (0 : ℂ) 1) R2,
      (⟨q.1, mem_ball_zero_iff.2 ha⟩ : ball (0 : ℂ) 1) ∈ χ.source :=
    ⟨(isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  have h := TopManifold.mem_boundary_prod_iff' (k := 2) (m := 2) h1
    (Manifold3.exists_complexClosedBall_chart q.2)
  rw [TopManifold.boundary_complexClosedBall] at h
  exact h.2 hb

/-- The surgered sphere goes into the closure of the boundary of the target. -/
theorem image_surgeredSphere_subset_closure_boundary :
    φ '' Trace.surgeredSphere (attachingMap T) ⊆ closure (TopManifold.boundary 4 X) := by
  have hball : ∀ x : sphere (0 : R4) 1, x ∉ T.openTube →
      φ (Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∈
        closure (TopManifold.boundary 4 X) := by
    intro x hx
    by_cases h : x ∈ T.closedTube
    · obtain ⟨i, ⟨s, b⟩, ⟨-, hb⟩, rfl⟩ := mem_iUnion.1 h
      have hb1 : ‖b‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 hb) (not_lt.1 fun hlt => hx ?_)
        exact mem_iUnion.2 ⟨i, (s, b), ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩
      have hc : Continuous fun r : ℝ => φ (Trace.ball (attachingMap T)
          ⟨T i (s, (r : ℂ) * b), sphere_subset_closedBall (T i (s, (r : ℂ) * b)).2⟩) :=
        φ.continuous.comp ((Trace.continuous_ball (attachingMap T)).comp (Continuous.subtype_mk
          (continuous_subtype_val.comp ((T.contMDiff i).continuous.comp
            (continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)))) _))
      have hlim := hc.continuousWithinAt (s := Ioi 1) (x := 1)
      have hmem := hlim.mem_closure_image (by rw [closure_Ioi]; exact self_mem_Ici)
      simp only [Complex.ofReal_one, one_mul] at hmem
      refine closure_mono ?_ hmem
      rintro _ ⟨r, hr, rfl⟩
      refine map_ball_mem_boundary_of_notMem_closedTube T φ _ fun hmem => ?_
      obtain ⟨j, ⟨s', b'⟩, ⟨-, hb'⟩, he⟩ := mem_iUnion.1 hmem
      obtain ⟨-, hbb, -⟩ := T.injective he
      have hn := mem_closedBall_zero_iff.1 hb'
      rw [hbb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt hr)),
        hb1, mul_one] at hn
      exact absurd hn (not_le.2 hr)
    · exact subset_closure (map_ball_mem_boundary_of_notMem_closedTube T φ x h)
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with ⟨x, hx, rfl⟩ | hz
  · refine hball x ?_
    rw [exterior_attachingMap T] at hx
    exact hx
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hz
    by_cases ha : ‖(q.1 : ℂ)‖ = 1
    · rw [← (Trace.ball_eq_handle_iff_exists (attachingMap T)
        (x := ⟨attachingMap T i (⟨q.1, mem_sphere_zero_iff_norm.2 ha⟩,
        q.2), sphere_subset_closedBall (attachingMap T i _).2⟩)).2 ⟨ha, rfl⟩]
      refine hball _ fun hmem => ?_
      obtain ⟨j, ⟨s', b'⟩, ⟨-, hb'⟩, he⟩ := mem_iUnion.1 hmem
      obtain ⟨-, hbb, -⟩ := T.injective he
      rw [mem_ball_zero_iff, hbb] at hb'
      exact absurd hb' (not_lt.2 (le_of_eq hq.symm))
    · exact subset_closure (map_handle_mem_boundary T φ i q
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.1.2) ha) hq)

end Kirby

end
