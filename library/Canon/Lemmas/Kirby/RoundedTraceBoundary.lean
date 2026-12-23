/-
The boundary of the rounded trace, and an invariant of manifolds homeomorphic to it.
-/
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Kirby.TraceBoundaryPoints
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.TopManifold.Boundary

/-!
# The boundary of the rounded trace of a link

The open ball and the parts `‖a‖ < 5/4`, `‖b‖ < 1` of the handle coordinates go to interior
points of the rounded trace, so its boundary lies in the image of the surgered sphere.  If the
trace of a second tube is homeomorphic to it, the two surgered spheres are therefore homeomorphic,
and the two linking matrices, with the parallels as framings, are both singular or both not.

## Main results

* `Kirby.boundary_roundedGluing_subset`: the boundary lies in the image of the surgered sphere.
* `Kirby.det_linkingMatrix_eq_zero_iff_of_homeomorph_rounded`: the comparison of two tubes.
-/

open Set Metric Filter Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

open HandleRounding

variable {n : ℕ} [NeZero n] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

/-- The open ball goes to interior points. -/
theorem isInteriorPoint_roundedBall {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    (𝓡∂ 4).IsInteriorPoint (roundedBall T p) := by
  refine Manifold.isInteriorPoint_of_chart (D := Metric.ball 0 1) rfl isOpen_ball
    ((continuousOn_roundedBall T).mono ball_subset_closedBall) (fun u hu v hv h => ?_)
    (fun U hU hUo => ?_) (mem_ball_zero_iff.2 hp)
  · exact Subtype.mk.inj (Trace.ball_injective (attachingMap T) (injective_roundedTraceMap T
      (show roundedTraceMap T (Trace.ball _ ⟨u, ball_subset_closedBall hu⟩) =
        roundedTraceMap T (Trace.ball _ ⟨v, ball_subset_closedBall hv⟩) from h)))
  have he : roundedBall T '' U = roundedTraceHomeomorph T ''
      (Trace.ball (attachingMap T) '' (Subtype.val ⁻¹' U)) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, ball_subset_closedBall (hU hu)⟩, hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [he, Homeomorph.isOpen_image, ← (Trace.isQuotientMap_mk (attachingMap T)).isOpen_preimage]
  refine isOpen_sum_iff.2 ⟨?_, ?_⟩
  · convert hUo.preimage continuous_subtype_val using 1
    ext u
    exact ⟨fun ⟨v, hv, e⟩ => Trace.ball_injective (attachingMap T) e ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨i, q⟩ ⟨v, hv, e⟩
    obtain ⟨ha, hp⟩ := (Trace.ball_eq_handle_iff_exists (attachingMap T)).1 e
    have h1 := mem_ball_zero_iff.1 (hU hv)
    rw [hp, norm_eq_of_mem_sphere] at h1
    exact lt_irrefl _ h1

/-- The open handle, continued across the attaching region, goes to interior points. -/
theorem isInteriorPoint_roundedHandle (i : Fin n) {q : ℂ × ℂ} (h1 : ‖q.1‖ < 5 / 4)
    (h2 : ‖q.2‖ < 1) : (𝓡∂ 4).IsInteriorPoint (roundedHandle T i q) := by
  set O : Set (ℂ × ℂ) := {q | ‖q.1‖ < 5 / 4 ∧ ‖q.2‖ < 1} with hO
  have hOo : IsOpen O :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hmem : ∀ x ∈ O, roundCorner x ∈ region := fun x hx =>
    (roundCorner_mem_region_iff x).2 ⟨hx.1, Or.inr hx.2.le⟩
  refine Manifold.isInteriorPoint_of_chart (F := ℂ × ℂ) (D := O)
    (by simp [Complex.finrank_real_complex]) hOo ?_
    (fun u hu v hv h => (roundedHandle_inj T (hmem u hu) (hmem v hv) h).2)
    (fun U hU hUo => ?_) ⟨h1, h2⟩
  · refine (roundedGluing T).continuous_inl.comp_continuousOn (continuousOn_const.prodMk ?_)
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact continuous_roundCorner.continuousOn.congr fun x hx => val_toRegion (hmem x hx)
  have hV : IsOpen (roundCorner '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hUo continuous_roundCorner.continuousOn
      injective_roundCorner.injOn
  have he : roundedHandle T i '' U = (roundedGluing T).inl ''
      (({i} : Set (Fin n)) ×ˢ (Subtype.val ⁻¹' (roundCorner '' U))) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨(i, toRegion (roundCorner u)), ⟨rfl, u, hu, (val_toRegion (hmem u (hU hu))).symm⟩,
        rfl⟩
    · rintro _ ⟨⟨j, r⟩, ⟨hj, u, hu, hur⟩, rfl⟩
      refine ⟨u, hu, congrArg (roundedGluing T).inl (Prod.ext (Eq.symm hj) (Subtype.ext ?_))⟩
      exact (val_toRegion (hmem u (hU hu))).trans hur
  rw [he]
  exact (roundedGluing T).isOpenEmbedding_inl.isOpenMap _
    ((isOpen_discrete _).prod (hV.preimage continuous_subtype_val))

/-- The boundary of the rounded trace lies in the image of the surgered sphere. -/
theorem boundary_roundedGluing_subset :
    TopManifold.boundary 4 (roundedGluing T).Space ⊆
      roundedTraceHomeomorph T '' Trace.surgeredSphere (attachingMap T) := by
  rw [TopManifold.boundary_eq_modelBoundary]
  intro x hx
  obtain ⟨z, rfl⟩ := (roundedTraceHomeomorph T).surjective x
  rw [← ModelWithCorners.compl_interior] at hx
  by_contra h
  refine hx ?_
  rcases Trace.exists_ball_or_handle (attachingMap T) z with ⟨⟨p, hp⟩, rfl⟩ | ⟨i, r, rfl⟩
  · show (𝓡∂ 4).IsInteriorPoint (roundedBall T p)
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with hlt | heq
    · exact isInteriorPoint_roundedBall T hlt
    · obtain ⟨i, a, b, hb, hx⟩ : ∃ i a b, ‖((b : closedBall (0 : ℂ) 1) : ℂ)‖ < 1 ∧
          attachingMap T i (a, b) =
            (⟨p, mem_sphere_zero_iff_norm.2 heq⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
        by_contra hn
        push Not at hn
        exact h ⟨_, Or.inl ⟨⟨p, mem_sphere_zero_iff_norm.2 heq⟩, hn, rfl⟩, rfl⟩
      rw [show p = (attachingMap T i (a, b) : EuclideanSpace ℝ (Fin 4)) from
        (congrArg Subtype.val hx).symm, roundedBall_attach]
      exact isInteriorPoint_roundedHandle T i
        (show ‖(a : ℂ)‖ < 5 / 4 by rw [a.norm_coe]; norm_num) hb
  · show (𝓡∂ 4).IsInteriorPoint (roundedHandle T i ((r.1 : ℂ), (r.2 : ℂ)))
    rcases (mem_closedBall_zero_iff.1 r.2.2).lt_or_eq with hlt | heq
    · exact isInteriorPoint_roundedHandle T i
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 r.1.2) (by norm_num)) hlt
    · exact (h ⟨_, Or.inr (mem_iUnion.2 ⟨i, r, heq, rfl⟩), rfl⟩).elim

/-- If the trace of a second tube is homeomorphic to the rounded trace, the linking matrices,
with the linking numbers of the parallels as framings, are both singular or both not. -/
theorem det_linkingMatrix_eq_zero_iff_of_homeomorph_rounded {m : ℕ}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T' : Knot.Tube K')
    (φ : Trace (attachingMap T') ≃ₜ (roundedGluing T).Space) :
    (K'.linkingMatrix fun i => (T'.corePair i).sphereLinkingNumber 0 1).det = 0 ↔
      (K.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).det = 0 := by
  let ψ : Trace (attachingMap T') ≃ₜ Trace (attachingMap T) :=
    φ.trans (roundedTraceHomeomorph T).symm
  have := Trace.compactSpace_boundary_attachingMap T
  have hclosed : IsClosed (roundedTraceHomeomorph T '' Trace.surgeredSphere (attachingMap T)) := by
    have := t2Space_roundedGluing T
    exact ((isCompact_iff_compactSpace.2 inferInstance).image
      (roundedTraceHomeomorph T).continuous).isClosed
  have hψ : MapsTo ψ (Trace.surgeredSphere (attachingMap T'))
      (Trace.surgeredSphere (attachingMap T)) := fun z hz => by
    obtain ⟨w, hw, he⟩ := closure_minimal (boundary_roundedGluing_subset T) hclosed
      (image_surgeredSphere_subset_closure_boundary T' φ ⟨z, hz, rfl⟩)
    show (roundedTraceHomeomorph T).symm (φ z) ∈ _
    rwa [← he, Homeomorph.symm_apply_apply]
  obtain ⟨e⟩ := Trace.nonempty_homeomorph_surgeredSphere_of_mapsTo T' T ψ hψ
  obtain ⟨M, _, _, _, o, -, h⟩ := exists_isSurgery_of_intFramedLink
    (⟨K', fun i => (T'.corePair i).sphereLinkingNumber 0 1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
  obtain ⟨M', _, _, _, o', -, h'⟩ := exists_isSurgery_of_intFramedLink
    (⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
  obtain ⟨-, S, hS, f, -⟩ := id h
  obtain ⟨-, S', hS', f', -⟩ := id h'
  obtain ⟨g⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq S T' hS
  obtain ⟨g'⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq S' T hS'
  let F₁ := g.trans e
  let F₂ := F₁.trans g'.symm
  let F₃ := F₂.trans f'.symm
  let F := f.trans F₃
  have key := IsSurgery.det_linkingMatrix_eq_zero_iff h h' F
  exact key

end Kirby

end
