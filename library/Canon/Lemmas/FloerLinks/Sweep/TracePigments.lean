/-
The pigments at the two ends of the trace of a segment.
-/
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Traces carry pigments

If an isotopy of the plane carries a segment of the bottom web of its trace foam into a segment of
the top web, the facets over the two segments are one: a path over a point of the segment meets
neither vertices nor bindings.  So every colouring puts the same pigments on both.

* `FloerLinks.Sweep.facet_bottomSide_eq_topSide_of_infinite`,
  `FloerLinks.Sweep.facet_bottomSide_eq_topSide_of_trace`: the facets.
* `FloerLinks.Sweep.bottomPigments_eq_topPigments_of_trace`: the pigments.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set FloerLinks.Trace

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {W : FoamBetween Γ Γ'} {ψ : PlaneIsotopy}

/-- A point of a side lies in the hull of its triangle. -/
theorem mem_hull_of_mem_segment {T : ℕ} (V : Fin T → Fin 3 → Trace.Space) (s : Fin T × Fin 3)
    {x : Trace.Space}
    (hx : x ∈ segment ℝ (tail V s) (head V s)) : x ∈ convexHull ℝ (range (V s.1)) :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self _))
    (subset_convexHull ℝ _ (mem_range_self _)) hx

/-- **The facets at the two ends of the trace are one** if infinitely many points of the one
segment are carried into the other. -/
theorem facet_bottomSide_eq_topSide_of_infinite (hW : IsTraceFoam ψ W) {e : Fin Γ.numEdges}
    {e₁ : Fin Γ'.numEdges} (hinf : {p ∈ segment ℝ (Γ.tail e) (Γ.head e) |
      ψ.toFun 1 p ∈ segment ℝ (Γ'.tail e₁) (Γ'.head e₁)}.Infinite) :
    W.toFoam.facet (W.bottomSide e).1 = W.toFoam.facet (W.topSide e₁).1 := by
  classical
  have hP := polyhedron_of_isTraceFoam ψ hW
  have h := IsSpatial.of_isEmbedded W.embedded
  let bad : Finset (ℝ × ℝ) :=
    (points W.vertex).image (fun v => (ψ.toFun v.2).symm v.1) ∪ Γ.points
  obtain ⟨p, ⟨hp, hmap⟩, hbad⟩ := hinf.exists_notMem_finset bad
  rw [Finset.mem_union, not_or] at hbad
  have hpΓ : p ∈ webSupport Γ := mem_iUnion.2 ⟨e, hp⟩
  let path : ℝ → Trace.Space := fun s => tracePoint ψ (p, s)
  have hpath : Continuous path := (continuous_tracePoint ψ).comp (by fun_prop)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t, path s ∈ convexHull ℝ (range (W.vertex t)) := fun s hs =>
    mem_iUnion.1 (show path s ∈ polyhedron W.vertex by rw [hP]; exact ⟨(p, s), ⟨hpΓ, hs⟩, rfl⟩)
  have hgood : ∀ s, path s ∉ points W.vertex ∧ ¬ IsBindingPoint W.vertex (path s) := fun s =>
    ⟨fun hm => hbad.1 (Finset.mem_image.2 ⟨_, hm, (ψ.toFun s).symm_apply_apply p⟩),
      fun hb => hbad.2 (mem_points_of_isBindingPoint hP hpΓ hb)⟩
  let cover : (Facet W.vertex → Prop) → Set ℝ := fun P => {s | ∃ t, P (W.toFoam.facet t) ∧
    path s ∈ convexHull ℝ (range (W.vertex t))}
  have hcl : ∀ P, IsClosed (cover P) := fun P => by
    have : cover P = ⋃ t ∈ {t | P (W.toFoam.facet t)},
        path ⁻¹' convexHull ℝ (range (W.vertex t)) := by
      ext s
      simp [cover]
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun t _ =>
      (isClosed_hull (V := W.vertex) t).preimage hpath
  have h0 : path 0 ∈ convexHull ℝ (range (W.vertex (W.bottomSide e).1)) := by
    refine mem_hull_of_mem_segment _ _ ?_
    rw [(W.bottomSide_spec e).1, (W.bottomSide_spec e).2.1, segment_symm,
      show path 0 = (p, 0) from Prod.ext (ψ.2.2 p) rfl, ← Prod.image_mk_segment_left]
    exact mem_image_of_mem _ hp
  have h1 : path 1 ∈ convexHull ℝ (range (W.vertex (W.topSide e₁).1)) := by
    refine mem_hull_of_mem_segment _ _ ?_
    rw [(W.topSide_spec e₁).1, (W.topSide_spec e₁).2.1,
      show path 1 = (ψ.toFun 1 p, 1) from rfl, ← Prod.image_mk_segment_left]
    exact mem_image_of_mem _ hmap
  set F := W.toFoam.facet (W.bottomSide e).1
  by_contra hne
  obtain ⟨s, -, ⟨a, ha, has⟩, b, hb, hbs⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc
    (cover (· = F)) (cover (· ≠ F)) (hcl (· = F)) (hcl (· ≠ F))
    (fun s hs => by
      obtain ⟨t, ht⟩ := hmem s hs
      exact (em (W.toFoam.facet t = F)).imp (fun e => ⟨t, e, ht⟩) fun e => ⟨t, e, ht⟩)
    ⟨0, ⟨le_rfl, zero_le_one⟩, _, rfl, h0⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, _, fun e' => hne e'.symm, h1⟩
  exact hb ((facet_eq_at h (hgood s).1 (hgood s).2 hbs has).trans ha)

/-- **The facets at the two ends of the trace of a segment are one.** -/
theorem facet_bottomSide_eq_topSide_of_trace (hW : IsTraceFoam ψ W) {e : Fin Γ.numEdges}
    {e₁ : Fin Γ'.numEdges}
    (hmap : ψ.toFun 1 '' segment ℝ (Γ.tail e) (Γ.head e) ⊆
      segment ℝ (Γ'.tail e₁) (Γ'.head e₁)) :
    W.toFoam.facet (W.bottomSide e).1 = W.toFoam.facet (W.topSide e₁).1 := by
  refine facet_bottomSide_eq_topSide_of_infinite hW (Infinite.mono (s := segment ℝ _ _)
    (fun p hp => ⟨hp, hmap (mem_image_of_mem _ hp)⟩) ?_)
  rw [segment_eq_image_lineMap]
  exact (Icc_infinite zero_lt_one).image
    ((AffineMap.lineMap_injective ℝ (Γ.tail_ne_head e)).injOn)

/-- **The pigments at the two ends of the trace of a segment are the same.** -/
theorem bottomPigments_eq_topPigments_of_trace (hW : IsTraceFoam ψ W) {e : Fin Γ.numEdges}
    {e₁ : Fin Γ'.numEdges}
    (hmap : ψ.toFun 1 '' segment ℝ (Γ.tail e) (Γ.head e) ⊆
      segment ℝ (Γ'.tail e₁) (Γ'.head e₁)) (y : Colouring N W.toFoam) :
    W.bottomPigments y e = W.topPigments y e₁ :=
  congrArg y.1 (facet_bottomSide_eq_topSide_of_trace hW hmap)

end FloerLinks.Sweep
