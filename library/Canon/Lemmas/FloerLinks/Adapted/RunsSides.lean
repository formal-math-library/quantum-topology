/-
The segments of a drawing on the two sides of a rim run along the link there.
-/
import Canon.Lemmas.FloerLinks.Adapted.Glue

/-!
# The two sides of a drawing

If the chart of a drawing takes a round disc to one whose rim the link crosses transversally and
each segment is on one side of the rim, the segments in the disc run along the part of the link
over the one disc and the others along the rest.

## Main results

* `FloerLinks.Adapted.exists_runsAlong_inDisc`, `exists_runsAlong_not_inDisc`: the two parts.
* `FloerLinks.Adapted.touchesRimAtEnds_of_draws`: the rim is reached only on leaving the disc.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o c : ℝ × ℝ} {ρ r : ℝ} {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- Two consecutive segments on the same side do not meet on the rim, where a segment has only its
ends. -/
theorem end_of_side (hD : Draws D L h) (hL : CrossesRim L c r)
    {S : Fin D.numEdges → Prop} {σ : ℝ} (hσ : σ ≠ 0)
    (hside : ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ σ * discFun c r (h (lineMap (D.tail e) (D.head e) s))) :
    ∀ e, S e → ∀ s ∈ Icc (0 : ℝ) 1, discFun c r (h (lineMap (D.tail e) (D.head e) s)) = 0 →
      ∃ e', ¬S e' ∧ (D.tail e' = D.head e ∧ s = 1 ∨ D.head e' = D.tail e ∧ s = 0) := by
  intro e he s hs h0
  obtain ⟨comp, u, hrun⟩ := exists_runsAlong_of_draws (R := ∅) (S := S) hD
    fun i θ hm => absurd hm (notMem_empty _)
  rcases hrun.end_of_rim hL hside hσ he hs h0 with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · obtain ⟨q, hq⟩ := (D.existsUnique_next e).exists
    refine ⟨q, fun hq' => ?_, .inl ⟨hq, rfl⟩⟩
    rcases hrun.end_of_rim hL hside hσ hq' ⟨le_rfl, zero_le_one⟩ (by
      rw [AffineMap.lineMap_apply_zero, hq]
      rwa [AffineMap.lineMap_apply_one] at h0) with ⟨h2, -⟩ | ⟨-, h2⟩
    · norm_num at h2
    · rw [deriv_rimFun_congr (hrun.2.1 e q he hq' hq)] at h2
      exact lt_asymm hd h2
  · obtain ⟨p, hp⟩ := (D.existsUnique_prev e).exists
    refine ⟨p, fun hp' => ?_, .inr ⟨hp, rfl⟩⟩
    rcases hrun.end_of_rim hL hside hσ hp' ⟨zero_le_one, le_rfl⟩ (by
      rw [AffineMap.lineMap_apply_one, hp]
      rwa [AffineMap.lineMap_apply_zero] at h0) with ⟨-, h2⟩ | ⟨h2, -⟩
    · rw [← deriv_rimFun_congr (hrun.2.1 p e hp' he hp.symm)] at h2
      exact lt_asymm hd h2
    · norm_num at h2

variable (hD : Draws D L h) (hL : CrossesRim L c r)
  (himg : h '' roundDisc o ρ = roundDisc c r)
include hD hL himg

/-- The segments in the disc run along the link over the disc. -/
theorem exists_runsAlong_inDisc (hseg : ∀ e, InDisc D (roundDisc o ρ) e ∨
    segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o ρ) = ∅) :
    ∃ comp u, RunsAlong D (InDisc D (roundDisc o ρ)) L h (roundDisc c r) comp u := by
  have hr := hL.radius_pos.ne'
  refine exists_runsAlong_of_draws hD fun i θ hmem e s hs he hout => ?_
  have hni : lineMap (D.tail e) (D.head e) s ∉ interior (roundDisc o ρ) := fun hx =>
    eq_empty_iff_forall_notMem.1 ((hseg e).resolve_left hout) _
      ⟨segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs, hx⟩
  rw [he, ← himg, h.injective.mem_set_image] at hmem
  obtain ⟨e', he', h'⟩ := end_of_side hD hL (S := fun e => ¬InDisc D (roundDisc o ρ) e)
    one_ne_zero (fun f hf v hv => by
      rw [one_mul]
      exact (discFun_map hr himg _).2 fun hx =>
        eq_empty_iff_forall_notMem.1 ((hseg f).resolve_left hf) _
          ⟨segment_eq_image_lineMap ℝ (D.tail f) (D.head f) ▸ mem_image_of_mem _ hv, hx⟩)
    e hout s hs (discFun_map_eq_zero hr himg hmem hni)
  exact ⟨e', not_not.1 he', h'⟩

/-- The other segments run along the link outside the interior of the disc. -/
theorem exists_runsAlong_not_inDisc :
    ∃ comp u, RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L h
      (interior (roundDisc c r))ᶜ comp u := by
  have hr := hL.radius_pos.ne'
  refine exists_runsAlong_of_draws hD fun i θ hmem e s hs he hin => ?_
  have hin' : InDisc D (roundDisc o ρ) e := not_not.1 hin
  have hsub : ∀ f, InDisc D (roundDisc o ρ) f → ∀ v ∈ Icc (0 : ℝ) 1,
      lineMap (D.tail f) (D.head f) v ∈ roundDisc o ρ := fun f hf v hv =>
    (strictConvex_roundDisc o ρ).convex.segment_subset hf.1 hf.2
      (segment_eq_image_lineMap ℝ (D.tail f) (D.head f) ▸ mem_image_of_mem _ hv)
  rw [he, mem_compl_iff, ← himg, ← h.image_interior, h.injective.mem_set_image] at hmem
  exact end_of_side hD hL (S := InDisc D (roundDisc o ρ)) (σ := -1) (by norm_num)
    (fun f hf v hv => by linarith [(discFun_map hr himg _).1 (hsub f hf v hv)])
    e hin' s hs (discFun_map_eq_zero hr himg (hsub e hin' s hs) hmem)

/-- A drawing reaches a transversal rim only where it leaves the disc. -/
theorem touchesRimAtEnds_of_draws : TouchesRimAtEnds D (roundDisc o ρ) := by
  have hr := hL.radius_pos.ne'
  intro e he
  have key := end_of_side hD hL (S := InDisc D (roundDisc o ρ)) (σ := -1) (by norm_num)
    (fun f hf v hv => by
      linarith [(discFun_map hr himg _).1 ((strictConvex_roundDisc o ρ).convex.segment_subset
        hf.1 hf.2 (segment_eq_image_lineMap ℝ (D.tail f) (D.head f) ▸ mem_image_of_mem _ hv))])
    e he
  refine ⟨(em _).imp id fun hx => ?_, (em _).imp id fun hx => ?_⟩
  · obtain ⟨e', he', ⟨-, h'⟩ | ⟨h', -⟩⟩ := key 0 ⟨le_rfl, zero_le_one⟩ (by
      rw [AffineMap.lineMap_apply_zero]
      exact discFun_map_eq_zero hr himg he.1 hx)
    · norm_num at h'
    · exact ⟨e', he', h'⟩
  · obtain ⟨e', he', ⟨h', -⟩ | ⟨-, h'⟩⟩ := key 1 ⟨zero_le_one, le_rfl⟩ (by
      rw [AffineMap.lineMap_apply_one]
      exact discFun_map_eq_zero hr himg he.2 hx)
    · exact ⟨e', he', h'⟩
    · norm_num at h'

end FloerLinks.Adapted

end
