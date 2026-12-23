/-
A drawing glued from the outside of one drawing and the inside of another.
-/
import Canon.Lemmas.FloerLinks.Adapted.GluedChart
import Canon.Lemmas.FloerLinks.Adapted.RimSides
import Canon.Lemmas.FloerLinks.Adapted.Seam

/-!
# Gluing drawings along a rim

Let a link cross the rim of a round disc transversally.  Segments that run along its part outside
and segments that run along its part in the disc, placed by charts that agree on the rim, make a
drawing of the link, placed by the glued chart.

## Main results

* `FloerLinks.Adapted.exists_glued`: the glued drawing.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o c : ℝ × ℝ} {ρ r : ℝ}

/-- A homeomorphism that takes one round disc onto another respects the sides of their rims. -/
theorem discFun_map {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hr : r ≠ 0)
    (himg : h '' roundDisc o ρ = roundDisc c r) (x : ℝ × ℝ) :
    (x ∈ roundDisc o ρ → discFun c r (h x) ≤ 0) ∧
      (x ∉ interior (roundDisc o ρ) → 0 ≤ discFun c r (h x)) := by
  refine ⟨fun hx => mem_roundDisc_iff_discFun.1 (himg ▸ mem_image_of_mem _ hx), fun hx => ?_⟩
  refine not_lt.1 fun hlt => hx ?_
  rw [← mem_interior_iff_discFun hr, ← himg, ← h.image_interior] at hlt
  exact h.injective.mem_set_image.1 hlt

/-- On the rim it takes the value zero. -/
theorem discFun_map_eq_zero {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hr : r ≠ 0)
    (himg : h '' roundDisc o ρ = roundDisc c r) {x : ℝ × ℝ} (hx : x ∈ roundDisc o ρ)
    (hx' : x ∉ interior (roundDisc o ρ)) : discFun c r (h x) = 0 :=
  ((discFun_map hr himg x).1 hx).antisymm ((discFun_map hr himg x).2 hx')

/-- **Gluing drawings.**  Segments along the part of a link outside a round disc and segments along
its part in it, on charts that agree on the rim, make a drawing. -/
theorem exists_glued {D E : DrawnDiagram} {m k : ℕ} {ι : Fin k → Fin E.numCrossings}
    {H g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hρ : 0 < ρ) (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' roundDisc o ρ = roundDisc c r) (hgU : g '' roundDisc o ρ = roundDisc c r)
    (heq : EqOn g H (frontier (roundDisc o ρ))) (hfit : FitsDisc D (roundDisc o ρ) m)
    (hseg : ∀ f, InDisc E (roundDisc o ρ) f ∨
      segment ℝ (E.tail f) (E.head f) ∩ interior (roundDisc o ρ) = ∅)
    (hι : Function.Injective ι)
    (hin : ∀ j, corners E (ι j) ⊆ roundDisc o ρ)
    (hcov : ∀ x, InDisc E (roundDisc o ρ) (E.overEdge x) ∨
      InDisc E (roundDisc o ρ) (E.underEdge x) → x ∈ range ι)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) (hL : CrossesRim L c r)
    {co : Fin D.numEdges → Fin n} {uo : Fin D.numEdges → ℝ → ℝ}
    (hout : RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H
      (interior (roundDisc c r))ᶜ co uo)
    {ci : Fin E.numEdges → Fin n} {ui : Fin E.numEdges → ℝ → ℝ}
    (hinn : RunsAlong E (InDisc E (roundDisc o ρ)) L g (roundDisc c r) ci ui) :
    ∃ (S : Seam D E (roundDisc o ρ) m ι) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws S.glue L h ∧
      EqOn h H (interior (roundDisc o ρ))ᶜ ∧ EqOn h g (roundDisc o ρ) ∧
      h '' roundDisc o ρ = roundDisc c r := by
  classical
  set U := roundDisc o ρ with hUdef
  have hr := hL.radius_pos.ne'
  have hsc : StrictConvex ℝ U := strictConvex_roundDisc o ρ
  have hmem : ∀ a b : ℝ × ℝ, ∀ s ∈ Icc (0 : ℝ) 1, lineMap a b s ∈ segment ℝ a b :=
    fun a b s hs => segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hs
  have hrim : ∀ x ∈ U, x ∉ interior U →
      g x = H x ∧ g x ∈ frontier (roundDisc c r) := fun x hx hx' => by
    refine ⟨heq ?_, (mem_frontier_iff_discFun hr).2 (discFun_map_eq_zero hr hgU hx hx')⟩
    rw [(isCompact_roundDisc o ρ).isClosed.frontier_eq]
    exact ⟨hx, hx'⟩
  have hso : ∀ e, ¬InDisc D U e → ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ (1 : ℝ) * discFun c r (H (lineMap (D.tail e) (D.head e) s)) := fun e he s hs => by
    rw [one_mul]
    exact (discFun_map hr hHU _).2 (notMem_interior_of_not_inDisc hfit he (hmem _ _ s hs))
  have hsi : ∀ f, InDisc E U f → ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ -1 * discFun c r (g (lineMap (E.tail f) (E.head f) s)) := fun f hf s hs => by
    linarith [(discFun_map hr hgU _).1 (hsc.convex.segment_subset hf.1 hf.2 (hmem _ _ s hs))]
  have hpo : ∀ e, ¬InDisc D U e → planeProj (L (co e) (uo e 0)) = H (D.tail e) ∧
      planeProj (L (co e) (uo e 1)) = H (D.head e) := fun e he => by
    refine ⟨?_, ?_⟩ <;> rw [(hout.1 e he).2.2 _ (by simp)] <;> simp
  have hpi : ∀ f, InDisc E U f → planeProj (L (ci f) (ui f 0)) = g (E.tail f) ∧
      planeProj (L (ci f) (ui f 1)) = g (E.head f) := fun f hf => by
    refine ⟨?_, ?_⟩ <;> rw [(hinn.1 f hf).2.2 _ (by simp)] <;> simp
  -- the direction of the link at an end on the rim
  have hdo : ∀ e, ¬InDisc D U e → ∀ x ∈ U, (D.head e = x →
      rimFun L c r (co e) (uo e 1) = 0 ∧ deriv (rimFun L c r (co e)) (uo e 1) < 0) ∧
      (D.tail e = x →
      rimFun L c r (co e) (uo e 0) = 0 ∧ 0 < deriv (rimFun L c r (co e)) (uo e 0)) := by
    intro e he x hx
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · have h0 := discFun_map_eq_zero hr hHU hx
        (notMem_interior_of_not_inDisc hfit he (right_mem_segment ℝ _ _))
      refine ⟨(congrArg (discFun c r) (hpo e he).2).trans h0, ?_⟩
      rcases hout.end_of_rim hL hso one_ne_zero he ⟨zero_le_one, le_rfl⟩
        (by rwa [AffineMap.lineMap_apply_one]) with ⟨-, h⟩ | ⟨h, -⟩
      · simpa using h
      · norm_num at h
    · have h0 := discFun_map_eq_zero hr hHU hx
        (notMem_interior_of_not_inDisc hfit he (left_mem_segment ℝ _ _))
      refine ⟨(congrArg (discFun c r) (hpo e he).1).trans h0, ?_⟩
      rcases hout.end_of_rim hL hso one_ne_zero he ⟨le_rfl, zero_le_one⟩
        (by rwa [AffineMap.lineMap_apply_zero]) with ⟨h, -⟩ | ⟨-, h⟩
      · norm_num at h
      · simpa using h
  have hdi : ∀ f, InDisc E U f → (E.head f ∉ interior U →
      rimFun L c r (ci f) (ui f 1) = 0 ∧ 0 < deriv (rimFun L c r (ci f)) (ui f 1)) ∧
      (E.tail f ∉ interior U →
      rimFun L c r (ci f) (ui f 0) = 0 ∧ deriv (rimFun L c r (ci f)) (ui f 0) < 0) := by
    intro f hf
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h0 := discFun_map_eq_zero hr hgU hf.2 hx
      refine ⟨(congrArg (discFun c r) (hpi f hf).2).trans h0, ?_⟩
      rcases hinn.end_of_rim hL hsi (by norm_num) hf ⟨zero_le_one, le_rfl⟩
        (by rwa [AffineMap.lineMap_apply_one]) with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · norm_num at h
    · have h0 := discFun_map_eq_zero hr hgU hf.1 hx
      refine ⟨(congrArg (discFun c r) (hpi f hf).1).trans h0, ?_⟩
      rcases hinn.end_of_rim hL hsi (by norm_num) hf ⟨le_rfl, zero_le_one⟩
        (by rwa [AffineMap.lineMap_apply_zero]) with ⟨h, -⟩ | ⟨-, h⟩
      · norm_num at h
      · linarith
  have S : Seam D E U m ι := by
    refine ⟨hsc, hfit, hseg, hι, hin, hcov, fun e he x hx hxU => ?_, fun e he hx => ?_,
      fun e he hx => ?_, fun f hf hx => ?_, fun f hf hx => ?_⟩
    · exact hout.mem_ends_of_rim hL hso one_ne_zero he hx
        (discFun_map_eq_zero hr hHU hxU (notMem_interior_of_not_inDisc hfit he hx))
    · have hxi := notMem_interior_of_not_inDisc hfit he (right_mem_segment ℝ _ _)
      obtain ⟨h0, hd⟩ := (hdo e he _ hx).1 rfl
      obtain ⟨f, hf, -, hfe⟩ := hinn.exists_tail_of_rim hL hsi (by norm_num)
        (i := co e) (θ := uo e 1) (mem_roundDisc_iff_discFun.2 h0.le) h0 (by linarith)
      refine ⟨⟨f, hf, g.injective (hfe.trans ((hpo e he).2.trans (hrim _ hx hxi).1.symm))⟩,
        fun e' he' h => ?_⟩
      have hd' := ((hdo e' he' _ hx).2 h).2
      rw [deriv_rimFun_congr (hout.2.1 e e' he he' h)] at hd'
      exact lt_asymm hd hd'
    · have hxi := notMem_interior_of_not_inDisc hfit he (left_mem_segment ℝ _ _)
      obtain ⟨h0, hd⟩ := (hdo e he _ hx).2 rfl
      obtain ⟨f, hf, -, hfe⟩ := hinn.exists_head_of_rim hL hsi (by norm_num)
        (i := co e) (θ := uo e 0) (mem_roundDisc_iff_discFun.2 h0.le) h0 (by linarith)
      refine ⟨⟨f, hf, g.injective (hfe.trans ((hpo e he).1.trans (hrim _ hx hxi).1.symm))⟩,
        fun e' he' h => ?_⟩
      have hd' := ((hdo e' he' _ hx).1 h).2
      rw [← deriv_rimFun_congr (hout.2.1 e' e he' he h.symm)] at hd'
      exact lt_asymm hd hd'
    · obtain ⟨h0, hd⟩ := (hdi f hf).1 hx
      obtain ⟨e, he, -, hfe⟩ := hout.exists_tail_of_rim hL hso one_ne_zero
        (i := ci f) (θ := ui f 1) (fun h => ((mem_interior_iff_discFun hr).1 h).ne h0) h0
        (by simpa using hd)
      refine ⟨⟨e, he, H.injective (hfe.trans ((hpi f hf).2.trans (hrim _ hf.2 hx).1))⟩,
        fun f' hf' h => ?_⟩
      have hd' := ((hdi f' hf').2 (h ▸ hx)).2
      rw [deriv_rimFun_congr (hinn.2.1 f f' hf hf' h)] at hd'
      exact lt_asymm hd hd'
    · obtain ⟨h0, hd⟩ := (hdi f hf).2 hx
      obtain ⟨e, he, -, hfe⟩ := hout.exists_head_of_rim hL hso one_ne_zero
        (i := ci f) (θ := ui f 0) (fun h => ((mem_interior_iff_discFun hr).1 h).ne h0) h0
        (by simpa using hd)
      refine ⟨⟨e, he, H.injective (hfe.trans ((hpi f hf).1.trans (hrim _ hf.1 hx).1))⟩,
        fun f' hf' h => ?_⟩
      have hd' := ((hdi f' hf').1 (h ▸ hx)).2
      rw [← deriv_rimFun_congr (hinn.2.1 f' f hf' hf h.symm)] at hd'
      exact lt_asymm hd hd'
  obtain ⟨h, hiso, hg, hH', himg⟩ := exists_gluedChart (isCompact_roundDisc o ρ) hsc.convex
    ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩ hH heq (hgU.trans hHU.symm)
  refine ⟨S, h, ⟨hiso, hP,
    fun e => Sum.elim (fun a => co a.1) (fun b => ci b.1) (edgeEquiv D E U e),
    fun e => Sum.elim (fun a => uo a.1) (fun b => ui b.1) (edgeEquiv D E U e),
    fun e => ?_, fun e e' he => ?_, fun i θ => ?_, fun x => ?_⟩, hH', hg, himg.trans hHU⟩
  · beta_reduce
    show _ ∧ _ ∧ ∀ s ∈ Icc (0 : ℝ) 1, _ =
      h (lineMap (gluedTail (edgeEquiv D E U e)) (gluedHead (edgeEquiv D E U e)) s)
    rcases edgeEquiv D E U e with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨(hout.1 a ha).1, (hout.1 a ha).2.1, fun s hs => ((hout.1 a ha).2.2 s hs).trans ?_⟩
      exact (hH' (notMem_interior_of_not_inDisc hfit ha (hmem _ _ s hs))).symm
    · refine ⟨(hinn.1 b hb).1, (hinn.1 b hb).2.1, fun s hs => ((hinn.1 b hb).2.2 s hs).trans ?_⟩
      exact (hg (hsc.convex.segment_subset hb.1 hb.2 (hmem _ _ s hs))).symm
  · change gluedTail (edgeEquiv D E U e') = gluedHead (edgeEquiv D E U e) at he
    beta_reduce
    generalize edgeEquiv D E U e = a at he ⊢
    generalize edgeEquiv D E U e' = b at he ⊢
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact hout.2.1 a b ha hb he
    · replace he : E.tail b = D.head a := he
      have hx : E.tail b ∉ interior U :=
        he ▸ notMem_interior_of_not_inDisc hfit ha (right_mem_segment ℝ _ _)
      show L (ci b) (ui b 0) = L (co a) (uo a 1)
      refine hL.injective _ _ _ _ ?_ ?_
      · rw [(hpi b hb).1, (hpo a ha).2, ← he]
        exact (hrim _ hb.1 hx).1
      · rw [(hpi b hb).1]
        exact (hrim _ hb.1 hx).2
    · replace he : D.tail b = E.head a := he
      have hx : E.head a ∉ interior U :=
        he ▸ notMem_interior_of_not_inDisc hfit hb (left_mem_segment ℝ _ _)
      show L (co b) (uo b 0) = L (ci a) (ui a 1)
      refine (hL.injective _ _ _ _ ?_ ?_).symm
      · rw [(hpi a ha).2, (hpo b hb).1, he]
        exact (hrim _ ha.2 hx).1
      · rw [(hpi a ha).2]
        exact (hrim _ ha.2 hx).2
    · exact hinn.2.1 a b ha hb he
  · by_cases hV : planeProj (L i θ) ∈ roundDisc c r
    · obtain ⟨f, hf, s, hs, hfs⟩ := hinn.2.2.1 i θ hV
      exact ⟨(edgeEquiv D E U).symm (.inr ⟨f, hf⟩), s, hs, by simpa using hfs⟩
    · obtain ⟨e, he, s, hs, hes⟩ := hout.2.2.1 i θ fun h' => hV (interior_subset h')
      exact ⟨(edgeEquiv D E U).symm (.inl ⟨e, he⟩), s, hs, by simpa using hes⟩
  · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rcases y with y | j
    · exact hout.2.2.2 _ (S.not_inDisc_outer y).1 (S.not_inDisc_outer y).2
    · exact hinn.2.2.2 _ (S.inDisc_inner j).1 (S.inDisc_inner j).2

end FloerLinks.Adapted

end
