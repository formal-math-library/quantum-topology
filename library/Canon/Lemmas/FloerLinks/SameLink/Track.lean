/-
Two drawings of one link joined after short cuts.
-/
import Canon.Lemmas.FloerLinks.SameLink.Followed
import Canon.Lemmas.FloerLinks.SameLink.Interface
import Canon.Lemmas.FloerLinks.SameLink.Matching
import Canon.Lemmas.FloerLinks.SameLink.TrackCuts
import Canon.Lemmas.FloerLinks.SameLink.TrackEnd

/-!
# Tracking a straightening

For two drawings of one link a straightening motion is tracked on a fine cut of the second
diagram.  The fine cut subdivides a short one, and the last stage subdivides a short cut of the
first diagram, so the two drawings are joined after short cuts.

## Main results

* `FloerLinks.SameLink.exists_isJoined_cuts`: the statement.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D D' : DrawnDiagram} {n : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {N : ℕ}

/-- Every image of a corner has one parameter on each segment through it, off the crossings when
crossings go onto crossings. -/
theorem exists_corner_params (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hσ : MatchesCrossings D D' g σ) :
    ∃ M : Fin D'.numEdges → Finset ℝ,
      (∀ c, overParam D' c ∉ M (D'.overEdge c)) ∧ (∀ c, underParam D' c ∉ M (D'.underEdge c)) ∧
      ∀ a e, ∀ y ∈ Icc (0 : ℝ) 1, point D' e y = g (D.tail a) → y ∈ M e := by
  classical
  have hsub : ∀ e a, {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ point D' e y = g (D.tail a)}.Subsingleton :=
    fun e a y hy z hz => point_injective e (hy.2.trans hz.2.symm)
  refine ⟨fun e => Finset.univ.biUnion fun a => (hsub e a).finite.toFinset,
    fun c h => ?_, fun c h => ?_, fun a e y hy h => Finset.mem_biUnion.2
      ⟨a, Finset.mem_univ _, (hsub e a).finite.mem_toFinset.2 ⟨hy, h⟩⟩⟩
  all_goals
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 h
    obtain ⟨-, ha⟩ := (Set.Finite.mem_toFinset _).1 ha
    obtain ⟨d, rfl⟩ := σ.surjective c
    obtain ⟨hu, ho⟩ := hσ d _ _ (point_overParam d)
    have hX : g (crossPt D d) = crossPt D' (σ d) := eq_crossPt ho.self_of_nhds hu
  · exact crossPt_ne_tail d a (g.injective (hX.trans ha))
  · exact crossPt_ne_tail d a (g.injective (hX.trans ((point_overParam (σ d)).trans ha)))

/-- **Tracking.**  Two drawings of one link have short cuts with joined drawings. -/
theorem exists_isJoined_cuts (hgeo : HasStraightenings) {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hD : D.IsUncoloured) (hA : CrossingsApart D) (hD' : D'.IsUncoloured)
    (hA' : CrossingsApart D') (hd : Draws D L k) (hd' : Draws D' L k') :
    ∃ S, ∃ hS : IsShort D S, ∃ S', ∃ hS' : IsShort D' S', Drawing.IsJoined N
      ⟨cutDiagram D S hS.toIsCuts, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA,
        draws_cutDiagram _ hd⟩
      (⟨cutDiagram D' S' hS'.toIsCuts, k', isUncoloured_cutDiagram hD',
        crossingsApart_cutDiagram hA', draws_cutDiagram _ hd'⟩ : Drawing L) := by
  obtain ⟨hψ, himg, σ, hσ⟩ := exists_matchesCrossings hd hd'
  obtain ⟨l, hl, hstr, hfix⟩ := hgeo D D' (k.trans k'.symm) σ hψ himg hσ
  obtain ⟨M, hMo, hMu, hM⟩ := exists_corner_params (k.trans k'.symm) hσ
  obtain ⟨ρ, η, r, R, S, v, p, m, -, hin, hMS, hdata, hinit⟩ :=
    exists_repairData D' hl hstr M hMo hMu one_pos
  obtain ⟨hF, kn, hdn, hf, hjoin⟩ := exists_followed (N := N) hD' hA' hd' l hdata
    fun c => (hinit c).2
  have hfinal : IsFinalStage D D' (k.trans k'.symm) σ S (motion l) r R ρ η (v l.length)
      (p l.length) (m l.length) :=
    ⟨hF, fun e => (hfix e).1, fun e => (hfix e).2, himg, hσ,
      fun a e y hy h => hMS e y (hM a e y hy h) hy⟩
  obtain ⟨S₀, hS₀, hend⟩ := hfinal.exists_isJoined_end (N := N) hD hA hd
    (fun x => k'.apply_symm_apply (k x)) hf
    (hu := isUncoloured_reposition (isUncoloured_cutDiagram hD'))
    (ha := crossingsApart_reposition (crossingsApart_cutDiagram hA')) hdn
  have η0 := hF.radii.η_pos
  have ηρ := hF.radii.η_lt
  have hρ := hF.ρ_pos
  obtain ⟨S', hS', hS'e⟩ := exists_isShort D' (a := fun c => overParam D' c - ρ)
    (b := fun c => overParam D' c + ρ) (a' := fun c => underParam D' c - η)
    (b' := fun c => underParam D' c + η)
    (fun c => ⟨by linarith [(hin c).1], by linarith, by linarith, (hin c).2.1⟩)
    (fun c => ⟨by linarith [(hin c).2.2.1], by linarith, by linarith,
      by linarith [(hin c).2.2.2]⟩)
  have hC := hF.cuts.toIsCuts
  have hmem : ∀ e, ∀ y ∈ S' e, y ∈ S e := fun e y hy => by
    by_cases hplain : D'.IsPlain e
    · rw [hS'.plain e hplain] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [hC.zero_mem e, hC.one_mem e]
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hplain
    obtain ⟨c, hc | hc⟩ := hplain <;> subst hc
    · rw [(hS'e c).1] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hC.zero_mem _, (hF.cuts.over_marks c).1, (hF.cuts.over_marks c).2, hC.one_mem _]
    · rw [(hS'e c).2] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hC.zero_mem _, (hF.cuts.under_inner c).1, (hF.cuts.under_inner c).2, hC.one_mem _]
  obtain ⟨P, hP⟩ := exists_isSegmentSubdivision_cuts hS'.toIsCuts hC hmem
    (fun c => by
      obtain ⟨b₁, b₂⟩ := hS'.toIsCuts.overPiece_of_eq (by linarith [(hin c).1]) (by linarith)
        (by linarith) (hin c).2.1.le (hS'e c).1
      exact ⟨(hF.overPiece_eq c).1.trans b₁.symm, (hF.overPiece_eq c).2.trans b₂.symm⟩)
    fun c => by
      obtain ⟨b₁, b₂⟩ := hS'.toIsCuts.underPiece_of_eq (by linarith [(hin c).2.2.1])
        (by linarith) (by linarith) (by linarith [(hin c).2.2.2]) (hS'e c).2
      exact ⟨(hF.underPiece_eq c).1.trans b₁.symm, (hF.underPiece_eq c).2.trans b₂.symm⟩
  exact ⟨S₀, hS₀, S', hS', ((isJoined_of_subdivision (hu := isUncoloured_cutDiagram hD')
    (ha := crossingsApart_cutDiagram hA') (hd := draws_cutDiagram hS'.toIsCuts hd')
    (hu' := isUncoloured_cutDiagram hD') (ha' := crossingsApart_cutDiagram hA')
    (hd' := draws_cutDiagram hC hd') hP).trans (hjoin.trans hend)).symm⟩

end FloerLinks.SameLink
