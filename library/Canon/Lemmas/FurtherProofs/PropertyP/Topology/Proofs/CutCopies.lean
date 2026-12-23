/-
A side with copies of sheets is cut.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Children
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.EdgeInduction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.EdgePath
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Fibre
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Film
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LineLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.ReadySide
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Rim

/-!
# The cut of a side with copies of sheets

When a side whose components are copies of pieces with sheets is cut, the components of the side
that is left are copies of the children.  The map that turns outside it has a connected level `-1`
and a connected fibre as soon as the level is linked far from the side.

## Main result

* `FurtherProofs.PropertyP.IsReady.exists_cut`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {h : N → ℝ} {E Φ Ψ : N → ℂ}
  {P : PlacedPiece} {φ φ' : P.space → ℂ} {S : Set PlacedPiece}

/-- **The copies after the cut.** -/
theorem HasSheetCopies.exists_hasCopiesOf_cut
    (hc : HasSheetCopies ({⟨P, φ⟩, ⟨P, φ'⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S) h E Ψ)
    (T : TurnsOutside h E) (hφ : P.piece.IsSheet φ) (hφ' : P.piece.IsSheet φ') {w w' : ℝ}
    (hw : P.piece.IsAdmissibleWidth φ w) (hw' : P.piece.IsAdmissibleWidth φ' w') {c : ℝ}
    (hΦΨ : ∀ x, 0 ≤ h x → Φ x = narrow c (Ψ x)) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, ∀ G : N → ℂ,
      (∀ x, cutSide h Φ ε x = 0 → ∃ r > 0, (G x).im =
        r * (h x * (Φ x).im + normSq (Φ x - 1) * (E x).im)) →
      HasCopiesOf (S ∪ P.children φ w ∪ P.children φ' w') (cutSide h Φ ε) G := by
  have hloc : ∀ y, 0 ≤ h y → ∃ U ∈ 𝓝 y, ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, ∀ G : N → ℂ,
      (∀ x, cutSide h Φ ε x = 0 → ∃ r > 0, (G x).im =
        r * (h x * (Φ x).im + normSq (Φ x - 1) * (E x).im)) → ∀ z ∈ U, 0 ≤ cutSide h Φ ε z →
      ∃ Q ∈ S ∪ P.children φ w ∪ P.children φ' w',
        ∃ (W : TopologicalSpace.Opens Q.space) (j : W → N) (a : ℝ),
          IsMappedCopy Q.piece W j a (cutSide h Φ ε) G ∧ z ∈ range j := by
    intro y hy
    obtain ⟨p, hp, W, j, a, hj, hyj⟩ := hc y hy
    refine ⟨range j, hj.isOpen_range.mem_nhds hyj, ?_⟩
    rcases hp with (rfl | rfl) | ⟨Q, hQ, rfl⟩
    · obtain ⟨ε₁, hε₁, h1⟩ := hj.exists_children T hφ hw hΦΨ
      refine ⟨ε₁, hε₁, fun ε hε G hG z hz hz0 => ?_⟩
      obtain ⟨Q, hQ, W', j', h2, h3⟩ := h1 ε hε G hG z hz hz0
      exact ⟨⟨P.space, Q⟩, .inl (.inr ⟨Q, hQ, rfl⟩), W', j', a, h2, h3⟩
    · obtain ⟨ε₁, hε₁, h1⟩ := hj.exists_children T hφ' hw' hΦΨ
      refine ⟨ε₁, hε₁, fun ε hε G hG z hz hz0 => ?_⟩
      obtain ⟨Q, hQ, W', j', h2, h3⟩ := h1 ε hε G hG z hz hz0
      exact ⟨⟨P.space, Q⟩, .inr ⟨Q, hQ, rfl⟩, W', j', a, h2, h3⟩
    · obtain ⟨ε₁, hε₁, h1⟩ := hj.toIsMappedCopy.exists_uncut (Φ := Φ) T fun x hx => by
        have h2 : Ψ (j x) = -1 := Complex.ext (by simpa using hj.re_eq x hx)
          (by simpa using hj.im_eq x hx)
        rw [hΦΨ _ ((hj.nonneg_iff x).2 hx), h2, narrow, narrowAngle]
        simp
      refine ⟨ε₁, hε₁, fun ε hε G hG z hz hz0 => ?_⟩
      obtain ⟨W', j', h2, h3⟩ := h1 ε hε G hG z hz hz0
      exact ⟨Q, .inl (.inl hQ), W', j', a, h2, h3⟩
  choose! U hU ε₁ hε₁ h1 using hloc
  obtain ⟨t, ht, htc⟩ := T.isCompactSide.isCompact.elim_nhds_subcover U fun y hy => hU y hy
  obtain ⟨ε₂, h2, hε₂⟩ := (((eventually_all_finset t).2 fun y hy =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hε₁ y (ht y hy)))).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨ε₂, hε₂, fun ε hε G hG z hz => ?_⟩
  have hz0 : 0 ≤ h z := by
    by_contra! h3
    have := mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (Φ z - 1)) h3.le
    have := hε.1
    rw [cutSide] at hz
    linarith
  obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (htc (show z ∈ {x | 0 ≤ h x} from hz0))
  exact h1 y (ht y hy) ε ⟨hε.1, hε.2.trans (h2 y hy)⟩ G hG z hyz hz

/-- **The cut of a side with copies of sheets.** -/
theorem IsReady.exists_cut {X Z : N → EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (R : IsReady h E Φ X Z d) (hΦ1 : ∀ x, ‖Φ x‖ = 1) (hΨ : Continuous Ψ)
    (hΨ1 : ∀ x, ‖Ψ x‖ = 1)
    (hc : HasSheetCopies ({⟨P, φ⟩, ⟨P, φ'⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S) h E Ψ)
    (hφ : P.piece.IsSheet φ ∧ P.piece.HasReachingRim φ)
    (hφ' : P.piece.IsSheet φ' ∧ P.piece.HasReachingRim φ') {w w' : ℝ}
    (hw : P.piece.IsAdmissibleWidth φ w) (hw' : P.piece.IsAdmissibleWidth φ' w')
    (hS : ∀ Q ∈ insert P S, Q.piece.HasEdgeSutures)
    (hS' : ∀ Q ∈ P.children φ w ∪ P.children φ' w', Q.piece.HasEdgeSutures) {c : ℝ}
    (hΦΨ : ∀ x, 0 ≤ h x → Φ x = narrow c (Ψ x)) {Θ : ℝ → N → N} (L : HasLines h E Θ)
    (hL : ∀ G : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G → (∀ x, ‖G x‖ = 1) →
      (∀ x, h x < 0 → 0 < turnRate X G x) → ∃ J, IsTurnAngle h Θ G J) {K : ℕ}
    (hlink : ∀ k ≥ K, ∀ m > 0, ∀ δ > 0,
      ∃ v, IsLinked h E (fun x => sheetTurn h E Φ d m δ x * edgePower h E d k x) Θ v) :
    ∃ ε > 0, ∃ m > 0, ∃ K' : ℕ, ∀ k ≥ K', ∀ G : N → ℂ,
      G = (fun x => sheetTurn h E Φ d m (ε / 4) x * edgePower h E d k x) →
      TurnsOutside (cutSide h Φ ε) G ∧ IsPreconnected {x | cutSide h Φ ε x < 0 ∧ G x = -1} ∧
      HasCopiesOf (S ∪ P.children φ w ∪ P.children φ' w') (cutSide h Φ ε) G ∧
      ({x | cutSide h Φ ε x < 0 ∧ G x = -1}.Nonempty → IsConnected {x | G x = 1}) := by
  have T := R.turnsOutside
  have hΦ := R.contMDiff_sheet
  obtain ⟨ε₀, hε₀, hcut⟩ := R.exists_turnsOutside_cut hΦ hΦ1 fun _ _ => rfl
  obtain ⟨ε₁, hε₁, hfilm⟩ := R.isPreconnected_level_cut hΦ hΦ1 fun _ _ => rfl
  obtain ⟨ε₂, hε₂, hcopy⟩ := hc.exists_hasCopiesOf_cut T hφ.1 hφ'.1 hw hw' hΦΨ
  set ε := min ε₀ (min ε₁ ε₂)
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ hε₂)
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨m, hm, hmk⟩ := hcut ε hε (min_le_left _ _)
  obtain ⟨K₁, hK₁⟩ := hmk m hm le_rfl
  refine ⟨ε, hε, m, hm, max K K₁, fun k hk G hG => ?_⟩
  obtain ⟨TG, hGX⟩ := hK₁ k ((le_max_right _ _).trans hk)
  rw [← hG] at TG hGX
  obtain ⟨v, hv⟩ := hlink k ((le_max_left _ _).trans hk) m hm _ hε4
  rw [← hG] at hv
  obtain ⟨J, hJ⟩ := hL G TG.contMDiff TG.norm_eq_one hGX
  have hval := fun x => R.edge_value hΦ1 hm hε4 (k := k) hG (x := x)
  -- the level outside the old side
  have hA : ∀ p ∈ ({⟨P, φ⟩, ⟨P, φ'⟩} ∪ (fun P' => ⟨P', fun _ => -1⟩) '' S :
      Set (Σ P : PlacedPiece, P.space → ℂ)), p.1.piece.IsSheet p.2 ∧ p.1.piece.HasReachingRim p.2 ∧
        p.1.piece.HasEdgeSutures := by
    rintro p ((rfl | rfl) | ⟨Q, hQ, rfl⟩)
    · exact ⟨hφ.1, hφ.2, hS P (mem_insert _ _)⟩
    · exact ⟨hφ'.1, hφ'.2, hS P (mem_insert _ _)⟩
    · have hn := isSheet_neg_one Q.piece
      exact ⟨hn.1, hn.2, hS Q (mem_insert_of_mem _ hQ)⟩
  have hnear : ∀ x, Ψ x = 1 → ∀ᶠ y in 𝓝 x, h y = 0 → Φ y = Ψ y := fun x hx => by
    have h1 : Tendsto Ψ (𝓝 x) (𝓝 1) := hx ▸ hΨ.continuousAt
    filter_upwards [h1.eventually (narrowAngle_eventuallyEq (c := c) (z := 1) (by simp) (by simp))]
      with y hy hy0
    rw [hΦΨ y hy0.ge, narrow, hy]
    simp
  have hEc : Continuous fun x => (E x).im := continuous_im.comp T.contMDiff.continuous
  obtain ⟨hind, hind'⟩ := hc.hasEdgeInduction T hA
    (fun x hx => by rw [(hval x hx.ge).1, hΦΨ x hx.ge, narrow_eq_one_iff (hΨ1 x)])
    (fun x hx hΨx hEx => by
      filter_upwards [hnear x hΨx, hEc.continuousAt.eventually_lt_const hEx] with y hy hyE hy0 hyΨ
      obtain ⟨r, hr, h1⟩ := (hval y hy0.ge).2
      rw [h1, hy hy0]
      refine mul_neg_of_pos_of_neg hr (add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (raise_pos hε4) hyΨ)
        (mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg _) hyE.le)))
    (fun x hx hΨx hEx => by
      filter_upwards [hnear x hΨx, hEc.continuousAt.eventually_const_lt hEx] with y hy hyE hy0 hyΨ
      obtain ⟨r, hr, h1⟩ := (hval y hy0.ge).2
      rw [h1, hy hy0]
      exact mul_pos hr (add_pos_of_pos_of_nonneg (mul_pos (raise_pos hε4) hyΨ)
        (mul_nonneg (normSq_nonneg _) hyE.le)))
  have hlevel := hv.isPreconnected L hJ T.isCompactSide.contMDiff.continuous T.contMDiff.continuous
    T.norm_eq_one (fun x hx => T.re_neg x hx.ge) TG.contMDiff.continuous TG.norm_eq_one
    (fun z hz hzE => T.mem_closure_level hz hzE)
    (fun s hs z hz h1 h2 => R.exists_edge_path hΦ1 (fun _ _ => rfl) hm hε4 hG hs hz h1 h2)
    hind hind'
  have hlevel' := hfilm ε hε ((min_le_right _ _).trans (min_le_left _ _)) m hm k G hG hlevel
  -- the copies
  have hcopies := hcopy ε ⟨hε, (min_le_right _ _).trans (min_le_right _ _)⟩ G fun x hx => by
    have h1 : normSq (Φ x - 1) * h x = ε := sub_eq_zero.1 hx
    have h2 : normSq (Φ x - 1) ≤ 4 := by
      rw [normSq_sub_one (hΦ1 x)]
      have := neg_abs_le (Φ x).re
      have := (abs_re_le_norm (Φ x)).trans (hΦ1 x).le
      linarith
    have h3 : 0 < h x := by
      by_contra! h4
      have := mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (Φ x - 1)) h4
      linarith
    have h4 : ε / 4 ≤ h x := by nlinarith
    obtain ⟨r, hr, h5⟩ := (hval x h3.le).2
    exact ⟨r, hr, by rw [h5, raise_of_le hε4 h4]⟩
  refine ⟨TG, hlevel', hcopies, fun hne => TG.isConnected_fibre ⟨hne, hlevel'⟩ fun x hx hxE =>
    hcopies.exists_mem_component ?_ TG hx hxE⟩
  rintro Q ((hQ | hQ) | hQ)
  exacts [hS Q (mem_insert_of_mem _ hQ), hS' Q (.inl hQ), hS' Q (.inr hQ)]

end FurtherProofs.PropertyP

end
