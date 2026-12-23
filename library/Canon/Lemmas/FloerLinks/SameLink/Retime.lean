/-
Cuts moved along their segments give joined drawings.
-/
import Canon.Lemmas.FloerLinks.SameLink.Path
import Canon.Lemmas.FloerLinks.SameLink.Retiming
import Canon.Lemmas.FloerLinks.SameLink.Short
import Canon.Lemmas.FloerLinks.SameLink.Stretch

/-!
# Joining by retimed cuts

A path of cuts and one stretch join the drawings of a cut diagram and of its retiming by one
placement.  Any two cuts that shorten the segments of crossings are retimings of one another.

## Main results

* `FloerLinks.SameLink.isJoined_of_retiming`: retimed cuts.
* `FloerLinks.SameLink.isJoined_of_isShort`: any two cuts shortening the crossing segments.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

open SmallMove

variable {D : DrawnDiagram} {S S' : Fin D.numEdges → Finset ℝ}
  {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ} {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- **Retimings.**  Cuts and their retiming give joined drawings by one placement. -/
theorem isJoined_of_retiming {g : Fin D.numEdges → ℝ → ℝ} (hg : IsRetiming D S S' g)
    {hS : IsCuts D S} {hS' : IsCuts D S'} (hD : D.IsUncoloured) (hA : CrossingsApart D)
    (hd : Draws D L k) {hdS : Draws (cutDiagram D S hS) L k}
    {hdS' : Draws (cutDiagram D S' hS') L k} :
    Drawing.IsJoined N
      ⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA, hdS⟩
      (⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA, hdS'⟩ : Drawing L) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ → Fin (cutDiagram D S hS).numEdges → ℝ × ℝ, ∀ t q, T t q =
      point D (parent q) ((1 - t) * start q + t * g (parent q) (start q)) := ⟨_, fun _ _ => rfl⟩
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition (cutDiagram D S hS) (T t) := fun t ht => by
    refine (funext fun q => ?_ : T t = _) ▸ (hg.partly ht).isPosition hS ((hg.partly ht).isCuts hS)
    show _ = point D _ _
    rw [((hg.partly ht).piece_spec hS q).1, ((hg.partly ht).piece_spec hS q).2.1, hT]
  have hT0 : T 0 = (cutDiagram D S hS).tail := funext fun q => by
    show _ = point D (parent q) (start q)
    simp [hT]
  have hT1 : T 1 = fun q => (cutDiagram D S' hS').tail (hg.piece hS q) := funext fun q => by
    show _ = point D _ _
    rw [(hg.piece_spec hS q).1, (hg.piece_spec hS q).2.1]
    simp [hT]
  have h0 := hpos 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hpos 1 (right_mem_Icc.2 zero_le_one)
  have hends₀ : ∀ q, (reposition _ (T 0) h0).tail ((Equiv.refl _) q) =
      (cutDiagram D S hS).tail q ∧ (reposition _ (T 0) h0).head ((Equiv.refl _) q) =
        (cutDiagram D S hS).head q := fun q =>
    ⟨congrFun hT0 q, (congrFun hT0 _).trans ((cutDiagram D S hS).tail_succEdge q)⟩
  have hd₀ : Draws (reposition _ (T 0) h0) L k :=
    draws_of_equiv (E := cutDiagram D S hS) (E' := reposition _ (T 0) h0) (Equiv.refl _)
      (Equiv.refl _) hends₀ (fun _ => rfl) (fun _ => rfl) hdS
  have hcont : Continuous T := continuous_pi fun q => by
    rw [funext fun t => hT t q]
    exact lineMap_continuous.comp (by fun_prop)
  obtain ⟨k', hd', hfol, hjoin⟩ := exists_isJoined_of_path (N := N)
    (isUncoloured_cutDiagram hD) (crossingsApart_cutDiagram hA) T zero_le_one
    hcont.continuousOn hpos k hd₀
  refine ((isJoined_of_subdivision (isSegmentSubdivision_of_equiv (E := cutDiagram D S hS)
    (E' := reposition _ (T 0) h0) (Equiv.refl _) (Equiv.refl _) hends₀ (fun _ => rfl)
    fun _ => rfl)).trans hjoin).trans ?_
  have hends₁ : ∀ q, (cutDiagram D S' hS').tail ((hg.pieceEquiv hS) q) =
      (reposition _ (T 1) h1).tail q ∧ (cutDiagram D S' hS').head ((hg.pieceEquiv hS) q) =
        (reposition _ (T 1) h1).head q := fun q =>
    ⟨(congrFun hT1 q).symm, (hg.tail_piece_succEdge hS hS' q).symm.trans (congrFun hT1 _).symm⟩
  have hdE : Draws (cutDiagram D S' hS') L k' :=
    draws_of_equiv (E := reposition _ (T 1) h1) (E' := cutDiagram D S' hS') (hg.pieceEquiv hS)
      (Equiv.refl _) hends₁ (hg.piece_overPiece hS hS') (hg.piece_underPiece hS hS') hd'
  refine (isJoined_of_subdivision (hu' := isUncoloured_cutDiagram hD)
    (ha' := crossingsApart_cutDiagram hA) (hd' := hdE)
    (isSegmentSubdivision_of_equiv (E := reposition _ (T 1) h1) (E' := cutDiagram D S' hS')
      (hg.pieceEquiv hS) (Equiv.refl _) hends₁ (hg.piece_overPiece hS hS')
      (hg.piece_underPiece hS hS'))).trans ?_
  rw [hT0, hT1] at hfol
  obtain ⟨G, hG⟩ : ∃ G, G = k'.trans k.symm := ⟨_, rfl⟩
  obtain rfl : k' = G.trans k := hG ▸ Homeomorph.ext fun x => (k.apply_symm_apply _).symm
  exact (isJoined_of_stretch (isCarriedInto_cut hS' k) hd G
    (hG ▸ hg.image_segment hS hS' hfol)).symm

/-- A map of the unit interval that fixes three points and takes two others where they should
go. -/
theorem exists_kinks {a b c a' b' : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hb : b < 1)
    (ha' : 0 < a') (hac' : a' < c) (hcb' : c < b') (hb' : b' < 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧ f 1 = 1 ∧ f c = c ∧ f a = a' ∧
      f b = b' := by
  have hc : 0 < c := ha.trans hac
  have hc1 : 0 < 1 - c := by linarith
  have hκ : a / c ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hc, (div_lt_one hc).2 hac⟩
  have hl : a' / c ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha' hc, (div_lt_one hc).2 hac'⟩
  have hκ' : (b - c) / (1 - c) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hc1, (div_lt_one hc1).2 (by linarith)⟩
  have hl' : (b' - c) / (1 - c) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hc1, (div_lt_one hc1).2 (by linarith)⟩
  have hat : ∀ {κ l : ℝ}, κ ∈ Ioo (0 : ℝ) 1 → kinkMap κ l κ = l := fun {κ l} h => by
    have := kinkMap_half (l := l) h (right_mem_Icc.2 zero_le_one) false
    simpa [halfLow, halfHigh] using this
  set K := kinkMap (a / c) (a' / c) with hK
  set K' := kinkMap ((b - c) / (1 - c)) ((b' - c) / (1 - c)) with hK'
  refine ⟨fun s => c * K (min (s / c) 1) + (1 - c) * K' (max ((s - c) / (1 - c)) 0),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul ((continuous_kinkMap _ _).comp (by fun_prop)))).add
      (continuous_const.mul ((continuous_kinkMap _ _).comp (by fun_prop)))
  · intro s t hst
    have hm := (strictMono_kinkMap hκ hl).monotone
    have hm' := (strictMono_kinkMap hκ' hl').monotone
    have hdiv : s / c < t / c := div_lt_div_of_pos_right hst hc
    have hdiv' : (s - c) / (1 - c) < (t - c) / (1 - c) :=
      div_lt_div_of_pos_right (by linarith) hc1
    rcases lt_or_ge s c with hs | hs
    · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strictMono_kinkMap hκ hl ?_) hc)
        (mul_le_mul_of_nonneg_left (hm' (max_le_max hdiv'.le le_rfl)) hc1.le)
      rw [min_eq_left ((div_le_one hc).2 hs.le)]
      exact lt_min hdiv ((div_lt_one hc).2 hs)
    · refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hm (min_le_min hdiv.le le_rfl))
        hc.le) (mul_lt_mul_of_pos_left (strictMono_kinkMap hκ' hl' ?_) hc1)
      rw [max_eq_left (div_nonneg (by linarith) hc1.le)]
      exact lt_max_of_lt_left hdiv'
  · simp [hK, hK', kinkMap_zero hκ, kinkMap_zero hκ', hc1.le, div_nonpos_iff, hc.le]
  · show c * K (min (1 / c) 1) + (1 - c) * K' (max ((1 - c) / (1 - c)) 0) = 1
    rw [min_eq_right ((one_le_div hc).2 (by linarith)), div_self hc1.ne', max_eq_left zero_le_one,
      hK, hK', kinkMap_one hκ, kinkMap_one hκ']
    ring
  · simp [hK, hK', hc.ne', kinkMap_one hκ, kinkMap_zero hκ']
  · simp only [min_eq_left hκ.2.le, hK, hat hκ, max_eq_right (show (a - c) / (1 - c) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) hc1.le), hK', kinkMap_zero hκ']
    field_simp
    ring
  · show c * K (min (b / c) 1) + (1 - c) * K' (max ((b - c) / (1 - c)) 0) = b'
    rw [min_eq_right ((one_le_div hc).2 hcb.le), max_eq_left hκ'.1.le, hK, hK', kinkMap_one hκ,
      hat hκ']
    field_simp
    ring

/-- **Short cuts.**  Two cuts that shorten the segments of crossings give joined drawings by one
placement. -/
theorem isJoined_of_isShort (hS : IsShort D S) (hS' : IsShort D S') (hD : D.IsUncoloured)
    (hA : CrossingsApart D) (hd : Draws D L k) {hdS : Draws (cutDiagram D S hS.toIsCuts) L k}
    {hdS' : Draws (cutDiagram D S' hS'.toIsCuts) L k} :
    Drawing.IsJoined N
      ⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA, hdS⟩
      (⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA, hdS'⟩ : Drawing L) := by
  classical
  have key : ∀ e, ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ c, e = D.overEdge c → f (overParam D c) = overParam D c) ∧
      (∀ c, e = D.underEdge c → f (underParam D c) = underParam D c) ∧
      S' e = (S e).image f := by
    intro e
    by_cases he : D.IsPlain e
    · exact ⟨id, continuous_id, strictMono_id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
        by simp [hS.plain e he, hS'.plain e he]⟩
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at he
    obtain ⟨c, rfl | rfl⟩ := he
    · obtain ⟨a, b, h₁, h₂, h₃, h₄, hs⟩ := hS.over c
      obtain ⟨a', b', h₁', h₂', h₃', h₄', hs'⟩ := hS'.over c
      obtain ⟨f, hf, hm, f0, f1, fc, fa, fb⟩ := exists_kinks h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
      refine ⟨f, hf, hm, f0, f1, fun d hd => ?_, fun d hd => ?_, ?_⟩
      · obtain rfl := Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl d) hd)
        exact fc
      · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr d) hd) Sum.inl_ne_inr
      · simp [hs, hs', Finset.image_insert, f0, f1, fa, fb]
    · obtain ⟨a, b, h₁, h₂, h₃, h₄, hs⟩ := hS.under c
      obtain ⟨a', b', h₁', h₂', h₃', h₄', hs'⟩ := hS'.under c
      obtain ⟨f, hf, hm, f0, f1, fc, fa, fb⟩ := exists_kinks h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
      refine ⟨f, hf, hm, f0, f1, fun d hd => ?_, fun d hd => ?_, ?_⟩
      · exact absurd (D.crossing_injective (a₁ := .inr c) (a₂ := .inl d) hd) Sum.inr_ne_inl
      · obtain rfl := Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr d) hd)
        exact fc
      · simp [hs, hs', Finset.image_insert, f0, f1, fa, fb]
  choose g hc hm h₀ h₁ hover hunder hcuts using key
  exact isJoined_of_retiming ⟨hc, hm, h₀, h₁, fun c => hover _ c rfl, fun c => hunder _ c rfl,
    hcuts⟩ hD hA hd

end FloerLinks.SameLink
