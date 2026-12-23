/-
The map after a slide inside the tip of a finger is nice.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidHalf

/-!
# Slides keep nice maps nice

At the crossings of the parallel a domain without corners there has the same drop all round.  At the
gap the drop is read on the two bigons that the slide makes of a square.  So a domain without
corners after the slide comes from one before it.

## Main results

* `FurtherProofs.BorderedSlides.drop_eq_zero`: a function without drop at the gap has no drop
  across the parallel.
* `FurtherProofs.BorderedSlides.isNiceMap_slidCurves`: the slid map is nice.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}
  (h : (bare M).CanSlide t e) {u : (slid h).Dart → ℤ}

/-- A face is a bigon or a square if one gets to the opposite dart both ways. -/
theorem half_le_two_iff {x : M.Dart} : M.half x ≤ 2 ↔ M.sA (M.sB x) = M.sB (M.sA x) := by
  constructor
  · intro h
    have := half_pos (M := M) x
    obtain h1 | h1 : M.half x = 1 ∨ M.half x = 2 := by omega
    · have h2 : M.sB (M.sA x) = x := minimalPeriod_eq_one_iff_isFixedPt.1 h1
      have h3 : M.sA x = M.sB x := by rw [← M.sB_sB (M.sA x), h2]
      rw [h2, ← h3, M.sA_sA]
    · exact sA_sB_comm h1
  · intro h
    refine IsPeriodicPt.minimalPeriod_le two_pos (show M.sB (M.sA (M.sB (M.sA x))) = x from ?_)
    rw [← h, M.sA_sA, M.sB_sB]

/-- The drop of a function across the parallel. -/
def drop (u : (slid h).Dart → ℤ) (x : M.side e) : ℤ := u (newDart h x true) - u (newDart h x false)

/-- At the gap the drop is read at the ends of the edge that is slid. -/
theorem drop_slideEnd (hB : ∀ d, u ((slid h).sB d) = u d) (b : Bool) :
    drop h u (slideEnd e b) = u (oldDart h (betaEnd t (b, true))) -
      u (oldDart h (betaEnd t (b, false))) := by
  rw [drop, ← hB (newDart h _ true), ← hB (newDart h _ false), sB_slideEnd, sB_slideEnd]

/-- The drop stays across an alpha curve. -/
theorem drop_fA (hc : ∀ x, cornerSum u (newDart h x true) = 0) (x : M.side e) :
    drop h u ⟨M.fA x, (fA_mem_side e).2 x.2⟩ = drop h u x := by
  have := hc x
  simp only [cornerSum, fA_newDart, fB_newDart, Bool.not_true] at this
  unfold drop
  linarith

/-- The drop stays along the parallel. -/
theorem drop_sB (hB : ∀ d, u ((slid h).sB d) = u d) {x : M.side e} (h₁ : (x : M.Dart) ≠ e)
    (h₂ : (x : M.Dart) ≠ M.sB e) : drop h u ⟨M.sB x, (sB_mem_side e).2 x.2⟩ = drop h u x := by
  rw [drop, ← sB_newDart h x h₁ h₂, ← sB_newDart h x h₁ h₂, hB, hB, drop]

/-- The ends of the gap are the ends of an edge. -/
theorem sB_slideEnd_val (b : Bool) :
    (⟨M.sB (slideEnd e b), (sB_mem_side e).2 (slideEnd e b).2⟩ : M.side e) = slideEnd e !b := by
  cases b <;> simp [slideEnd]

/-- **A function without drop at the gap** has no drop across the parallel. -/
theorem drop_eq_zero (hB : ∀ d, u ((slid h).sB d) = u d)
    (hc : ∀ x, cornerSum u (newDart h x true) = 0) (h0 : ∀ b, drop h u (slideEnd e b) = 0)
    (x : M.side e) : drop h u x = 0 := by
  obtain ⟨x, hx⟩ := x
  induction hx with
  | refl => exact h0 false
  | @tail y z hy hyz ih =>
    rcases hyz with rfl | rfl
    · obtain ⟨b, hb⟩ | ⟨h₁, h₂⟩ := eq_slideEnd_or (⟨y, hy⟩ : M.side e)
      · rw [← h0 !b, ← sB_slideEnd_val b]
        congr 2
        exact congrArg M.sB (congrArg Subtype.val hb)
      · exact (drop_sB h hB h₁ h₂).trans ih
    · exact (drop_fA h hc _).trans ih

/-- The drops at the two ends of the gap agree. -/
theorem drop_slideEnd_comm (hB : ∀ d, u ((slid h).sB d) = u d)
    (hc : ∀ x, cornerSum u (newDart h x true) = 0) :
    drop h u (slideEnd e true) = drop h u (slideEnd e false) := by
  classical
  have := Fintype.ofFinite (M.side e)
  let g : M.side e → ℤ := fun x => dartSign (x : M.Dart) * drop h u x
  have h1 : ∑ x, g x = 0 := Finset.sum_involution
    (fun x _ => ⟨M.fA x, (fA_mem_side e).2 x.2⟩)
    (fun x _ => by simp [g, drop_fA h hc, dartSign_fA])
    (fun x _ _ hx => fA_ne _ (congrArg Subtype.val hx)) (fun _ _ => Finset.mem_univ _)
    fun x _ => by simp
  have hmem : ∀ x : M.side e, x ∈ Finset.univ \ {slideEnd e false, slideEnd e true} ↔
      (x : M.Dart) ≠ e ∧ (x : M.Dart) ≠ M.sB e := fun x => by
    simp [slideEnd, Subtype.ext_iff]
  have h2 : ∑ x ∈ Finset.univ \ {slideEnd e false, slideEnd e true}, g x = 0 :=
    Finset.sum_involution (fun x _ => ⟨M.sB x, (sB_mem_side e).2 x.2⟩)
      (fun x hx => by simp [g, drop_sB h hB ((hmem x).1 hx).1 ((hmem x).1 hx).2, dartSign_sB])
      (fun x _ _ hx => M.sB_ne_self _ (congrArg Subtype.val hx))
      (fun x hx => (hmem _).2 ⟨fun h' => ((hmem x).1 hx).2 ((M.sB_sB _).symm.trans (congrArg _ h')),
        fun h' => ((hmem x).1 hx).1 (M.sB_injective h')⟩) fun x _ => by simp
  have hne : slideEnd e false ≠ slideEnd e true := fun h' =>
    M.sB_ne_self e (by simpa [slideEnd] using (congrArg Subtype.val h').symm)
  have h3 := Finset.sum_sdiff (f := g) (Finset.subset_univ {slideEnd e false, slideEnd e true})
  rw [h1, h2, zero_add, Finset.sum_pair hne] at h3
  have h4 : dartSign (M.sB e) = -dartSign e := dartSign_sB e
  simp only [g, slideEnd, Bool.false_eq_true, if_true, if_false, h4] at h3 ⊢
  rcases dartSign_eq e with h5 | h5 <;> rw [h5] at h3 <;> linarith

/-- The faces beyond the edge that is slid stay marked. -/
theorem marked_betaEnd (hm : M.marked (M.fB t)) (b : Bool) :
    M.marked (betaEnd t (b, true)) ∧ (slid h).marked (oldDart h (betaEnd t (b, true))) := by
  have h1 : M.marked (betaEnd t (b, true)) := by
    cases b
    exacts [by simpa [betaEnd, ← M.sB_fB] using hm, hm]
  have h2 : betaEnd t (b, true) ∉ M.side e := h.notMem_side _
  exact ⟨h1, placeDart_of_notMem h h2 ▸ (slid_marked_old h _).2 h1⟩

/-- After the slide the only non-negative domain without corners is zero. -/
theorem eq_zero_of_isDomain_slid (hs : IsTipSite C t e)
    (hu : IsDomain (slidCurves h C).free ∅ ∅ u) : u = 0 := by
  have hfree : ∀ x : M.side e, (x : M.Dart) ∈ C.free := fun x =>
    hs.free x (beta_of_mem_side C x.2)
  have hcor : ∀ d, baseDart h d ∈ C.free → cornerSum u d = 0 := fun d hd => by
    simpa using hu.corner d hd
  have hc : ∀ x, cornerSum u (newDart h x true) = 0 := fun x => hcor _ (hfree x)
  have hend : ∀ p, betaEnd t p ∉ M.side e := h.notMem_side
  -- the values at the ends of the edge that is slid
  have hm : ∀ b, u (oldDart h (betaEnd t (b, true))) = 0 := fun b =>
    hu.marked _ (marked_betaEnd h hs.marked_beyond b).2
  have hd : ∀ b, drop h u (slideEnd e b) = -u (oldDart h (betaEnd t (b, false))) := fun b => by
    rw [drop_slideEnd h hu.sB, hm, zero_sub]
  have hb : ∀ b k, u (oldDart h (betaEnd t (!b, k))) = u (oldDart h (betaEnd t (b, k))) := by
    have h1 := drop_slideEnd_comm h hu.sB hc
    rw [hd, hd, neg_inj] at h1
    rintro (_ | _) (_ | _)
    exacts [h1, (hm _).trans (hm _).symm, h1.symm, (hm _).trans (hm _).symm]
  -- the values at the places of the old darts
  obtain ⟨D, hD, hplace⟩ : ∃ D : M.Dart → ℤ, (∀ x, D (M.fA x) = D x) ∧
      ∀ x, u (placeDart h x) = u (oldDart h x) - D x := by
    classical
    refine ⟨fun x => if hx : x ∈ M.side e then drop h u ⟨x, hx⟩ else 0, fun x => ?_, fun x => ?_⟩
    all_goals beta_reduce
    · by_cases hx : x ∈ M.side e
      · rw [dif_pos hx, dif_pos ((fA_mem_side e).2 hx)]
        exact drop_fA h hc ⟨x, hx⟩
      · rw [dif_neg hx, dif_neg (mt (fA_mem_side e).1 hx)]
    · by_cases hx : x ∈ M.side e
      · rw [dif_pos hx, placeDart_of_mem h ⟨x, hx⟩, drop, ← hu.sA (newDart h _ true),
          sA_newDart_true]
        ring
      · rw [dif_neg hx, placeDart_of_notMem h hx, sub_zero]
  have hv : u ∘ placeDart h = 0 := by
    refine hs.nice.eq_zero _ ⟨fun d => ?_, fun d => ?_, fun d hd => ?_, fun d => hu.nonneg _,
      fun d hd => ?_⟩
    · rw [comp_apply, ← sA_placeDart, hu.sA, comp_apply]
    · rw [comp_apply, comp_apply]
      by_cases h1 : ∃ p, betaEnd t p = d
      · obtain ⟨⟨b, k⟩, rfl⟩ := h1
        rw [SquareMap.sB_betaEnd, placeDart_of_notMem h (hend _), placeDart_of_notMem h (hend _),
          hb]
      by_cases h2 : ∃ b, (slideEnd e b : M.Dart) = d
      · obtain ⟨b, rfl⟩ := h2
        have h3 : ∀ b, u (placeDart h (slideEnd e b)) = u (oldDart h (betaEnd t (b, false))) :=
          fun b => by rw [placeDart_of_mem, ← hu.sB, sB_slideEnd]
        rw [h3, ← hb, ← h3]
        exact congrArg (fun x : M.side e => u (placeDart h x)) (sB_slideEnd_val b)
      · push Not at h2
        exact (congrArg u (slid_sB_old h h1 (h2 false).symm (h2 true).symm)).symm.trans (hu.sB _)
    · exact hu.marked _ ((slid_marked_old h d).2 hd)
    · have h1 := hcor (oldDart h d) hd
      simp only [cornerSum, fA_oldDart, fB_oldDart] at h1
      simp only [cornerSum, comp_apply, hplace, hD, Set.indicator_empty, sub_self, mul_zero]
      linarith
  have hv' : ∀ x, u (placeDart h x) = 0 := congrFun hv
  have h0 := drop_eq_zero h hu.sB hc fun b => by
    rw [hd, ← placeDart_of_notMem h (hend _), hv', neg_zero]
  refine funext (placeDart_or_strip h hv' fun x => ?_)
  have h1 := h0 x
  rw [drop, ← placeDart_of_mem, hv', sub_zero] at h1
  exact ⟨by rw [← hu.sA, sA_oldDart, h1]; rfl, h1⟩

/-- **The map after the slide is nice.** -/
theorem isNiceMap_slidCurves (hs : IsTipSite C t e) : IsNiceMap (slidCurves hs.canSlide C) where
  comm _ hd := half_le_two_iff.1 <| half_slid_le hs.canSlide hs.eq_sA hs.marked_beyond
    (fun x hx => half_le_two_iff.2 (hs.nice.comm x hx)) hd
  eq_zero _ hu := eq_zero_of_isDomain_slid _ hs hu

end FurtherProofs.BorderedSlides
