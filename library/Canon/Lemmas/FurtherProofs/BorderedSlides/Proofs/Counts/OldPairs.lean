/-
Domains between old generators after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SlidNice

/-!
# Domains between old generators

After a slide inside the tip of a finger the generators without a point on the parallel are those
from before.  The domains between two of them that avoid the gap are those from before that avoid
the square that is cut.

## Main results

* `FurtherProofs.BorderedSlides.IsDomain.comp_baseDart`: a domain that avoids the square is one
  after the slide.
* `FurtherProofs.BorderedSlides.ncard_rigid_old`: the counts agree.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}
  (h : (bare M).CanSlide t e) {X Y : Set M.Dart} {v : M.Dart → ℤ}

/-- Old darts stay different. -/
theorem oldDart_injective : Injective (oldDart h) := Sum.inl_injective

/-- A point of an old generator. -/
theorem indicator_oldDart (X : Set M.Dart) (x : M.Dart) :
    (oldDart h '' X).indicator (1 : (slid h).Dart → ℤ) (oldDart h x) = X.indicator 1 x := by
  classical
  simp only [Set.indicator_apply, (oldDart_injective h).mem_set_image, Pi.one_apply]

/-- The new crossings are no points of old generators. -/
theorem indicator_newDart (X : Set M.Dart) (x : M.side e) (k : Bool) :
    (oldDart h '' X).indicator (1 : (slid h).Dart → ℤ) (newDart h x k) = 0 :=
  Set.indicator_of_notMem (by rintro ⟨y, -, hy⟩; exact Sum.inl_ne_inr hy) _

/-- A domain that avoids the square vanishes at the ends of the two edges. -/
theorem IsDomain.eq_zero_of_site (hv : IsDomain C.free X Y v) (hs : IsTipSite C t e)
    (h0 : v t = 0) : (∀ p, v (betaEnd t p) = 0) ∧ ∀ b, v (slideEnd e b) = 0 := by
  have he : v e = 0 := by rw [hs.eq_sA, hv.sA, hv.sB, h0]
  constructor
  · rintro ⟨b, _ | _⟩
    · cases b
      exacts [(hv.sB t).trans h0, h0]
    · exact hv.marked _ (marked_betaEnd hs.canSlide hs.marked_beyond b).1
  · rintro (_ | _)
    exacts [he, (hv.sB e).trans he]

/-- **A domain that avoids the square** is one after the slide. -/
theorem IsDomain.comp_baseDart (hv : IsDomain C.free X Y v) (hs : IsTipSite C t e)
    (h0 : v t = 0) :
    IsDomain (slidCurves h C).free (oldDart h '' X) (oldDart h '' Y) (v ∘ baseDart h) := by
  obtain ⟨hb, he⟩ := hv.eq_zero_of_site hs h0
  refine ⟨placeDart_or_strip h (fun x => ?_) fun x => ?_, oldDart_or_newDart h (fun x => ?_)
    fun x k => ?_, placeDart_or_strip h (fun x hx => ?_) fun x => ?_, fun d => hv.nonneg _,
    oldDart_or_newDart h (fun x hx => ?_) fun x k hx => ?_⟩
  · simp [hv.sA]
  · simp
  · by_cases hx : ∃ q, betaEnd t q = x
    · obtain ⟨⟨b, k⟩, rfl⟩ := hx
      rw [sB_betaEnd, comp_apply, comp_apply, baseDart_newDart, baseDart_oldDart, hb, he]
    · rw [sB_oldDart h hx, comp_apply, comp_apply, baseDart_oldDart, baseDart_oldDart, hv.sB]
  · obtain ⟨b, rfl⟩ | ⟨h₁, h₂⟩ := eq_slideEnd_or x
    · rw [sB_slideEnd, comp_apply, comp_apply, baseDart_newDart, baseDart_oldDart, hb, he]
    · rw [sB_newDart h x h₁ h₂, comp_apply, comp_apply, baseDart_newDart, baseDart_newDart, hv.sB]
  · rw [comp_apply, baseDart_placeDart]
    exact hv.marked _ ((slid_marked_old h x).1 hx)
  · have key : ((x : M.Dart) = e ∨ (x : M.Dart) = M.sB e) → v x = 0 := by
      rintro (h' | h') <;> rw [h']
      exacts [he false, he true]
    exact ⟨fun hx => key (hx.elim (fun h' => absurd x.2 h'.1) And.left), fun hx => key hx.1⟩
  · rw [indicator_oldDart, indicator_oldDart]
    exact hv.corner x hx
  · rw [indicator_newDart, indicator_newDart]
    simp [cornerSum]

/-- The weight stays. -/
theorem IsDomain.weight_comp_baseDart (hv : IsDomain C.free X Y v) (hs : IsTipSite C t e)
    (h0 : v t = 0) :
    weight (oldDart h '' X) (oldDart h '' Y) (v ∘ baseDart h) = weight X Y v := by
  obtain ⟨hb, he⟩ := hv.eq_zero_of_site hs h0
  have hsum : ∀ Z : Set M.Dart, dartSum (oldDart h '' Z) (v ∘ baseDart h) = dartSum Z v :=
    fun Z => finsum_mem_image (oldDart_injective h).injOn
  have hinj : Injective (placeDart h) := LeftInverse.injective (baseDart_placeDart h)
  have hend : ∀ x : M.side e, ¬ ∃ q, betaEnd t q = x := by
    rintro x ⟨q, hq⟩
    exact h.notMem_side q (hq ▸ x.2)
  have hbig : dartSum (bigonDarts (slid h)) (v ∘ baseDart h) = dartSum (bigonDarts M) v := by
    refine Eq.trans (finsum_mem_inter_support_eq' _ _ (placeDart h '' bigonDarts M) ?_)
      ((finsum_mem_image hinj.injOn).trans (by simp [dartSum]))
    refine placeDart_or_strip h (fun x hx => ?_) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [mem_support, comp_apply, baseDart_placeDart] at hx
      rw [hinj.mem_set_image, bigonDarts, bigonDarts, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        sA_placeDart]
      have h1 : (slid h).sB (placeDart h x) = placeDart h (M.sB x) := by
        refine slid_sB_old h ?_ ?_ ?_
        · rintro ⟨q, rfl⟩
          exact hx (hb q)
        · rintro rfl
          exact hx (he false)
        · rintro rfl
          exact hx (he true)
      rw [h1, hinj.eq_iff]
    · refine iff_of_false (fun h' => ?_) ?_
      · rw [bigonDarts, Set.mem_ofPred_eq, sA_oldDart, sB_oldDart h (hend x)] at h'
        exact Sum.inr_ne_inl h'
      · rintro ⟨y, -, hy⟩
        obtain rfl : y = x := by simpa using congrArg (baseDart h) hy
        exact Sum.inr_ne_inl ((placeDart_of_mem h x).symm.trans hy)
    · refine iff_of_false (fun h' => ?_) ?_
      · obtain ⟨b, rfl⟩ | ⟨h₁, h₂⟩ := eq_slideEnd_or x
        · exact hx (he b)
        · rw [bigonDarts, Set.mem_ofPred_eq, sA_newDart_true, sB_newDart h x h₁ h₂] at h'
          exact Sum.inl_ne_inr h'
      · rintro ⟨y, -, hy⟩
        obtain rfl : y = x := by simpa using congrArg (baseDart h) hy
        have := congrArg Prod.snd (Sum.inr_injective ((placeDart_of_mem h x).symm.trans hy))
        exact Bool.false_ne_true this
  rw [weight, weight, hsum, hsum, hbig]

/-- **Domains between old generators.** -/
theorem ncard_rigid_old (hs : IsTipSite C t e) {σ : Type} (z : σ → M.Dart) (f : σ → ℤ) (c : ℤ)
    (X Y : Set M.Dart)
    (h0 : ∀ u ∈ rigid (slidCurves h C).free (fun j => oldDart h (z j)) f c (oldDart h '' X)
      (oldDart h '' Y), u (oldDart h t) = 0 ∧ u (oldDart h (M.sB t)) = 0) :
    (rigid (slidCurves h C).free (fun j => oldDart h (z j)) f c (oldDart h '' X)
      (oldDart h '' Y)).ncard = {v ∈ rigid C.free z f c X Y | v t = 0}.ncard := by
  have hinj : Injective fun v : M.Dart → ℤ => v ∘ baseDart h := fun v w hvw =>
    funext fun x => congrFun hvw (oldDart h x)
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  refine Set.Subset.antisymm (fun u hu => ?_) ?_
  · obtain ⟨ht, ht'⟩ := h0 u hu
    obtain ⟨hd, hz, hw⟩ := hu
    have hc : ∀ x, cornerSum u (newDart h x true) = 0 := fun x => by
      rw [hd.corner _ (hs.free x (beta_of_mem_side C x.2)), indicator_newDart, indicator_newDart,
        sub_self, mul_zero]
    have hb : ∀ p, u (oldDart h (betaEnd t p)) = 0 := by
      rintro ⟨b, _ | _⟩
      · cases b
        exacts [ht', ht]
      · exact hd.marked _ (marked_betaEnd h hs.marked_beyond b).2
    have hdrop := drop_eq_zero h hd.sB hc fun b => by rw [drop_slideEnd h hd.sB, hb, hb, sub_zero]
    have hold : ∀ x : M.side e, ∀ k, u (newDart h x k) = u (oldDart h x) := fun x k => by
      have h1 : u (newDart h x true) = u (oldDart h x) := by rw [← hd.sA, sA_newDart_true]
      cases k
      exacts [(sub_eq_zero.1 (hdrop x)).symm.trans h1, h1]
    have hu : (u ∘ oldDart h) ∘ baseDart h = u :=
      funext (oldDart_or_newDart h (fun _ => rfl) fun x k => (hold x k).symm)
    have hplace : ∀ x, u (placeDart h x) = u (oldDart h x) := fun x => by
      conv_lhs => rw [← hu]
      simp
    have he : ∀ b, u (oldDart h (slideEnd e b)) = 0 := fun b => by
      rw [← hold _ true, ← hd.sB, sB_slideEnd, hb]
    have hv : IsDomain C.free X Y (u ∘ oldDart h) := by
      refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x => hd.nonneg _, fun x hx => ?_⟩
      · rw [comp_apply, comp_apply, ← hplace, ← sA_placeDart, hd.sA, hplace]
      · simp only [comp_apply]
        by_cases h1 : ∃ p, betaEnd t p = x
        · obtain ⟨⟨b, k⟩, rfl⟩ := h1
          rw [SquareMap.sB_betaEnd, hb, hb]
        by_cases h2 : ∃ b, (slideEnd e b : M.Dart) = x
        · obtain ⟨b, rfl⟩ := h2
          rw [he, ← he !b]
          exact congrArg (fun x : M.side e => u (oldDart h x)) (sB_slideEnd_val b)
        · push Not at h2
          rw [← hplace, ← hplace, ← hd.sB (placeDart h x)]
          exact (congrArg u (slid_sB_old h h1 (h2 false).symm (h2 true).symm)).symm
      · exact (hplace x).symm.trans (hd.marked _ ((slid_marked_old h x).2 hx))
      · have := hd.corner (oldDart h x) hx
        rwa [indicator_oldDart, indicator_oldDart] at this
    refine ⟨u ∘ oldDart h, ⟨⟨hv, hz, ?_⟩, ht⟩, hu⟩
    rw [← hv.weight_comp_baseDart h hs ht, hu, hw]
  · rintro _ ⟨v, ⟨⟨hv, hz, hw⟩, ht⟩, rfl⟩
    exact ⟨hv.comp_baseDart h hs ht, hz, (hv.weight_comp_baseDart h hs ht).trans hw⟩

end FurtherProofs.BorderedSlides
