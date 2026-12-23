/-
Domains from and to old generators after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Strip

/-!
# Domains from and to old generators after a slide

Between an old generator and one with a point on the parallel each domain of index one contains one
of the two bigons of the slide.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.ncard_old`: the domains between old generators.
* `FurtherProofs.BorderedSlides.IsTipSite.ncard_left`, `ncard_right`: those between an old one and
  another.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ} {i j n : ℕ}

/-! ### Points on the parallel and on the circle -/

section

variable (h : (bare M).CanSlide t e) {F : Set (slid h).Dart}

/-- The point of a generator on the parallel. -/
theorem HasPoints.sum_parallel (hF : IsTuple (slidCurves h C) F) (hp : HasPoints h F i j)
    (hn : n ≤ circleLength e) : (∑ l ∈ Finset.range n, F.indicator 1
      ((turn (slid h) ^ l) (newDart h (slideEnd e false) true)) : ℤ) = if i < n then 1 else 0 := by
  refine hF.sum_indicator (N := circleLength e) (fun i hi j hj hij => ?_) hp.lt₁ ?_ hn
  · rw [turn_pow_strip h hi, turn_pow_strip h hj] at hij
    exact eq_of_turn_pow_circle i hi j hj (congrArg (baseDart h) hij)
  · rw [turn_pow_strip h hp.lt₁]
    exact hp.mem₁

/-- Old generators have no point on the parallel. -/
theorem sum_parallel_oldDart (X : Set M.Dart) (hn : n ≤ circleLength e) :
    (∑ l ∈ Finset.range n, (oldDart h '' X).indicator 1
      ((turn (slid h) ^ l) (newDart h (slideEnd e false) true)) : ℤ) = 0 :=
  Finset.sum_eq_zero fun l hl => by
    rw [turn_pow_strip h ((Finset.mem_range.1 hl).trans_le hn), indicator_newDart]

end

namespace IsTipSite

variable (hs : IsTipSite C t e) (hsign : dartSign e = -1) {X Y : Set M.Dart}
  {F : Set (slid hs.canSlide).Dart} {σ : Type} {z : σ → M.Dart} (f : σ → ℤ) {c : ℤ} (hc : c ≤ 4)
include hsign hc

/-- **The domains between old generators** avoid both bigons. -/
theorem ncard_old (hX : IsTuple C X) (hY : IsTuple C Y) :
    (rigid (slidCurves hs.canSlide C).free (fun j => oldDart hs.canSlide (z j)) f c
      (oldDart hs.canSlide '' X) (oldDart hs.canSlide '' Y)).ncard =
        {v ∈ rigid C.free z f c X Y | v t = 0}.ncard := by
  have hY' := (isTuple_oldDart_iff hs.canSlide).2 hY
  refine ncard_rigid_old hs.canSlide hs z f c X Y fun u ⟨hu, _, hw⟩ => ?_
  have h1 := hs.gap hu hsign
  rw [sum_parallel_oldDart _ _ le_rfl, sum_parallel_oldDart _ _ le_rfl, sub_zero, add_zero] at h1
  rw [h1, and_self]
  by_contra h2
  obtain ⟨-, n, hn, hXY, -⟩ := (hs.isTip_left hsign).exists_band (isNiceMap_slidCurves hs)
    ((isTuple_oldDart_iff _).2 hX) hY' hu (hw.trans_le hc) h2
  obtain ⟨k, -, -, -, -, x, -, hx⟩ := hs.exists_left hsign hY' ⟨n, hn, hXY⟩
  exact Sum.inl_ne_inr hx

variable (hz : ∀ j, z j ∉ C.free) (hF : IsTuple (slidCurves hs.canSlide C) F)
  (hp : HasPoints hs.canSlide F i j)
include hz hF hp

open Classical in
/-- **The domains from an old generator** contain the first bigon. -/
theorem ncard_left (hX : IsTuple C X) :
    (rigid (slidCurves hs.canSlide C).free (fun j => oldDart hs.canSlide (z j)) f c
      (oldDart hs.canSlide '' X) F).ncard = if (f = 0 ∧ c = 4) ∧
        Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X) F then 1 else 0 := by
  rw [← (hs.isTip_left hsign).ncard_rigid (isNiceMap_slidCurves hs)
    ((isTuple_oldDart_iff _).2 hX) hF (z := fun j => oldDart hs.canSlide (z j)) hz f hc]
  refine congrArg _ (Set.sep_eq_self_iff_mem_true.2 fun u ⟨hu, _⟩ => ?_).symm
  have h1 := hs.gap hu hsign
  rw [sum_parallel_oldDart _ _ le_rfl, hp.sum_parallel _ hF le_rfl, if_pos hp.lt₁] at h1
  have := hu.nonneg (oldDart hs.canSlide t)
  omega

open Classical in
/-- **The domains to an old generator** contain the second bigon. -/
theorem ncard_right (hY : IsTuple C Y) :
    (rigid (slidCurves hs.canSlide C).free (fun j => oldDart hs.canSlide (z j)) f c
      F (oldDart hs.canSlide '' Y)).ncard = if (f = 0 ∧ c = 4) ∧
        Joins (newDart hs.canSlide (slideEnd e true) false) F (oldDart hs.canSlide '' Y)
          then 1 else 0 := by
  rw [← (hs.isTip_right hsign).ncard_rigid (isNiceMap_slidCurves hs) hF
    ((isTuple_oldDart_iff _).2 hY) (z := fun j => oldDart hs.canSlide (z j)) hz f hc]
  refine congrArg _ (Set.sep_eq_self_iff_mem_true.2 fun u ⟨hu, _⟩ => ?_).symm
  have h1 := hs.gap hu hsign
  rw [sum_parallel_oldDart _ _ le_rfl, hp.sum_parallel _ hF le_rfl, if_pos hp.lt₁] at h1
  have h2 := hu.nonneg (oldDart hs.canSlide (M.sB t))
  rw [← hu.sB, sB_slideEnd]
  show u (oldDart hs.canSlide t) ≠ 0
  omega

end IsTipSite

end FurtherProofs.BorderedSlides
