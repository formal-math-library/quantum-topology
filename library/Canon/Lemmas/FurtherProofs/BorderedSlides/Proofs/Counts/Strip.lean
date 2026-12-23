/-
The strip between a circle and its parallel.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SlidJoins

/-!
# The strip between a circle and its parallel

The drop of a domain across the parallel changes at the points of the two generators.  So the values
of a domain at the two bigons of a slide differ by the numbers of these points.

## Main results

* `FurtherProofs.BorderedSlides.turn_pow_strip`: the squares of the strip.
* `FurtherProofs.BorderedSlides.IsDomain.drop_turn_pow_sum`: the drop along a side.
* `FurtherProofs.BorderedSlides.IsTipSite.gap`: the values at the two bigons.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}

/-! ### Drops along a side -/

section

variable {a : M.Dart} {F X Y : Set M.Dart} {v : M.Dart → ℤ} {n : ℕ}

/-- **The drop along a side** changes at the points of the generators. -/
theorem IsDomain.drop_turn_pow_sum (hv : IsDomain F X Y v) (hF : ∀ i < n, (turn M ^ i) a ∈ F) :
    v ((turn M ^ n) a) - v (M.fB ((turn M ^ n) a)) = v a - v (M.fB a) - dartSign a *
      (∑ i ∈ Finset.range n, X.indicator 1 ((turn M ^ i) a) -
        ∑ i ∈ Finset.range n, Y.indicator 1 ((turn M ^ i) a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hv.drop_turn ((turn M ^ n) a)
    rw [ih fun i hi => hF i (by omega), hv.corner _ (hF n (by omega)), dartSign_turn_pow,
      ← Equiv.Perm.mul_apply, ← pow_succ'] at h1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- The values around a crossing, along the side. -/
theorem IsDomain.around_eq (hv : IsDomain F X Y v) (d : M.Dart) :
    around v d = v d + v (turn M d) + v (M.fB d) + v (M.fB (turn M d)) := by
  rw [around, turn_apply, hv.sB, ← M.sB_fB, hv.sB, M.fA_fB]

/-- The point of a generator along a side. -/
theorem IsTuple.sum_indicator (hX : IsTuple C X) {N j : ℕ}
    (hN : ∀ i < N, ∀ j < N, (turn M ^ i) a = (turn M ^ j) a → i = j) (hj : j < N)
    (h : (turn M ^ j) a ∈ X) (hn : n ≤ N) :
    (∑ i ∈ Finset.range n, X.indicator 1 ((turn M ^ i) a) : ℤ) = if j < n then 1 else 0 := by
  classical
  have h1 : ∀ i ∈ Finset.range n, (X.indicator 1 ((turn M ^ i) a) : ℤ) = if i = j then 1 else 0 :=
    fun i hi => by
      rw [Finset.mem_range] at hi
      split_ifs with hij
      · rw [hij, Set.indicator_of_mem h, Pi.one_apply]
      · exact Set.indicator_of_notMem (fun h' =>
          hij (hN i (by omega) j hj ((hX.eq_of_turn_mem h i).1 h'))) _
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp

end

/-! ### The darts of the strip -/

/-- The darts round the circle are different. -/
theorem eq_of_turn_pow_circle : ∀ i < circleLength e, ∀ j < circleLength e,
    (turn M ^ i) e = (turn M ^ j) e → i = j := fun _ hi _ hj h =>
  eq_of_atCrossing hi hj (.inl h.symm)

variable (h : (bare M).CanSlide t e)

/-- **The squares of the strip** between the parallel and the circle. -/
theorem turn_pow_strip {i : ℕ} (hi : i < circleLength e) :
    (turn (slid h) ^ i) (newDart h (slideEnd e false) true) = newDart h (circleDart e i) true :=
  turn_pow_new h false true fun j hj hc => absurd
    (eq_of_turn_pow_circle (e := e) (j + 1) (by omega) 0 (by omega) hc) j.succ_ne_zero

/-- The strip ends at the gap. -/
theorem turn_pow_circleLength : (turn (slid h) ^ circleLength e)
    (newDart h (slideEnd e false) true) = oldDart h (M.fB t) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (circleLength_pos e)
  have h1 : (turn M ^ circleLength e) e = e := by
    rw [← circleDart_mod, Nat.mod_self]
    rfl
  have h2 : (⟨M.fA (circleDart e n), (fA_mem_side e).2 (circleDart e n).2⟩ : M.side e) =
      slideEnd e true := by
    refine Subtype.ext (M.sB_injective ?_)
    rw [hn, pow_succ', Equiv.Perm.mul_apply, turn_apply] at h1
    exact h1.trans (M.sB_sB e).symm
  rw [hn, pow_succ', Equiv.Perm.mul_apply, turn_pow_strip h (by omega), turn_apply, fA_newDart, h2,
    sB_slideEnd]
  rfl

namespace IsTipSite

variable (hs : IsTipSite C t e) {F G : Set (slid hs.canSlide).Dart}
  {u : (slid hs.canSlide).Dart → ℤ} (hu : IsDomain (slidCurves hs.canSlide C).free F G u)
include hu

/-- The values of a domain at the gap. -/
theorem gap_eq_zero : u (newDart hs.canSlide (slideEnd e false) true) = 0 ∧
    u (oldDart hs.canSlide (M.fB t)) = 0 ∧ u (oldDart hs.canSlide e) = 0 := by
  have h1 : u (newDart hs.canSlide (slideEnd e false) true) = 0 := by
    rw [← hu.sB, sB_slideEnd]
    exact hu.marked _ (marked_betaEnd hs.canSlide hs.marked_beyond false).2
  refine ⟨h1, hu.marked _ (marked_betaEnd hs.canSlide hs.marked_beyond true).2, ?_⟩
  rw [← h1, ← hu.sA (newDart hs.canSlide _ true), sA_newDart_true]
  rfl

/-- **The values at the two bigons** differ by the numbers of points on the parallel. -/
theorem gap (hsign : dartSign e = -1) : u (oldDart hs.canSlide t) =
    u (oldDart hs.canSlide (M.sB t)) +
      (∑ i ∈ Finset.range (circleLength e), F.indicator 1
        ((turn (slid hs.canSlide) ^ i) (newDart hs.canSlide (slideEnd e false) true)) -
      ∑ i ∈ Finset.range (circleLength e), G.indicator 1
        ((turn (slid hs.canSlide) ^ i) (newDart hs.canSlide (slideEnd e false) true))) := by
  have h1 := hu.drop_turn_pow_sum (a := newDart hs.canSlide (slideEnd e false) true)
    (n := circleLength e) fun i hi => by
      rw [turn_pow_strip _ hi]
      exact hs.free _ (beta_of_mem_side C (circleDart e i).2)
  have h2 : u (newDart hs.canSlide (slideEnd e false) false) =
      u (oldDart hs.canSlide (M.sB t)) := by
    rw [← hu.sB, sB_slideEnd]
    rfl
  have h3 : dartSign (slideEnd e false : M.Dart) = -1 := hsign
  rw [turn_pow_circleLength, fB_oldDart, M.fB_fB, fB_newDart, Bool.not_true, h2,
    (hs.gap_eq_zero hu).1, (hs.gap_eq_zero hu).2.1, dartSign_newDart_true, h3] at h1
  linarith

end IsTipSite

end FurtherProofs.BorderedSlides
