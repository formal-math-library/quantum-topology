/-
Circle-valued maps on surfaces whose height has few critical points apart from peaks.
-/
import Canon.Lemmas.Manifold3.EssentialLevel

/-!
# Lifting maps to the circle below peaks

Let a continuous function on a compact space have finitely many strict local maxima, the peaks, and
at all other points one piece above.  Going down from the top, every map to the circle lifts above
each level: at a peak a new piece begins, where a local lift will do.  If there is one more point,
with two pieces above, then of two maps to the circle one non-trivial combination lifts.  So a
closed orientable surface with such a function is a sphere.

## Main definitions

* `FurtherNotions.IsPeak f T x`: the point is a strict local maximum of the function on the subset.

## Main results

* `FurtherNotions.hasLift_superlevel_of_peaks`: maps lift above each level.
* `FurtherNotions.eq_zero_of_peaks`: the genus of the surface is zero.
-/

open Set Filter Topology
open Manifold3.Sweep

noncomputable section

namespace FurtherNotions

variable {X : Type*} [TopologicalSpace X]

/-- The point `x` is a strict local maximum of `f` on `T`. -/
def IsPeak (f : X → ℝ) (T : Set X) (x : X) : Prop := ∀ᶠ y in 𝓝 x, y ∈ T → y ≠ x → f y < f x

variable [CompactSpace X] [T2Space X] {f : X → ℝ}

/-- **Lifts below peaks.**  If above the level `b` there are only finitely many peaks and points
with one piece above, every map to the circle lifts there. -/
theorem hasLift_superlevel_of_peaks (hf : Continuous f) {c : X → Circle} (hc : Continuous c)
    (D : Finset X) (hD : ∀ x ∈ D, IsPeak f univ x) {b : ℝ}
    (hb : ∀ x, b < f x → x ∉ D → HasOnePiece f x ∧ x ∈ closure {y | f x < f y}) :
    HasLift c {y | b < f y} := by
  classical
  induction hn : (D.filter fun x => b < f x).card using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rcases (D.filter fun x => b < f x).eq_empty_or_nonempty with he | hne
    · -- there is nothing above the level
      suffices h : {y | b < f y} = ∅ by
        rw [h]
        exact ⟨0, by simp, by simp⟩
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hf.continuousOn
      have hmax : ∀ y, f y ≤ f m := fun y => hm (mem_univ y)
      have hbm : b < f m := lt_of_lt_of_le hx (hmax x)
      obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨m, (hb m hbm fun h => Finset.notMem_empty m
        (he ▸ Finset.mem_filter.2 ⟨h, hbm⟩)).2⟩
      exact not_lt.2 (hmax y) hy
    · obtain ⟨x₁, hx₁, hmin⟩ := (D.filter fun x => b < f x).exists_min_image f hne
      obtain ⟨hx₁D, hbx₁⟩ := Finset.mem_filter.1 hx₁
      set T := f x₁ with hT
      obtain ⟨L, hL, hLe⟩ := ih (D.filter fun x => T < f x).card (hn ▸ Finset.card_lt_card
        ⟨fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
          hbx₁.trans (Finset.mem_filter.1 hx).2⟩,
          fun h => lt_irrefl T (Finset.mem_filter.1 (h hx₁)).2⟩)
        (fun x hx => hb x (hbx₁.trans hx)) rfl
      have hloc : ∀ x, f x = T → ∃ (N : Set X) (φ : X → ℝ), IsOpen N ∧ x ∈ N ∧ ContinuousOn φ N ∧
          (∀ y ∈ N, Circle.exp (φ y) = c y) ∧ EqOn φ L (N ∩ {y | T < f y}) := fun x hx => by
        by_cases hxD : x ∈ D
        · obtain ⟨U, φ, hU, hxU, hφ, hφe⟩ := exists_local_lift hc x
          obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hD x hxD)
          refine ⟨U ∩ V, φ, hU.inter hVo, ⟨hxU, hxV⟩, hφ.mono inter_subset_left,
            fun y hy => hφe y hy.1, fun y hy => ?_⟩
          have h1 : T < f y := hy.2
          rcases eq_or_ne y x with rfl | hyx
          · exact absurd hx h1.ne'
          · exact absurd (hV y hy.1.2 (mem_univ y) hyx) (not_lt.2 (hx ▸ h1.le))
        · have h := (hb x (hx ▸ hbx₁) hxD).1.exists_agree hc (L := L) (hx ▸ hL) (hx ▸ hLe)
          rwa [hx] at h
      have hlev : ∀ x, f x = T → ∀ᶠ y in 𝓝 x, f y = T → y ∈ closure {z | T < f z} ∨ y = x := by
        intro x hx
        by_cases hxD : x ∈ D
        · filter_upwards [hD x hxD] with y hy hyT
          by_cases hyx : y = x
          · exact Or.inr hyx
          · exact absurd (hy (mem_univ y) hyx) (not_lt.2 (hx.trans hyT.symm).le)
        · filter_upwards [D.finite_toSet.isClosed.isOpen_compl.mem_nhds hxD] with y hy hyT
          have h := (hb y (hyT ▸ hbx₁) hy).2
          rw [hyT] at h
          exact Or.inl h
      obtain ⟨T', g, hT', hg, hge, -⟩ := exists_lift_below hf hc hL hLe hloc hlev
      obtain ⟨g', hg', hge', -⟩ := exists_lift_superlevel_of_regular hf hc (le_max_right T' b)
        (fun x h1 h2 => hb x h1 fun h => absurd (hmin x (Finset.mem_filter.2 ⟨h, h1⟩))
          (not_le.2 (h2.trans_lt (max_lt hT' hbx₁))))
        (hg.mono fun y hy => lt_of_le_of_lt (le_max_left T' b) hy)
        fun y hy => hge y (lt_of_le_of_lt (le_max_left T' b) hy)
      exact ⟨g', hg', hge'⟩

/-- **A closed orientable surface is a sphere** if a function on it has finitely many peaks, all of
them above a level above which there are only peaks and points with one piece above, and at most one
more point that has not one piece above. -/
theorem eq_zero_of_peaks (hf : Continuous f) {g : ℕ} (hT : Surface.IsOfType X g 0 0)
    (D C : Finset X)
    (hD : ∀ x ∈ D, IsPeak f univ x) (hC : ∀ x ∈ C, HasTwoPieces f x) (hC1 : C.card ≤ 1) {b : ℝ}
    (hb : ∀ x, b < f x → x ∉ D → HasOnePiece f x ∧ x ∈ closure {y | f x < f y})
    (hb' : ∀ x, f x ≤ b → x ∉ C → HasOnePiece f x ∧ x ∈ closure {y | f x < f y}) : g = 0 := by
  classical
  by_contra hg
  obtain ⟨e, he, hind⟩ := Manifold3.exists_independent_maps (Nat.one_le_iff_ne_zero.2 hg) hT
  obtain ⟨lo, hlo⟩ := (isCompact_range hf).bddBelow
  choose L hL hLe using fun j => hasLift_superlevel_of_peaks hf (he j) D hD hb
  have hsingle : ∀ j : Fin 2, combination e (Pi.single j 1) = e j := fun j => funext fun x => by
    rw [combination, Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (by simp), Pi.single_eq_same, zpow_one]
  obtain ⟨n, l, hn, hl, -⟩ := exists_lifts_superlevel hf he C hC
    (show min b lo - 1 ≤ b by linarith [min_le_left b lo]) (fun x hx _ h => hb' x h hx) (d := 1)
    ((Finset.card_filter_le _ _).trans hC1)
    ⟨fun i => Pi.single i 1, L, by simpa using Pi.linearIndependent_single_one (Fin 2) ℤ,
      fun i => ⟨hL i, fun y hy => (hLe i y hy).trans (congrFun (hsingle i) y).symm⟩,
      fun x hx => hx.elim⟩
  have hall : ∀ x, min b lo - 1 < f x := fun x => by
    linarith [min_le_right b lo, hlo (mem_range_self x)]
  exact hind (n 0) (hn.ne_zero 0)
    ⟨l 0, (hl 0).1.mono fun x _ => hall x, fun x _ => (hl 0).2 x (hall x)⟩

end FurtherNotions
