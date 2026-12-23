/-
Where the disc of a movie meets a system of chains.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.CorePairs
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscTrack

/-!
# Discs of movies against chains

A disc of a movie with the base and slope of a system of chains, a centre far from their axes and
a curve that misses their starts meets their cores only where its movie crosses a branch while
both move.  When these crossings are regular their signs add up to the linking number of the
curve with the start of the branch.

## Main results

* `Knot.AlexanderOne.Chain.DiscMovie.exists_crossing_chain`
* `Knot.AlexanderOne.Chain.DiscMovie.map_eq_point_of_crossing`
* `Knot.AlexanderOne.Chain.DiscMovie.sum_crossings_chain`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The vertical direction has no horizontal part. -/
theorem flatPart_vert : flatPart vert = 0 := by
  rw [flatPart_apply]
  ext k
  fin_cases k <;> simp [vert]

/-- The horizontal part of the unit circle. -/
theorem norm_flatPart_circleCurve (t : ℝ) : ‖flatPart (circleCurve 1 t)‖ = 1 := by
  rw [flatPart_apply, EuclideanSpace.norm_eq]
  simp [circleCurve, Fin.sum_univ_three]

/-- Points within one of two axes at horizontal distance above two differ. -/
theorem add_ne_add_of_far {o o' x y : EuclideanSpace ℝ (Fin 3)}
    (h : 2 < ‖flatPart (o - o')‖) (hx : ‖flatPart x‖ ≤ 1) (hy : ‖flatPart y‖ ≤ 1) (z : ℝ) :
    o + x ≠ o' + y + z • vert := fun he => by
  have hd : flatPart (o - o') = flatPart y - flatPart x := by
    rw [show o - o' = y + z • vert - x from by
      rw [sub_eq_iff_eq_add, ← sub_eq_zero, ← sub_eq_zero.2 he]; module, map_sub, map_add,
      map_smul, flatPart_vert, smul_zero, add_zero]
  rw [hd] at h
  linarith [norm_sub_le (flatPart y) (flatPart x)]

namespace DiscMovie

/-- The disc fits to the system: the same base and slope, a centre far from the axes, and a curve
that misses the starts of the movies at the offsets of times up to zero. -/
structure FitsSystem (D : DiscMovie) (S : ChainSystem) : Prop where
  /-- The chains have the base of the disc. -/
  base_eq : ∀ i, (S.chain i).base = D.base
  /-- and its slope. -/
  slope_eq : ∀ i, (S.chain i).slope = D.slope
  /-- The centre is far from the axes. -/
  far : ∀ i, 2 < ‖flatPart (D.centre - (S.chain i).axis)‖
  /-- The curve misses the starts. -/
  apart : ∀ i (p : Fin (S.chain i).pieces) (a s t : ℝ), 1 / 2 ≤ |a| → |a| ≤ 1 →
    D.curve 0 s ≠ (S.chain i).curve p 0 t + a • (S.chain i).field p 0 t

variable {D : DiscMovie} {S : ChainSystem}

/-- At times up to zero the offsets are at least one half. -/
theorem half_le_abs_of_cos_nonpos {a : ℝ} (h : cos (π * a) ≤ 0) : 1 / 2 ≤ |a| := by
  by_contra hlt
  push Not at hlt
  have h' := cos_pos_of_mem_Ioo (x := π * a)
    ⟨by nlinarith [pi_pos, (abs_lt.1 hlt).1], by nlinarith [pi_pos, (abs_lt.1 hlt).2]⟩
  linarith

/-- The middle branch meets no branch of the system while both do not move. -/
theorem movie_ne_of_not_moving (hS : D.FitsSystem S) {B : S.Branch} {c s t : ℝ}
    (hc : c ∈ Icc (-3 / 4 : ℝ) 0) (hmove : c ≤ -3 / 8 ∨ -1 / 8 ≤ c) :
    D.movie c s ≠ S.movie B c t := fun he => by
  rcases hmove with h | h
  · rw [D.movie_of_le h, S.movie_of_le B h] at he
    exact add_ne_add_of_far (hS.far B.1.1) (norm_flatPart_circleCurve s).le
      (norm_flatPart_circleCurve t).le _ he
  · have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [D.movie_of_ge h, ChainSystem.movie, movingBranch, branch_of_ge h] at he
    exact hS.apart B.1.1 B.1.2 _ s t
      (half_le_abs_of_cos_nonpos (by rw [cos_branchOffset B.2 habs]; exact hc.2))
      (abs_branchOffset_le B.2 c) he

/-- **Common points of a disc and a chain are crossings** of the movie of the disc with a branch
of the chain while both move. -/
theorem exists_crossing_chain (hS : D.FitsSystem S) {i : Fin S.count}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1)
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : D.map (p, 0) = (S.chain i).point (u, 0)) :
    ∃ B : S.Branch, B.1.1 = i ∧ ∃ x ∈ crossings D.movie (S.movie B) (-1 / 2) 0,
      x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) ∧ p = polarPoint (1 + D.slope * x.1) x.2.1 ∧
        S.branchPoint B x.1 x.2.2 = u := by
  have hA := D.slope_pos
  set Q := S.chain i
  set c := levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) with hcdef
  have hsnd : D.heightAt ‖p‖ = (Q.point (u, 0)).2 := by rw [← D.map_zero_snd, h]
  have hle : D.heightAt ‖p‖ ≤ D.base := by
    have := D.heightAt_mono hp
    rwa [D.heightAt_of_ge (show 1 - 15 / 32 * D.slope ≤ 1 by linarith), sub_add_cancel] at this
  have hc2 : c ≤ 1 / 2 := by
    by_contra! hgt
    linarith [Q.lt_point_zero_snd hgt, hS.base_eq i, hS.slope_eq i]
  rw [Q.point_zero_snd_of_le hc2, ← hcdef, hS.base_eq i, hS.slope_eq i] at hsnd
  have hc0 : c ≤ 0 := by
    by_contra! hgt
    nlinarith
  have hfst := congrArg Prod.fst h
  rcases le_or_gt ‖p‖ (1 - 7 / 16 * D.slope) with hcap | hcap
  · obtain ⟨a, ha0, ha1, t, hmap, hh⟩ := D.exists_cap hcap
    have hc : c ≤ -3 / 8 := by nlinarith
    rw [hmap, Q.point_zero_of_le hc] at hfst
    have hflat : ∀ x, flatPart (flatPart x) = flatPart x := fun x => by
      rw [flatPart_apply, flatPart_apply]; simp
    refine absurd hfst (add_ne_add_of_far (hS.far i) ?_ ?_ _)
    · rw [map_smul, norm_smul, norm_flatPart_circleCurve, mul_one,
        Real.norm_of_nonneg ha0]
      exact ha1
    · rw [map_smul, hflat]
      exact Q.norm_factor_smul_le u
  have htime : D.time ‖p‖ = c := by
    rw [D.heightAt_of_ge (by linarith)] at hsnd
    rw [time, div_eq_iff hA.ne']
    linarith
  obtain ⟨s, hs⟩ : ∃ s, p = polarPoint ‖p‖ s := ⟨_, (polarPoint_norm_arg p).symm⟩
  rw [hs, D.map_polarPoint hcap.le, htime] at hfst
  rcases le_or_gt c (-3 / 8) with hlow | hlow
  · rw [D.movie_of_le hlow, Q.point_zero_of_le hlow] at hfst
    refine absurd hfst (add_ne_add_of_far (hS.far i) (norm_flatPart_circleCurve s).le ?_ _)
    rw [map_smul, show flatPart (flatPart (u : EuclideanSpace ℝ (Fin 3))) =
      flatPart (u : EuclideanSpace ℝ (Fin 3)) by rw [flatPart_apply, flatPart_apply]; simp]
    exact Q.norm_factor_smul_le u
  obtain ⟨q, hq⟩ := Q.exists_near (MovieChain.abs_coord_le u) hlow.le
  rcases le_or_gt (-1 / 8) c with hhigh | hhigh
  · rw [D.movie_of_ge hhigh, Q.point_zero_of_near hq, branch_of_ge hhigh] at hfst
    refine absurd hfst (hS.apart i q _ _ _ (half_le_abs_of_cos_nonpos ?_) hq.le)
    rw [show π * (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (q : ℝ)) =
      π * Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2) - (q : ℕ) * (2 * π) by ring,
      cos_sub_nat_mul_two_pi]
    exact hc0
  have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨e, t, ht, hut⟩ := S.exists_branchPoint hq habs
  have hmov : D.movie c s = S.movie (⟨i, q⟩, e) c t := by
    have := congrArg Prod.fst (S.point_branchPoint (⟨i, q⟩, e) habs hc2 t)
    rw [hut] at this
    exact hfst.trans this
  obtain ⟨k, hk⟩ := exists_reduceAngle s
  have hper : Periodic (D.movie c) (2 * π) := periodic_branch D.thick 0 c
  refine ⟨(⟨i, q⟩, e), rfl, (c, reduceAngle s, t),
    ⟨⟨by linarith, hc0⟩, reduceAngle_mem s, ht, ?_⟩, ⟨hlow, hhigh⟩, ?_, hut⟩
  · rw [hk]
    exact (hper.int_mul k s).trans hmov
  · have e1 := D.one_add_slope_mul_time ‖p‖
    rw [htime] at e1
    rw [hk, e1]
    refine hs.trans ?_
    ext j
    fin_cases j <;> simp [polarPoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- **A crossing of the movie with a branch is a common point**, in moving time. -/
theorem map_eq_point_of_crossing (hS : D.FitsSystem S) {B : S.Branch} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ crossings D.movie (S.movie B) (-1 / 2) 0) :
    x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) ∧
      D.map (polarPoint (1 + D.slope * x.1) x.2.1, 0) =
        (S.owner B).point (S.branchPoint B x.1 x.2.2, 0) := by
  obtain ⟨hc, -, -, he⟩ := hx
  have hm : x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) := by
    by_contra hm
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
    exact movie_ne_of_not_moving hS ⟨by linarith [hc.1], hc.2⟩ hm he
  have hA := D.slope_pos
  have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  refine ⟨hm, ?_⟩
  rw [D.map_polarPoint (by nlinarith [hm.1]), S.point_branchPoint B habs (by linarith [hc.2]),
    hS.base_eq B.1.1, hS.slope_eq B.1.1, time,
    show (1 + D.slope * x.1 - 1) / D.slope = x.1 by rw [add_sub_cancel_left,
      mul_div_cancel_left₀ _ hA.ne'], he]

/-- Regular crossings of the movie with a branch are finitely many. -/
theorem finite_crossings_chain (hS : D.FitsSystem S) (B : S.Branch)
    (hreg : ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
      D.movie x.1 x.2.1 = S.movie B x.1 x.2.2 → crossingDet D.movie (S.movie B) x ≠ 0) :
    (crossings D.movie (S.movie B) (-1 / 2) 0).Finite :=
  finite_crossings D.contDiff_movie (S.contDiff_movie B) fun x hx he => hreg x (by
    by_contra hm
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
    exact movie_ne_of_not_moving hS ⟨by linarith [hx.1], hx.2⟩ hm he) he

/-- **The crossings of the movie with a branch** add up to the linking number of the curve with
the start of the branch. -/
theorem sum_crossings_chain (hS : D.FitsSystem S) (B : S.Branch)
    (hreg : ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
      D.movie x.1 x.2.1 = S.movie B x.1 x.2.2 → crossingDet D.movie (S.movie B) x ≠ 0) :
    ∑ x ∈ (finite_crossings_chain hS B hreg).toFinset, crossingSign D.movie (S.movie B) x =
      curveLinkingNumber (D.curve 0) (S.movie B 0) := by
  have hper : ∀ c, Periodic (D.movie c) (2 * π) := fun c => periodic_branch D.thick 0 c
  have hs : ∀ c, ContDiff ℝ ∞ (D.movie c) := fun c =>
    D.contDiff_movie.comp (f := fun t : ℝ => (c, t)) (contDiff_const.prodMk contDiff_id)
  rw [sum_crossingSign D.contDiff_movie (S.contDiff_movie B) hper (S.periodic_movie B)
    (p := -1 / 2) (q := 0) (by norm_num)
    (fun s t => movie_ne_of_not_moving hS (by norm_num) (.inl (by norm_num)))
    (fun s t => movie_ne_of_not_moving hS (by norm_num) (.inr (by norm_num)))
    (fun x => by simp) fun x hx => hreg x (map_eq_point_of_crossing hS
      ((Set.Finite.mem_toFinset _).1 hx)).1 ((Set.Finite.mem_toFinset _).1 hx).2.2.2,
    D.movie_of_ge (show -1 / 8 ≤ (0 : ℝ) by norm_num)]
  -- the two circles are in two vertical cylinders
  rw [show curveLinkingNumber (D.movie (-1 / 2)) (S.movie B (-1 / 2)) = 0 from ?_, sub_zero]
  refine curveLinkingNumber_eq_zero_of_convex (K := {v | ‖flatPart (v - D.centre)‖ ≤ 1})
    (convex_cylinder _) (hs _) (S.contDiff_movie_apply B _) (hper _) (S.periodic_movie B _)
    (fun t => ?_) fun t ht => ?_
  · rw [mem_ofPred_eq, D.movie_of_le (by norm_num), axisCircle, add_sub_cancel_left]
    exact (norm_flatPart_circleCurve t).le
  · rw [mem_ofPred_eq, S.movie_of_le B (by norm_num)] at ht
    exact add_ne_add_of_far (hS.far B.1.1) ht (norm_flatPart_circleCurve t).le _
      (add_sub_cancel D.centre _)

end DiscMovie

end Knot.AlexanderOne.Chain
