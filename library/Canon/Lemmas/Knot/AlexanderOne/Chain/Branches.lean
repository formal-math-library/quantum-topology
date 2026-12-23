/-
The branches of the movies of a system of chains and their crossings.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Common
import Canon.Lemmas.Knot.AlexanderOne.Chain.Linking
import Canon.Lemmas.Knot.AlexanderOne.Chain.SelfCrossing
import Mathlib.Analysis.Convex.Topology

/-!
# Branches of a system of chains

Each movie of a chain is run through twice, at opposite offsets: these are its two branches.  In
a generic system two branches cross only while they move and regularly, the signs adding up to
the linking number of their starts.

## Main definitions

* `Knot.AlexanderOne.Chain.ChainSystem.Branch`, with `movie`, `branchCrossings`, `IsGeneric` and
  `HasNoTriple`.

## Main results

* `Knot.AlexanderOne.Chain.ChainSystem.sum_branchCrossings`
* `Knot.AlexanderOne.Chain.ChainSystem.eventually_sum_branchCrossings_self`
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The offset of the entering (`false`) and of the leaving (`true`) branch at a time. -/
def branchOffset (e : Bool) (c : ℝ) : ℝ := if e then timeOffset c else -timeOffset c

/-- The offsets depend smoothly on time. -/
theorem contDiff_branchOffset (e : Bool) : ContDiff ℝ ∞ (branchOffset e) := by
  cases e
  · exact contDiff_timeOffset.neg
  · exact contDiff_timeOffset

/-- Offsets are at most one. -/
theorem abs_branchOffset_le (e : Bool) (c : ℝ) : |branchOffset e c| ≤ 1 := by
  obtain ⟨h0, h1⟩ := timeOffset_mem_Icc c
  cases e <;> simp [branchOffset, abs_of_nonneg h0, h1]

/-- Away from time one in absolute value the offsets are not zero. -/
theorem timeOffset_pos {c : ℝ} (h : |c| ≤ 3 / 4) : 0 < timeOffset c := by
  rcases (timeOffset_mem_Icc c).1.eq_or_lt with h0 | h0
  · have := cos_timeOffset h
    rw [← h0, mul_zero, cos_zero] at this
    rw [← this] at h
    norm_num at h
  · exact h0

/-- They are less than one there. -/
theorem timeOffset_lt_one {c : ℝ} (h : |c| ≤ 3 / 4) : timeOffset c < 1 := by
  rcases (timeOffset_mem_Icc c).2.eq_or_lt with h0 | h0
  · have := cos_timeOffset h
    rw [h0, mul_one, cos_pi] at this
    rw [← this] at h
    norm_num at h
  · exact h0

/-- The cosine of both offsets is the time. -/
theorem cos_branchOffset (e : Bool) {c : ℝ} (h : |c| ≤ 3 / 4) : cos (π * branchOffset e c) = c := by
  cases e <;> simp [branchOffset, cos_timeOffset h]

/-- The two offsets differ. -/
theorem branchOffset_injective {e e' : Bool} {c : ℝ} (h : |c| ≤ 3 / 4)
    (he : branchOffset e c = branchOffset e' c) : e = e' := by
  have := timeOffset_pos h
  cases e <;> cases e' <;> simp [branchOffset] at he ⊢ <;> linarith

/-- A vertical cylinder is convex. -/
theorem convex_cylinder (o : EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ {v | ‖flatPart (v - o)‖ ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have e : a • x + b • y - o = a • (x - o) + b • (y - o) := by
    match_scalars <;> linarith
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [e, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

namespace ChainSystem

variable (S : ChainSystem)

/-- A branch: a movie of a chain, entering or leaving. -/
abbrev Branch : Type := (Σ i : Fin S.count, Fin (S.chain i).pieces) × Bool

/-- The chain of a branch. -/
abbrev owner (B : S.Branch) : MovieChain := S.chain B.1.1

/-- The moving curve of a branch. -/
def movie (B : S.Branch) : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
  movingBranch ((S.owner B).curve B.1.2) ((S.owner B).field B.1.2) ((S.owner B).perturb B.1.2)
    (branchOffset B.2)

/-- The moving field of a branch. -/
def movieField (B : S.Branch) (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (S.owner B).field B.1.2 (moveTime c) t

/-- The crossings of two branches between the times `-1/2` and `0`; a branch meets itself only
at two different angles. -/
def branchCrossings (B B' : S.Branch) : Set (ℝ × ℝ × ℝ) :=
  {x ∈ crossings (S.movie B) (S.movie B') (-1 / 2) 0 | B ≠ B' ∨ x.2.1 ≠ x.2.2}

/-- All crossings of the branches while they move are regular. -/
def IsGeneric : Prop :=
  ∀ (B B' : S.Branch) (x : ℝ × ℝ × ℝ), x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
    (B ≠ B' ∨ (x.2.1 : Real.Angle) ≠ x.2.2) → S.movie B x.1 x.2.1 = S.movie B' x.1 x.2.2 →
    crossingDet (S.movie B) (S.movie B') x ≠ 0

/-- No three branches meet in one point while they move. -/
def HasNoTriple : Prop :=
  ∀ (B B' B'' : S.Branch) (c s t u : ℝ), c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
    (B ≠ B' ∨ (s : Real.Angle) ≠ t) → (B ≠ B'' ∨ (s : Real.Angle) ≠ u) →
    (B' ≠ B'' ∨ (t : Real.Angle) ≠ u) →
    S.movie B c s = S.movie B' c t → S.movie B c s ≠ S.movie B'' c u

/-- The movie of a branch is smooth. -/
theorem contDiff_movie (B : S.Branch) : ContDiff ℝ ∞ (uncurry (S.movie B)) :=
  contDiff_movingBranch ((S.owner B).thick B.1.2).contDiff_curve
    ((S.owner B).thick B.1.2).contDiff_field (contDiff_branchOffset B.2)

/-- The movie of a branch consists of closed curves. -/
theorem periodic_movie (B : S.Branch) (c : ℝ) : Periodic (S.movie B c) (2 * π) :=
  periodic_branch ((S.owner B).thick B.1.2) _ c

/-- The curve of a branch at one time is smooth. -/
theorem contDiff_movie_apply (B : S.Branch) (c : ℝ) : ContDiff ℝ ∞ (S.movie B c) :=
  ContDiff.comp (g := uncurry (S.movie B)) (f := fun t : ℝ => (c, t)) (S.contDiff_movie B)
    (contDiff_const.prodMk contDiff_id)

/-- The field of a branch is nowhere parallel to its velocity. -/
theorem cross_movieField_ne_zero (B : S.Branch) (c t : ℝ) :
    cross (deriv (S.movie B c) t) (S.movieField B c t) ≠ 0 := by
  exact (S.owner B).cross_ne B.1.2 c t _ (abs_branchOffset_le B.2 c)

/-- The fields of a branch are periodic. -/
theorem periodic_movieField (B : S.Branch) (c : ℝ) : Periodic (S.movieField B c) (2 * π) :=
  ((S.owner B).thick B.1.2).periodic_field _

/-- The field of a branch is smooth. -/
theorem contDiff_movieField (B : S.Branch) : ContDiff ℝ ∞ (uncurry (S.movieField B)) :=
  ((S.owner B).thick B.1.2).contDiff_field.comp
    ((contDiff_moveTime.comp contDiff_fst).prodMk contDiff_snd)

/-- The branch at times up to `-3/8`. -/
theorem movie_of_le (B : S.Branch) {c : ℝ} (hc : c ≤ -3 / 8) (t : ℝ) :
    S.movie B c t = (S.owner B).axis + circleCurve 1 t +
      (2 * (B.1.2 : ℝ) + branchOffset B.2 c) • vert := by
  rw [movie, movingBranch, branch_of_le hc, (S.owner B).curve_one, (S.owner B).field_one,
    axisCircle, add_smul]
  module

/-- Different branches, or one branch at two angles, are apart when they do not move. -/
theorem movie_ne_of_not_moving {B B' : S.Branch} {c s t : ℝ}
    (hc : c ∈ Icc (-3 / 4 : ℝ) (1 / 2)) (hmove : c ≤ -3 / 8 ∨ -1 / 8 ≤ c)
    (h : B ≠ B' ∨ (s : Real.Angle) ≠ t) : S.movie B c s ≠ S.movie B' c t := fun he => by
  have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨⟨i, p⟩, e⟩ := B
  obtain ⟨⟨j, q⟩, e'⟩ := B'
  rcases hmove with hle | hge
  · rw [S.movie_of_le _ hle, S.movie_of_le _ hle] at he
    simp only [owner] at he
    have hij : i = j := by
      by_contra hij
      have h2 := S.far i j hij
      have hf := congrArg flatPart he
      have hv : flatPart vert = 0 := by
        rw [flatPart_apply]; ext k; fin_cases k <;> simp [vert]
      simp only [map_add, map_smul, hv, smul_zero, add_zero] at hf
      rw [map_sub, show flatPart (S.chain i).axis - flatPart (S.chain j).axis =
        flatPart (circleCurve 1 t) - flatPart (circleCurve 1 s) by
          rw [sub_eq_sub_iff_add_eq_add, hf]; abel] at h2
      have h1 : ∀ u, ‖flatPart (circleCurve 1 u)‖ = 1 := fun u => by
        rw [flatPart_apply, EuclideanSpace.norm_eq]
        simp [circleCurve, Fin.sum_univ_three]
      linarith [norm_sub_le (flatPart (circleCurve 1 t)) (flatPart (circleCurve 1 s)), h1 s, h1 t]
    subst hij
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
    simp [circleCurve, vert] at e0 e1 e2
    have h0 := timeOffset_pos habs
    have h1 := timeOffset_lt_one habs
    have hb : ∀ d : Bool, -1 < branchOffset d c ∧ branchOffset d c < 1 := fun d => by
      cases d <;> simp [branchOffset] <;> constructor <;> linarith
    have hpq : p = q := by
      have hlt : (p : ℕ) < q + 1 ∧ (q : ℕ) < p + 1 := by
        constructor <;> (rify; linarith [(hb e).1, (hb e).2, (hb e').1, (hb e').2])
      exact Fin.ext (by omega)
    subst hpq
    have hee := branchOffset_injective habs (show branchOffset e c = branchOffset e' c by linarith)
    subst hee
    exact h.elim (fun h => h rfl) fun h => h (Real.Angle.cos_sin_inj e0 e1)
  · simp only [movie, owner, movingBranch, branch_of_ge hge] at he
    obtain ⟨hij, hpq, hab, hst⟩ := S.static i j p q _ _ s t (abs_branchOffset_le e c)
      (abs_branchOffset_le e' c) (by
        rw [cos_branchOffset e habs, cos_branchOffset e' habs, height_of_le hc.2,
          height_of_le hc.2, S.base_eq i j, S.slope_eq i j]) he
    subst hij
    obtain rfl := Fin.ext hpq
    obtain rfl := branchOffset_injective habs hab
    exact h.elim (fun h => h rfl) fun h => h hst

/-- Crossings of branches happen while they move. -/
theorem moving_of_crossing {B B' : S.Branch} {x : ℝ × ℝ × ℝ} (hx : x.1 ∈ Icc (-1 / 2 : ℝ) 0)
    (h : B ≠ B' ∨ (x.2.1 : Real.Angle) ≠ x.2.2)
    (he : S.movie B x.1 x.2.1 = S.movie B' x.1 x.2.2) :
    x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) := by
  by_contra hm
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
  exact S.movie_ne_of_not_moving ⟨by linarith [hx.1], by linarith [hx.2]⟩ hm h he

/-- The regularity of crossings in a generic system. -/
theorem IsGeneric.crossingDet_ne_zero {S : ChainSystem} (hg : S.IsGeneric) {B B' : S.Branch}
    {x : ℝ × ℝ × ℝ} (hx : x.1 ∈ Icc (-1 / 2 : ℝ) 0)
    (h : B ≠ B' ∨ (x.2.1 : Real.Angle) ≠ x.2.2)
    (he : S.movie B x.1 x.2.1 = S.movie B' x.1 x.2.2) :
    crossingDet (S.movie B) (S.movie B') x ≠ 0 :=
  hg B B' x (S.moving_of_crossing hx h he) h he

/-- Two branches meet finitely often. -/
theorem IsGeneric.finite_branchCrossings {S : ChainSystem} (hg : S.IsGeneric) (B B' : S.Branch) :
    (S.branchCrossings B B').Finite := by
  by_cases h : B = B'
  · subst h
    refine (finite_selfCrossings (N := S.movieField B) (S.contDiff_movie B)
      (S.contDiff_movieField B) (S.periodic_movie B)
      (fun c _ t => S.cross_movieField_ne_zero B c t)
      (fun x hx ha he => hg.crossingDet_ne_zero hx (.inr ha) he)).subset ?_
    rintro x ⟨hx, hne⟩
    exact ⟨hx, hne.resolve_left fun h => h rfl⟩
  · exact (finite_crossings (S.contDiff_movie B) (S.contDiff_movie B')
      (fun x hx he => hg.crossingDet_ne_zero hx (.inl h) he)).subset fun x hx => hx.1

/-- The linking number of two branches at time `-1/2` is zero. -/
theorem curveLinkingNumber_bottom {B B' : S.Branch} (h : B ≠ B') :
    curveLinkingNumber (S.movie B (-1 / 2)) (S.movie B' (-1 / 2)) = 0 := by
  have hs : ∀ C : S.Branch, ContDiff ℝ ∞ (S.movie C (-1 / 2)) := fun C =>
    S.contDiff_movie_apply C _
  by_cases hij : B.1.1 = B'.1.1
  · -- the two circles lie in two horizontal planes
    have hz : ∀ C : S.Branch, ∀ t, S.movie C (-1 / 2) t 2 =
        (S.owner C).axis 2 + (2 * (C.1.2 : ℝ) + branchOffset C.2 (-1 / 2)) := fun C t => by
      rw [S.movie_of_le C (by norm_num)]
      simp [circleCurve, vert]
    refine curveLinkingNumber_eq_zero_of_convex
      (K := {v | v 2 = S.movie B (-1 / 2) 0 2}) ?_ (hs B) (hs B') (S.periodic_movie B _)
      (S.periodic_movie B' _) (fun t => by simp [hz]) fun t ht => ?_
    · exact (convex_singleton _).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap
    · refine S.movie_ne_of_not_moving (c := -1 / 2) (s := t) (t := t) (by norm_num)
        (.inl (by norm_num)) (.inl h) ?_
      have e : (S.owner B).axis = (S.owner B').axis := by simp only [owner, hij]
      simp only [mem_ofPred_eq, hz, e, add_right_inj] at ht
      rw [S.movie_of_le B (by norm_num), S.movie_of_le B' (by norm_num), e, ht]
  · -- the two circles are in two vertical cylinders
    have hflat : ∀ C : S.Branch, ∀ t, ‖flatPart (S.movie C (-1 / 2) t - (S.owner C).axis)‖ = 1 :=
      fun C t => by
        rw [S.movie_of_le C (by norm_num), flatPart_apply, EuclideanSpace.norm_eq]
        simp [circleCurve, vert, Fin.sum_univ_three]
    refine curveLinkingNumber_eq_zero_of_convex
      (K := {v | ‖flatPart (v - (S.owner B).axis)‖ ≤ 1}) (convex_cylinder _) (hs B) (hs B')
      (S.periodic_movie B _) (S.periodic_movie B' _) (fun t => (hflat B t).le) fun t ht => ?_
    have h2 := S.far _ _ hij
    have hd : flatPart ((S.owner B).axis - (S.owner B').axis) =
        flatPart (S.movie B' (-1 / 2) t - (S.owner B').axis) -
          flatPart (S.movie B' (-1 / 2) t - (S.owner B).axis) := by
      rw [← map_sub]
      congr 1
      module
    change 2 < ‖flatPart ((S.owner B).axis - (S.owner B').axis)‖ at h2
    rw [hd] at h2
    have h1 := norm_sub_le (flatPart (S.movie B' (-1 / 2) t - (S.owner B').axis))
      (flatPart (S.movie B' (-1 / 2) t - (S.owner B).axis))
    have h3 : ‖flatPart (S.movie B' (-1 / 2) t - (S.owner B).axis)‖ ≤ 1 := ht
    linarith [hflat B' t]

/-- **The crossings of two different branches** add up to the linking number at time zero. -/
theorem sum_branchCrossings (hg : S.IsGeneric) {B B' : S.Branch} (h : B ≠ B') :
    ∑ x ∈ (hg.finite_branchCrossings B B').toFinset, crossingSign (S.movie B) (S.movie B') x =
      curveLinkingNumber (S.movie B 0) (S.movie B' 0) := by
  rw [sum_crossingSign (S.contDiff_movie B) (S.contDiff_movie B') (S.periodic_movie B)
    (S.periodic_movie B') (p := -1 / 2) (q := 0) (by norm_num)
    (fun s t => S.movie_ne_of_not_moving (by norm_num) (.inl (by norm_num)) (.inl h))
    (fun s t => S.movie_ne_of_not_moving (by norm_num) (.inr (by norm_num)) (.inl h))
    (fun x => by simp [branchCrossings, h]) fun x hx => ?_, S.curveLinkingNumber_bottom h, sub_zero]
  rw [Set.Finite.mem_toFinset] at hx
  exact hg.crossingDet_ne_zero hx.1.1 (.inl h) hx.1.2.2.2

/-- **The self-crossings of a branch** add up to its linking number with a small push-off along
its field at time zero. -/
theorem eventually_sum_branchCrossings_self (hg : S.IsGeneric) (B : S.Branch) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      ∑ x ∈ (hg.finite_branchCrossings B B).toFinset, crossingSign (S.movie B) (S.movie B) x =
        curveLinkingNumber (S.movie B 0) (pushed (S.movie B) (S.movieField B) δ 0) := by
  have key := eventually_sum_selfCrossings (F := S.movie B) (N := S.movieField B) (p := -1 / 2)
    (q := 0) (S := (hg.finite_branchCrossings B B).toFinset) (S.contDiff_movie B)
    (S.contDiff_movieField B) (S.periodic_movie B)
    (S.periodic_movieField B) (by norm_num)
    (fun c _ t => S.cross_movieField_ne_zero B c t)
    (fun s t hst => ⟨S.movie_ne_of_not_moving (by norm_num) (.inl (by norm_num)) (.inr hst),
      S.movie_ne_of_not_moving (by norm_num) (.inr (by norm_num)) (.inr hst)⟩)
    (fun x hx ha he => hg.crossingDet_ne_zero hx (.inr ha) he)
    (fun x => by simp [branchCrossings, selfCrossings])
  filter_upwards [key, self_mem_nhdsWithin] with δ hδ hδ0
  rw [hδ, show curveLinkingNumber (S.movie B (-1 / 2))
    (pushed (S.movie B) (S.movieField B) δ (-1 / 2)) = 0 from ?_, sub_zero]
  -- the push-off is the circle moved up by `δ`
  have hcirc : ∀ t, pushed (S.movie B) (S.movieField B) δ (-1 / 2) t =
      S.movie B (-1 / 2) t + δ • vert := fun t => by
    simp [pushed, movieField, moveTime_of_le (show (-1 / 2 : ℝ) ≤ -3 / 8 by norm_num),
      (S.owner B).field_one]
  have hs : ContDiff ℝ ∞ (S.movie B (-1 / 2)) := S.contDiff_movie_apply B _
  have hconst : ∀ t, S.movie B (-1 / 2) t 2 = S.movie B (-1 / 2) 0 2 := fun t => by
    rw [S.movie_of_le B (by norm_num), S.movie_of_le B (by norm_num)]
    simp [circleCurve, vert]
  refine curveLinkingNumber_eq_zero_of_convex (K := {v | v 2 = S.movie B (-1 / 2) 0 2}) ?_ hs ?_
    (S.periodic_movie B _) (fun t => by simp [hcirc, S.periodic_movie B _ t]) hconst fun t ht => ?_
  · exact (convex_singleton _).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap
  · rw [funext hcirc]
    exact hs.add contDiff_const
  · simp only [mem_ofPred_eq, hcirc, PiLp.add_apply, PiLp.smul_apply, hconst t] at ht
    simp [vert] at ht
    exact hδ0 ht

end ChainSystem

end Knot.AlexanderOne.Chain
