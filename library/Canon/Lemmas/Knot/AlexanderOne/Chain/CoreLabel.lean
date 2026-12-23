/-
The tops of a chain below a point of its sphere.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.CorePairs

/-!
# The number of tops below a point

The tops of a chain are the circles of its sphere at the levels `2 p`, where the time is one.  The
number of them below a point is locally constant off them, and near the top `p` it is `p` below
and `p + 1` above.

## Main definitions

* `Knot.AlexanderOne.Chain.MovieChain.topsBelow`

## Main results

* `Knot.AlexanderOne.Chain.MovieChain.topsBelow_eq_of_near`
* `Knot.AlexanderOne.Chain.MovieChain.eventually_topsBelow_eq`
* `Knot.AlexanderOne.Chain.ChainSystem.eventually_topsBelow_branchPoint`
-/

open Set Filter Topology Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

namespace MovieChain

variable (Q : MovieChain)

/-- The third coordinate read as a level, as a function on the sphere. -/
def coreLevel (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)

/-- The level is continuous. -/
theorem continuous_coreLevel : Continuous Q.coreLevel :=
  Q.continuous_level.comp (continuous_id.prodMk (continuous_const (y := 0)))

open scoped Classical in
/-- The number of tops below a point of the sphere. -/
def topsBelow (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Fin (Q.pieces + 1) :=
  ⟨(Finset.univ.filter fun p : Fin Q.pieces => 2 * (p : ℝ) < Q.coreLevel u).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin _).le)⟩

/-- Near the top `p` the tops below are `p` up to it and `p + 1` beyond. -/
theorem topsBelow_eq_of_near {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {p : Fin Q.pieces}
    (hp : |Q.coreLevel u - 2 * (p : ℝ)| < 1) :
    Q.topsBelow u = if 2 * (p : ℝ) < Q.coreLevel u then p.succ else p.castSucc := by
  classical
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  refine Fin.ext ?_
  split_ifs with h
  · have e : (Finset.univ.filter fun q : Fin Q.pieces => 2 * (q : ℝ) < Q.coreLevel u) =
        Finset.Iic p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      refine ⟨fun hq => not_lt.1 fun hlt => ?_, fun hq => ?_⟩
      · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hlt
        linarith
      · have : (q : ℝ) ≤ p := by exact_mod_cast hq
        linarith
    simp [topsBelow, e, Fin.card_Iic]
  · have e : (Finset.univ.filter fun q : Fin Q.pieces => 2 * (q : ℝ) < Q.coreLevel u) =
        Finset.Iio p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      refine ⟨fun hq => not_le.1 fun hle => ?_, fun hq => ?_⟩
      · have : (p : ℝ) ≤ q := by exact_mod_cast hle
        linarith
      · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hq
        linarith
    simp [topsBelow, e, Fin.card_Iio]

/-- Off the tops the number of tops below is locally constant. -/
theorem eventually_topsBelow_eq {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : ∀ p : Fin Q.pieces, Q.coreLevel u ≠ 2 * (p : ℝ)) :
    ∀ᶠ v in 𝓝 u, (∀ p : Fin Q.pieces, Q.coreLevel v ≠ 2 * (p : ℝ)) ∧
      Q.topsBelow v = Q.topsBelow u := by
  classical
  have h : ∀ᶠ v in 𝓝 u, ∀ p : Fin Q.pieces, Q.coreLevel v ≠ 2 * (p : ℝ) ∧
      (2 * (p : ℝ) < Q.coreLevel v ↔ 2 * (p : ℝ) < Q.coreLevel u) := by
    refine eventually_all.2 fun p => ?_
    rcases lt_or_gt_of_ne (hu p) with h | h
    · filter_upwards [Q.continuous_coreLevel.continuousAt.eventually (gt_mem_nhds h)] with v hv
      exact ⟨hv.ne, iff_of_false (not_lt.2 hv.le) (not_lt.2 h.le)⟩
    · filter_upwards [Q.continuous_coreLevel.continuousAt.eventually (lt_mem_nhds h)] with v hv
      exact ⟨hv.ne', iff_of_true hv h⟩
  filter_upwards [h] with v hv
  refine ⟨fun p => (hv p).1, Fin.ext ?_⟩
  simp only [topsBelow]
  exact congrArg Finset.card (Finset.filter_congr fun p _ => (hv p).2)

end MovieChain

/-- Near the point of a branch the tops below are those below its movie, and the top of the movie
too when the branch leaves it. -/
theorem ChainSystem.eventually_topsBelow_branchPoint (S : ChainSystem) (B : S.Branch) {c : ℝ}
    (hc : |c| ≤ 3 / 4) (t : ℝ) :
    ∀ᶠ u in 𝓝 (S.branchPoint B c t),
      (∀ q : Fin (S.owner B).pieces, (S.owner B).coreLevel u ≠ 2 * (q : ℝ)) ∧
        (S.owner B).topsBelow u = if B.2 then B.1.2.succ else B.1.2.castSucc := by
  have hz : (S.owner B).coreLevel (S.branchPoint B c t) =
      2 * (B.1.2 : ℝ) + branchOffset B.2 c := by
    rw [MovieChain.coreLevel, show ((S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)) 2) =
      S.branchCoord B c by simp [branchPoint, sphereAngle], S.level_branchCoord]
  have h0 := timeOffset_pos hc
  have hnear : |(S.owner B).coreLevel (S.branchPoint B c t) - 2 * (B.1.2 : ℝ)| < 1 :=
    S.abs_level_branchPoint B hc t
  have hne : ∀ q : Fin (S.owner B).pieces,
      (S.owner B).coreLevel (S.branchPoint B c t) ≠ 2 * (q : ℝ) := by
    intro q hq
    obtain rfl : q = B.1.2 := (S.owner B).eq_of_near
      (by rw [hq, sub_self, abs_zero]; exact one_pos) hnear
    rw [hz] at hq
    cases hd : B.2 <;> simp [hd, branchOffset] at hq <;> linarith
  refine ((S.owner B).eventually_topsBelow_eq hne).mono fun u hu => ⟨hu.1, hu.2.trans ?_⟩
  rw [(S.owner B).topsBelow_eq_of_near hnear, hz]
  cases hd : B.2 <;> simp [branchOffset, h0, h0.le]

end Knot.AlexanderOne.Chain
