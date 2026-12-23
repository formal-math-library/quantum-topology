/-
Moving the drawing of a framed link away from the vertical lines below standing feet.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.RadialPush
import Canon.Lemmas.Manifold.SupportedFamilyUnion
import Canon.Lemmas.FurtherNotions.KirbyFullness.Lift

/-!
# Clearing the space below the feet

A foot of a handle above the floor leaves room below it, and strands of the drawing may pass there.
If the drawing misses one vertical line close to the axis of the foot, a horizontal isotopy which
pushes away from this line clears the room, and it rests on the balls of all feet.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footHeight`: the heights of the feet of a handlebody in standard
  position: the first `n` feet have their middle on the floor, the others at height `1 / 2`.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_clearing`: clearing the room below one foot.
* `FurtherNotions.RelativeHandlebody.IsRadial.exists_isFanned`: clearing the room below all feet.
-/

open Set Function Metric Topology Filter Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The first two coordinates of a point of space. -/
def planar (p : Space) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0, p 1]

/-- The point of space over a point of the plane. -/
def over (q : EuclideanSpace ℝ (Fin 2) × ℝ) : Space :=
  !₂[q.1 0, q.1 1, q.2]

/-- The projection to the plane is smooth. -/
theorem contDiff_planar : ContDiff ℝ ∞ planar := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i => by fun_prop
  fin_cases i
  exacts [h 0, h 1]

/-- The point of space depends smoothly on its projection and its height. -/
theorem contDiff_over : ContDiff ℝ ∞ over := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × ℝ => q.1 i := fun i => by
    fun_prop
  fin_cases i
  exacts [h 0, h 1, contDiff_snd]

/-- A point lies over its projection, at its height. -/
theorem over_planar (p : Space) : over (planar p, p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- The projection of the point over a point of the plane is this point. -/
theorem planar_over (q : EuclideanSpace ℝ (Fin 2) × ℝ) : planar (over q) = q.1 := by
  ext i
  fin_cases i <;> rfl

/-- The horizontal isotopy which pushes away from a vertical line. -/
theorem exists_horizontalPush (w : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : ℝ → Space → Space, IsSupportedFamily univ F ∧
      (∀ u p, 9 / 20 < p 2 ∨ 9 / 20 < ‖planar p - w‖ → F u p = p) ∧
      (∀ u p, F u p 2 = p 2) ∧ (∀ u p, ‖planar p - w‖ ≤ ‖planar (F u p) - w‖) ∧
      (∀ u p, ‖planar p - w‖ ≤ 9 / 20 → ‖planar (F u p) - w‖ ≤ 9 / 20) ∧
      ∀ p, 0 < p 2 → p 2 ≤ 7 / 20 → ρ ≤ ‖planar p - w‖ → 9 / 25 < ‖planar (F 1 p) - w‖ := by
  have hs : 0 < min 1 ρ := lt_min one_pos hρ
  obtain ⟨T, S, hT, hS, hST, hTS, hT0, hTid, hT2, hTa, hT1⟩ :=
    FurtherTheory.TwoHandle.exists_push w (s := min 1 ρ) (r := 9 / 25) (R := 9 / 20) (c := 7 / 20)
      (c' := 9 / 20) hs (min_le_left _ _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsm : ∀ G : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ (uncurry fun u p => over (G (u, planar p, p 2))) := by
    intro G hG
    have h2 : ContDiff ℝ ∞ fun q : ℝ × Space => q.2 2 := by fun_prop
    exact contDiff_over.comp (hG.comp
      (contDiff_fst.prodMk ((contDiff_planar.comp contDiff_snd).prodMk h2)))
  have hid : ∀ u p, 9 / 20 < p 2 ∨ 9 / 20 < ‖planar p - w‖ →
      over (T (u, planar p, p 2)) = p := by
    intro u p hp
    rw [hTid u (planar p, p 2), over_planar]
    rintro ⟨h1, h2⟩
    rw [mem_closedBall, dist_eq_norm] at h1
    rcases hp with hp | hp
    exacts [absurd h2.2 (not_le.2 hp), absurd h1 (not_le.2 hp)]
  have hout : ∀ u p, ‖planar p - w‖ ≤ ‖(T (u, planar p, p 2)).1 - w‖ := by
    intro u p
    obtain ⟨a, ha, h⟩ := hTa u (planar p, p 2)
    rw [h, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) ha
  have hinv : ∀ (A B : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      (∀ u q, A (u, B (u, q)) = q) → ∀ u (p : Space),
      over (A (u, planar (over (B (u, planar p, p 2))),
        over (B (u, planar p, p 2)) 2)) = p := by
    intro A B hAB u p
    have h : (planar (over (B (u, planar p, p 2))), over (B (u, planar p, p 2)) 2) =
        B (u, planar p, p 2) := Prod.ext (planar_over _) rfl
    rw [h, hAB, over_planar]
  refine ⟨fun u p => over (T (u, planar p, p 2)), ⟨hsm T hT, fun p => ?_,
    ⟨fun u p => over (S (u, planar p, p 2)), hsm S hS,
      fun u p => ⟨hinv S T hST u p, hinv T S hTS u p⟩⟩,
    over '' (closedBall w (9 / 20) ×ˢ Icc (-(9 / 20)) (9 / 20)),
    ((isCompact_closedBall _ _).prod isCompact_Icc).image contDiff_over.continuous, subset_univ _,
    fun u p hp => ?_⟩, hid, fun u p => hT2 u (planar p, p 2), fun u p => ?_, fun u p hp => ?_,
    fun p h0 h1 hp => ?_⟩
  · exact (congrArg over (hT0 _)).trans (over_planar p)
  · exact (congrArg over (hTid u (planar p, p 2) fun h => hp ⟨_, h, over_planar p⟩)).trans
      (over_planar p)
  · rw [planar_over]
    exact hout u p
  · by_contra hlt
    have h := hid u _ (Or.inr (not_le.1 hlt))
    have h' := hinv S T hST u (over (T (u, planar p, p 2)))
    rw [h, hinv S T hST u p] at h'
    exact hlt ((congrArg (fun x => ‖planar x - w‖) h'.symm).trans_le hp)
  · rw [planar_over]
    refine hT1 (planar p, p 2) (abs_le.2 ⟨by linarith, h1⟩) (lt_of_lt_of_le ?_ hp)
    have := min_le_right 1 ρ
    linarith

/-- The middle of the foot number `j`, seen from above. -/
def footPoint (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[j + 1 / 2, 0]

/-- The horizontal distance from the axis of a foot, in coordinates. -/
theorem norm_planar_sub_footPoint_sq (j : ℕ) (p : Space) :
    ‖planar p - footPoint j‖ ^ 2 = (p 0 - (j + 1 / 2)) ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [planar, footPoint]

/-- The square distance from the middle of a foot is that from its axis plus that of the heights. -/
theorem distSq_eq (j : ℕ) (c : ℝ) (p : Space) :
    distSq j c p = ‖planar p - footPoint j‖ ^ 2 + (p 2 - c) ^ 2 := by
  rw [norm_planar_sub_footPoint_sq, distSq]

/-- **Clearing the space below a foot.**  A compact set which near the foot lies above its middle
and which misses a vertical line close to the axis of the foot may be moved away from below the
foot. -/
theorem exists_clearing (j : ℕ) {K : Set Space} (hK : IsCompact K) (hpos : ∀ p ∈ K, 0 < p 2)
    (hfan : ∀ p ∈ K, distSq j (1 / 2) p < 49 / 256 → 1 / 2 < p 2) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ‖w - footPoint j‖ ≤ 1 / 100) {ρ : ℝ} (hρ : 0 < ρ)
    (hoff : ∀ p ∈ K, p 2 ≤ 1 / 2 → ρ ≤ ‖planar p - w‖) :
    ∃ Θ : ℝ → Space → Space,
      IsSupportedFamily {p : Space | |p 0 - (j + 1 / 2)| < 1 / 2 ∧ 0 < p 2 ∧ p 2 < 1 / 2} Θ ∧
      (∀ t p, distSq j (1 / 2) p ≤ 1 / 16 → Θ t p = p) ∧
      ∀ p ∈ K, p 2 < 1 / 2 → Θ 1 p 2 = p 2 ∧ 17 / 100 ≤ distSq j (1 / 2) (Θ 1 p) ∧
        1 / 16 < (Θ 1 p 0 - (j + 1 / 2)) ^ 2 + Θ 1 p 1 ^ 2 := by
  obtain ⟨F, hF, hid, h2, hout, hin, h1⟩ := exists_horizontalPush w hρ
  have htri : ∀ p, ‖planar p - footPoint j‖ ≤ ‖planar p - w‖ + 1 / 100 := fun p =>
    (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (by linarith)
  have htri' : ∀ p, ‖planar p - w‖ ≤ ‖planar p - footPoint j‖ + 1 / 100 := fun p =>
    (norm_sub_le_norm_sub_add_norm_sub _ (footPoint j) _).trans
      (by linarith [norm_sub_rev w (footPoint j)])
  have key : ∀ u p, 49 / 256 ≤ distSq j (1 / 2) p → 17 / 100 ≤ distSq j (1 / 2) (F u p) := by
    intro u p hp
    have h3 := (htri p).trans (add_le_add_left ((hout u p).trans (htri' (F u p))) _)
    rw [distSq_eq] at hp ⊢
    rw [h2]
    have h4 := norm_nonneg (planar (F u p) - footPoint j)
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rcases le_total (9 / 20) ‖planar (F u p) - footPoint j‖ with h6 | h6 <;> nlinarith
  have hlow : ∀ p ∈ K, p 2 ≤ 1 / 2 → 49 / 256 ≤ distSq j (1 / 2) p := fun p hp hp2 =>
    not_lt.1 fun h => (hfan p hp h).not_ge hp2
  have hc : Continuous fun p : Space => p 2 := by fun_prop
  have hc0 : Continuous fun p : Space => |p 0 - (j + 1 / 2)| := by fun_prop
  have hcn : Continuous fun p : Space => ‖planar p - w‖ :=
    (contDiff_planar.continuous.sub continuous_const).norm
  have hVo : IsOpen {p : Space | 9 / 20 < p 2 ∨ 9 / 20 < ‖planar p - w‖} :=
    (isOpen_lt continuous_const hc).union (isOpen_lt continuous_const hcn)
  have hWo : IsOpen {p : Space | 9 / 20 < p 2 ∨ 1 / 16 < distSq j (1 / 2) p} :=
    (isOpen_lt continuous_const hc).union (isOpen_lt continuous_const (continuous_distSq j _))
  have hKW : K ⊆ {p : Space | 9 / 20 < p 2 ∨ 1 / 16 < distSq j (1 / 2) p} := fun p hp => by
    rcases le_total (p 2) (1 / 2) with h | h
    · exact Or.inr (by linarith [hlow p hp h])
    · exact Or.inl (by linarith)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      F s y ∈ {p : Space | |p 0 - (j + 1 / 2)| < 1 / 2 ∧ 0 < p 2 ∧ p 2 < 1 / 2} ∨
        y ∈ {p : Space | 9 / 20 < p 2 ∨ 9 / 20 < ‖planar p - w‖} := by
    rintro s - y hy
    by_cases hy' : 9 / 20 < y 2 ∨ 9 / 20 < ‖planar y - w‖
    · exact Or.inr hy'
    rw [not_or, not_lt, not_lt] at hy'
    refine Or.inl ⟨?_, ?_, ?_⟩
    · have h3 := (htri (F s y)).trans (add_le_add_left (hin s y hy'.2) _)
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [norm_planar_sub_footPoint_sq] at h4
      exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (F s y 1)]) (by norm_num)
    · rw [h2]
      exact hpos y hy
    · rw [h2]
      linarith
  have hback : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, F s y ∈ {p | distSq j (1 / 2) p ≤ 1 / 16} →
      y ∈ {p | distSq j (1 / 2) p ≤ 1 / 16} := by
    rintro s - y hy hys
    rcases le_total (y 2) (1 / 2) with h | h
    · have h3 : distSq j (1 / 2) (F s y) ≤ 1 / 16 := hys
      linarith [key s y (hlow y hy h)]
    · rwa [hid s y (Or.inl (by linarith))] at hys
  obtain ⟨Θ, τ, hΘ, -, -, hΘfix, -, -, hτ, -, hev⟩ := exists_supportedFamily_extending_fixing
    hK hWo hKW hF.1.contDiffOn (fun y _ => hF.2.1 y) ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))) hVo
    (fun s y hy => hid s y hy.1) (fun s _ => (hF.bijective s).1.injOn)
    (fun s _ y _ => hF.bijective_fderiv s y) hmaps
    (isClosed_le (continuous_distSq j (1 / 2)) continuous_const)
    (fun s _ y hy => hid s y (Or.inl (hy.2.resolve_right (not_lt.2 hy.1)))) hback
  refine ⟨Θ, hΘ, hΘfix, fun p hp hp2 => ?_⟩
  have h3 := key 1 p (hlow p hp hp2.le)
  rw [hev.self_of_nhdsSet p hp 1, hτ]
  refine ⟨h2 1 p, h3, ?_⟩
  rw [← norm_planar_sub_footPoint_sq]
  rcases le_total (p 2) (7 / 20) with h4 | h4
  · have h5 := (h1 p (hpos p hp) h4 (hoff p hp hp2.le)).trans_le (htri' (F 1 p))
    nlinarith
  · rw [distSq_eq, h2] at h3
    nlinarith

/-- The points near the middle of a foot have an abscissa near that of the foot. -/
theorem abs_sub_lt_of_distSq_le {j : ℕ} {c r : ℝ} {p : Space} (h : distSq j c p ≤ r)
    (hr : r < 1 / 4) : |p 0 - (j + 1 / 2)| < 1 / 2 :=
  abs_lt_of_sq_lt_sq (by
    rw [distSq] at h
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2 - c)]) (by norm_num)

/-- The heights of the feet when the first `n` stand on the floor and the others at the height
`1 / 2`. -/
def footHeight (n j : ℕ) : ℝ :=
  if j < n then 0 else 1 / 2

/-- The box below the standing foot number `j`. -/
def under (j : ℕ) : Set Space :=
  {p | |p 0 - (j + 1 / 2)| < 1 / 2 ∧ 0 < p 2 ∧ p 2 < 1 / 2}

/-- **Clearing the space below the feet.** -/
theorem IsRadial.exists_isFanned {n N : ℕ} {K : Set Space}
    (hK : IsRadial (49 / 256) N (footHeight n) K) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ≤ 1 / 100) {ρ : ℝ} (hρ : 0 < ρ)
    (hoff : ∀ p ∈ K, p 2 ≤ 1 / 2 → ∀ j, n ≤ j → j < N → ρ ≤ ‖planar p - footPoint j - v‖) :
    ∃ Θ : ℝ → Space → Space, IsSupportedFamily (⋃ j : Ico n N, under j) Θ ∧
      (∀ t, ∀ p ∈ footBalls N (footHeight n), Θ t p = p) ∧
        IsFanned N (footHeight n) (Θ 1 '' K) := by
  have hdisj : Pairwise (Disjoint on fun j : Ico n N => under j) := by
    intro i j hij
    exact disjoint_left.2 fun p hi hj => hij (Subtype.ext (eq_of_abs_sub_middle_lt hi.1 hj.1))
  have hheight : ∀ j, n ≤ j → footHeight n j = 1 / 2 := fun j hj => if_neg (not_lt.2 hj)
  have hfan : ∀ p ∈ K, ∀ j, n ≤ j → j < N → distSq j (1 / 2) p < 49 / 256 → 1 / 2 < p 2 := by
    intro p hp j hj hjN hpj
    rw [← hheight j hj] at hpj ⊢
    obtain ⟨h0, h1⟩ := hK.fan p hp j hjN hpj
    have h2 := hK.outside p hp j hjN
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3 h4
    have h5 : 0 ≤ p 2 - footHeight n j := by linarith [abs_nonneg (p 1)]
    rw [distSq] at h2
    refine sub_pos.1 (lt_of_le_of_ne h5 fun h6 => ?_)
    rw [← h6] at h2 h3 h4
    linarith
  choose Θ hΘ hΘfix hΘK using fun j : Ico n N => exists_clearing j hK.isCompact hK.pos
    (fun p hp => hfan p hp j j.2.1 j.2.2) (w := footPoint j + v) (by simpa using hv) hρ
    fun p hp hp2 => by
      rw [← sub_sub]
      exact hoff p hp hp2 j j.2.1 j.2.2
  obtain ⟨Ψ, hΨ, hΨΘ⟩ := exists_supportedFamily_iUnion hdisj hΘ
  have hfix : ∀ t, ∀ p ∈ footBalls N (footHeight n), Ψ t p = p := by
    rintro t p ⟨j, hj, hpj⟩
    by_cases hp : p ∈ ⋃ j : Ico n N, under j
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      rw [hΨΘ i t p hi]
      refine hΘfix i t p ?_
      obtain rfl : (i : ℕ) = j :=
        eq_of_abs_sub_middle_lt hi.1 (abs_sub_lt_of_distSq_le hpj (by norm_num))
      rwa [← hheight i i.2.1]
    · exact hΨ.eq_of_notMem t hp
  -- the points that move
  have hmove : ∀ p ∈ K, (p ∉ ⋃ j : Ico n N, under j) ∧ Ψ 1 p = p ∨
      ∃ i, n ≤ i ∧ i < N ∧ Ψ 1 p ∈ under i ∧
      17 / 100 ≤ distSq i (footHeight n i) (Ψ 1 p) ∧
        1 / 16 < (Ψ 1 p 0 - (i + 1 / 2)) ^ 2 + Ψ 1 p 1 ^ 2 := by
    intro p hp
    by_cases hpu : p ∈ ⋃ j : Ico n N, under j
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hpu
      obtain ⟨-, h1, h2⟩ := hΘK i p hp hi.2.2
      have h3 := (hΘ i).mapsTo 1 hi
      rw [← hΨΘ i 1 p hi] at h1 h2 h3
      refine Or.inr ⟨i, i.2.1, i.2.2, h3, ?_, h2⟩
      rwa [hheight i i.2.1]
    · exact Or.inl ⟨hpu, hΨ.eq_of_notMem 1 hpu⟩
  refine ⟨Ψ, hΨ, hfix, ⟨hK.isCompact.image (hΨ.contDiff 1).continuous, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, h⟩ | ⟨i, -, -, h, -⟩ := hmove p hp
    · rw [h]
      exact hK.pos p hp
    · exact h.2.1
  · rintro _ ⟨p, hp, rfl⟩ j hj
    by_contra hlt
    have h1 := hfix 1 (Ψ 1 p) ⟨j, hj, (not_le.1 hlt).le⟩
    rw [(hΨ.bijective 1).1 h1] at hlt
    exact hlt (hK.outside p hp j hj)
  · rintro _ ⟨p, hp, rfl⟩ j hj hpj
    obtain ⟨-, h⟩ | ⟨i, -, -, h, h1, -⟩ := hmove p hp
    · rw [h] at hpj ⊢
      exact hK.fan p hp j hj (by linarith)
    · obtain rfl : i = j :=
        eq_of_abs_sub_middle_lt h.1 (abs_sub_lt_of_distSq_le hpj.le (by norm_num))
      linarith
  · rintro _ ⟨p, hp, rfl⟩ j hj hpj
    have h2 : ∀ q : Space, (q 0 - (j + 1 / 2)) ^ 2 + q 1 ^ 2 ≤ 1 / 16 →
        |q 0 - (j + 1 / 2)| < 1 / 2 := fun q hq =>
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q 1)]) (by norm_num)
    obtain ⟨hpu, h⟩ | ⟨i, -, -, h, -, h1⟩ := hmove p hp
    · rw [h] at hpj ⊢
      rcases lt_or_ge j n with hjn | hjn
      · rw [footHeight, if_pos hjn]
        exact hK.pos p hp
      rw [hheight j hjn]
      have h3 : 1 / 2 ≤ p 2 := not_lt.1 fun h3 =>
        hpu (mem_iUnion.2 ⟨⟨j, hjn, hj⟩, h2 p hpj, hK.pos p hp, h3⟩)
      refine lt_of_le_of_ne h3 fun h4 => (hfan p hp j hjn hj ?_).ne h4
      rw [distSq, ← h4]
      linarith
    · obtain rfl : i = j := eq_of_abs_sub_middle_lt h.1 (h2 _ hpj)
      linarith

end FurtherNotions.RelativeHandlebody

end
