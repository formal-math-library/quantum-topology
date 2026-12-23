/-
Multiplicities of a class at the points of the rising piece of a winding.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcPotential
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Frame
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# Multiplicities along a winding

The tip radius of a dual band is followed from its start, which lies in the region of the
basepoint, up the windings.  Its crossings with the wound circle are counted exactly by the turns;
the jump there changes only at the two ends of a class.  So with `e` the multiplicity at the left
turning point less that at the right one, a class whose ends are at levels of absolute value at
most `B` has the multiplicities `n_z - l e` and `n_z + l (e + r_x - r_y)` at the points of levels
`l` and `-l` of the rising piece, up to an error which `l` and the winding do not enter; here `r`
is one for an end on the rising piece.  Two classes with the same ends differ exactly so.  Hence a
class without negative multiplicities and with bounded `n_z` has `e = 0` between ends of one type,
`e` is `0` or `-1` from the rising piece to the others, and there is none back, for large `l`.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.IsWoundArc`: the winding as an arc in the dual band.
* `FloerTheory.TorsionNonvanishing.WindFrame.exponent`: the exponent of a function in one direction.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsArcJump`: jumps which change at two ends only.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsBoundedLevel`, `risen`: the ends.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_isArcJump`: domains of classes have such jumps.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsArcJump.abs_apply_tipPoint_le`: the multiplicities.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsArcJump.apply_tipPoint_eq`: exactly, without ends.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsArcJump.apply_tipPoint_add_eq`: two classes.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsArcJump.exponent_of_nonneg`: positive classes.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_potential`: the tips as coboundaries.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- The heights of the outer half of a dual band above the start of a tip radius. -/
def outerHeights : Set ℝ :=
  Ioo (-39 / 40) (-1 / 2)

/-- The windings on the near side lie among the outer heights. -/
theorem mem_outerHeights {t : ℝ} (ht : t ∈ Icc (-19 / 20 : ℝ) (-13 / 20)) : t ∈ outerHeights :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The passages of a point of a circle through the angles between two heights. -/
def passage (ρ : ℝ → ℝ) (u : Circle) (a b : ℝ) : ℤ :=
  HS.windowCount (ρ a) (ρ b) (Complex.arg u)

/-- Passages through the ends of a window: none if no angle of the window is the end. -/
theorem windowCount_eq_zero_of_forall {a b x : ℝ} (hab : a ≤ b)
    (h : ∀ w ∈ Ico a b, Circle.exp w ≠ Circle.exp x) : HS.windowCount a b x = 0 := by
  have hπ := Real.two_pi_pos
  obtain ⟨h₁, h₂⟩ := toIcoMod_mem_Ico hπ a x
  have hex : Circle.exp (toIcoMod hπ a x) = Circle.exp x :=
    Circle.exp_eq_exp.2 ⟨-toIcoDiv hπ a x, by
      rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
  rw [← HS.windowCount_eq_of_exp_eq hex]
  refine HS.windowCount_eq_zero hab ⟨not_lt.1 fun hlt => h _ ⟨h₁, hlt⟩ hex, h₂⟩

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- In the outer half band of the dual band `i` the family `γ` runs only as the arc
`t ↦ (σ t, t)`, at the parameter `ρ t` of its circle `idx i`, within the free angles of the turns
of the winding, and the start of the tip radius is in the region of the basepoint. -/
structure IsWoundArc (γ : Fin d → Circle → X) (n : ℤ) (i : Fin k) (σ ρ : ℝ → ℝ) : Prop where
  /-- The angle is differentiable. -/
  differentiableAt_σ : ∀ t ∈ outerHeights, DifferentiableAt ℝ σ t
  /-- So is the parameter. -/
  differentiableAt_ρ : ∀ t ∈ outerHeights, DifferentiableAt ℝ ρ t
  /-- The circle runs upwards. -/
  deriv_pos : ∀ t ∈ outerHeights, 0 < deriv ρ t
  /-- It runs as the arc. -/
  apply_exp : ∀ t ∈ outerHeights, γ (F.idx i) (Circle.exp (ρ t)) = F.dual i (σ t, t)
  /-- The arc is within the free angles of the turns. -/
  abs_sub_lt : ∀ t ∈ outerHeights, |σ t - turnShift n t| < F.gap
  /-- There is nothing else of the family. -/
  eq_σ : ∀ j u (p : ℝ × ℝ), p.2 ∈ outerHeights → γ j u = F.dual i p →
    j = F.idx i ∧ ∃ l : ℤ, p.1 = σ p.2 + l * (2 * π)
  /-- The tip starts in the region of the basepoint. -/
  joined : F.dual i (F.tip i, -39 / 40) ∈
    connectedComponentIn (circleSet F.lower ∪ circleSet γ)ᶜ F.z

/-- The exponent of `g` in the direction `i`: its value at the left turning point less that at
the right one. -/
def exponent (g : X → ℤ) (i : Fin k) : ℤ :=
  g (F.turnLeft i) - g (F.turnRight i)

/-- A function constant off the circles whose jump `J` across the wound circle in the outer half
band changes only at the points `u` and `v`, up at `v`. -/
structure IsArcJump (γ : Fin d → Circle → X) (i : Fin k) (σ ρ : ℝ → ℝ) (g : X → ℤ) (u v : Circle)
    (J : ℝ → ℤ) : Prop where
  /-- The function is constant on the regions. -/
  eq_of_mem_component : ∀ p ∈ (circleSet F.lower ∪ circleSet γ)ᶜ,
    ∀ q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet γ)ᶜ p, g q = g p
  /-- It jumps by `J`. -/
  hasJump : ∀ t ∈ outerHeights, F.dual i (σ t, t) ∉ circleSet F.lower →
    HasJump g (γ (F.idx i)) (ρ t) (J t)
  /-- The jump changes by the passages of the two ends. -/
  sub_eq : ∀ a ∈ outerHeights, ∀ b ∈ outerHeights, a ≤ b →
    J b - J a = passage ρ v a b - passage ρ u a b

/-- The point `u` of a wound circle has a level of absolute value at most `B`, if it is in the
outer half band. -/
def IsBoundedLevel (n : ℤ) (ρ : ℝ → ℝ) (B : ℕ) (u : Circle) : Prop :=
  ∀ t ∈ outerHeights, Circle.exp (ρ t) = u → |turns n t| ≤ B

open scoped Classical in
/-- One for a point of a wound circle on the rising piece, else zero. -/
def risen (ρ : ℝ → ℝ) (u : Circle) : ℤ :=
  if ∃ t ∈ Icc (-17 / 20 : ℝ) (-13 / 20), Circle.exp (ρ t) = u then 1 else 0

theorem risen_mem (ρ : ℝ → ℝ) (u : Circle) : risen ρ u = 0 ∨ risen ρ u = 1 := by
  unfold risen
  split <;> simp

/-- The error in the count of the crossings of the tip radius by turns. -/
def tipErr (i : Fin k) : ℤ :=
  ⌈|F.tip i| / π⌉ + 3

/-- The error of the multiplicities on the rising piece, per unit of the exponent. -/
def tipBound (i : Fin k) (B : ℕ) : ℤ :=
  13 * (B + 1) + 12 * F.tipErr i

variable {F} {γ : Fin d → Circle → X} {n : ℤ} {i : Fin k} {σ ρ : ℝ → ℝ} {g g' : X → ℤ}
  {u v : Circle} {J J' : ℝ → ℤ} {t a b : ℝ} {l : ℤ} {B : ℕ}

/-- An outer height is in the band and in its near part. -/
theorem abs_lt_of_mem_outerHeights (ht : t ∈ outerHeights) : |t| < 1 :=
  abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- In the near part the lower circles are radii. -/
theorem mem_nearLevel {s : ℝ} {c : Fin d} (ht : t ∈ Icc (-39 / 40 : ℝ) (-11 / 20))
    (h : F.dual i (s, t) ∈ range (F.lower c)) : s ∈ F.nearLevel i c :=
  ((F.isRadial_near i).mem_iff c (s, 4 * t + 3)
    (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1 <| by
      rwa [subBand, show (1 / 4 : ℝ) * (4 * t + 3) + -3 / 4 = t by ring]

/-- The tip radius misses the lower circles. -/
theorem tip_notMem_lower (ht : t ∈ Icc (-39 / 40 : ℝ) (-11 / 20)) :
    F.dual i (F.tip i, t) ∉ circleSet F.lower := fun h => by
  obtain ⟨c, hc⟩ := mem_iUnion.1 h
  exact F.tip_notMem i c (mem_nearLevel ht hc)

namespace IsWoundArc

variable (hA : F.IsWoundArc γ n i σ ρ)
include hA

/-- The parameters of the arc increase. -/
theorem strictMonoOn : StrictMonoOn ρ outerHeights :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hA.differentiableAt_ρ t ht).continuousAt.continuousWithinAt)
    fun t ht => hA.deriv_pos t (interior_subset ht)

/-- The parameters are continuous. -/
theorem continuousOn_ρ (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) :
    ContinuousOn ρ (Icc a b) := fun t ht =>
  (hA.differentiableAt_ρ t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt

/-- Distinct heights have distinct points. -/
theorem eq_of_exp_eq {t' : ℝ} (ht : t ∈ outerHeights) (ht' : t' ∈ outerHeights)
    (h : Circle.exp (ρ t) = Circle.exp (ρ t')) : t = t' :=
  ((F.isBand_dual i).injective (σ t, t) (σ t', t') (abs_lt_of_mem_outerHeights ht)
    (abs_lt_of_mem_outerHeights ht')
    (by rw [← hA.apply_exp t ht, ← hA.apply_exp t' ht', h])).1

/-- The arc takes less than a turn of its circle. -/
theorem lt_add_two_pi (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) (hab : a ≤ b) :
    ρ b < ρ a + 2 * π := by
  by_contra! hle
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab (hA.continuousOn_ρ ha hb)
    ⟨le_add_of_nonneg_right Real.two_pi_pos.le, hle⟩
  have := hA.eq_of_exp_eq ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩ ha
    (by rw [hce, Circle.periodic_exp])
  subst this
  linarith [Real.two_pi_pos]

/-- A point is passed once at most. -/
theorem passage_mem (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) (hab : a ≤ b) (u : Circle) :
    0 ≤ passage ρ u a b ∧ passage ρ u a b ≤ 1 := by
  unfold passage
  have hρ := hA.strictMonoOn.monotoneOn ha hb hab
  by_cases h : ∀ w ∈ Ico (ρ a) (ρ b), Circle.exp w ≠ Circle.exp (Complex.arg u)
  · simp [windowCount_eq_zero_of_forall hρ h]
  · push Not at h
    obtain ⟨w, hw, hwx⟩ := h
    simp [← HS.windowCount_eq_of_exp_eq hwx, HS.windowCount_eq_one (hA.lt_add_two_pi ha hb hab) hw]

/-- A point not on a part of the arc is not passed there. -/
theorem passage_eq_zero (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) (hab : a ≤ b)
    (h : ∀ t ∈ Ico a b, Circle.exp (ρ t) ≠ u) : passage ρ u a b = 0 := by
  refine windowCount_eq_zero_of_forall (hA.strictMonoOn.monotoneOn ha hb hab) fun w hw => ?_
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ico hab (hA.continuousOn_ρ ha hb) hw
  rw [Circle.exp_arg]
  exact h t ht

/-- The passages through the rising piece tell whether a point is on it. -/
theorem passage_rise (h : Circle.exp (ρ (-13 / 20)) ≠ u) :
    passage ρ u (-17 / 20) (-13 / 20) = risen ρ u := by
  have ha : (-17 / 20 : ℝ) ∈ outerHeights := mem_outerHeights ⟨by norm_num, by norm_num⟩
  have hb : (-13 / 20 : ℝ) ∈ outerHeights := mem_outerHeights ⟨by norm_num, by norm_num⟩
  unfold risen
  split
  next hu =>
    obtain ⟨t, ht, rfl⟩ := hu
    have htI : t ∈ outerHeights := ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    rw [passage, ← HS.windowCount_eq_of_exp_eq (Circle.exp_arg _).symm,
      HS.windowCount_eq_one (hA.lt_add_two_pi ha hb (by norm_num))]
    exact ⟨hA.strictMonoOn.monotoneOn ha htI ht.1,
      hA.strictMonoOn htI hb (ht.2.lt_of_ne fun e => h (e ▸ rfl))⟩
  next hu =>
    push Not at hu
    exact hA.passage_eq_zero ha hb (by norm_num) fun t ht => hu t (Ico_subset_Icc_self ht)

/-- At a height with a whole number of turns the tip radius is off the family. -/
theorem tip_notMem_of_turns (ht : t ∈ outerHeights) (hl : turns n t = l) :
    F.dual i (F.tip i, t) ∉ circleSet γ := fun h => by
  obtain ⟨j, w, hw⟩ := mem_iUnion.1 h
  obtain ⟨-, m, hm⟩ := hA.eq_σ j w (F.tip i, t) ht hw
  have := hA.abs_sub_lt t ht
  rw [turnShift, hl] at this
  have h' := F.tip_gap i (l + m)
  simp only at hm
  push_cast at h'
  rw [hm, show σ t + m * (2 * π) - (l + m) * (2 * π) = σ t - 2 * π * l by ring] at h'
  linarith

/-- A point of a lower circle on the arc is at the height of no point of the tip radius on the
family. -/
theorem tip_notMem_of_lower (ht : t ∈ Icc (-39 / 40 : ℝ) (-11 / 20)) (ht' : t ∈ outerHeights)
    (hl : γ (F.idx i) (Circle.exp (ρ t)) ∈ circleSet F.lower) :
    F.dual i (F.tip i, t) ∉ circleSet γ := fun h => by
  obtain ⟨j, w, hw⟩ := mem_iUnion.1 h
  obtain ⟨-, m, hm⟩ := hA.eq_σ j w (F.tip i, t) ht' hw
  simp only at hm
  rw [hA.apply_exp t ht', ← (F.isBand_dual i).periodic_int m, ← hm] at hl
  exact tip_notMem_lower ht hl

/-- **The crossings of the tip radius are counted by the turns.** -/
theorem turnIndex_tip (ht : t ∈ outerHeights) (hl : turns n t = l) :
    turnIndex σ (F.tip i, t) = ⌊F.tip i / (2 * π)⌋ - l := by
  have hπ := Real.two_pi_pos
  set m := ⌊F.tip i / (2 * π)⌋
  have h₁ : m * (2 * π) ≤ F.tip i := (le_div_iff₀ hπ).1 (Int.floor_le _)
  have h₂ : F.tip i < (m + 1) * (2 * π) := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
  have g₁ := F.tip_gap i m
  have g₂ := F.tip_gap i (m + 1)
  push_cast at g₂
  rw [abs_of_nonneg (by linarith)] at g₁
  rw [abs_of_neg (by linarith)] at g₂
  have hd := abs_lt.1 (hA.abs_sub_lt t ht)
  rw [turnShift, hl] at hd
  rw [turnIndex, Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
  push_cast
  constructor <;> linarith

/-- The count is within the error of the turns. -/
theorem abs_turnIndex_tip_add_le (ht : t ∈ outerHeights) :
    |(turnIndex σ (F.tip i, t) : ℝ) + turns n t| ≤ F.tipErr i := by
  have hπ := Real.pi_pos
  have := abs_turnIndex_add_le (σ := σ) (p := (F.tip i, t)) (τ := turns n t)
    (u := |F.tip i| / (2 * π) + 1)
    (by rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne']; simp only; linarith)
    (by
      rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      have := hA.abs_sub_lt t ht
      rw [turnShift] at this
      simp only
      linarith [F.gap_lt, abs_nonneg (F.tip i)])
  refine this.trans ?_
  rw [show 2 * (|F.tip i| / (2 * π) + 1) + 1 = |F.tip i| / π + 3 by field_simp; ring, tipErr]
  push_cast
  linarith [Int.le_ceil (|F.tip i| / π)]

end IsWoundArc

namespace IsArcJump

variable (hJ : F.IsArcJump γ i σ ρ g u v J)
include hJ

/-- The difference of two functions with the same ends jumps as if without ends. -/
theorem sub (hJ' : F.IsArcJump γ i σ ρ g' u v J') :
    F.IsArcJump γ i σ ρ (g - g') u u (J - J') where
  eq_of_mem_component p hp q hq := by
    simp only [Pi.sub_apply, hJ.eq_of_mem_component p hp q hq, hJ'.eq_of_mem_component p hp q hq]
  hasJump t ht hl := (hJ.hasJump t ht hl).sub (hJ'.hasJump t ht hl)
  sub_eq a ha b hb hab := by
    simp only [Pi.sub_apply]
    linarith [hJ.sub_eq a ha b hb hab, hJ'.sub_eq a ha b hb hab]

/-- Two functions one after the other jump as from the first end to the last. -/
theorem add {w : Circle} (hJ' : F.IsArcJump γ i σ ρ g' v w J') :
    F.IsArcJump γ i σ ρ (g + g') u w (J + J') where
  eq_of_mem_component p hp q hq := by
    simp only [Pi.add_apply, hJ.eq_of_mem_component p hp q hq, hJ'.eq_of_mem_component p hp q hq]
  hasJump t ht hl := (hJ.hasJump t ht hl).add (hJ'.hasJump t ht hl)
  sub_eq a ha b hb hab := by
    simp only [Pi.add_apply]
    linarith [hJ.sub_eq a ha b hb hab, hJ'.sub_eq a ha b hb hab]

variable (hA : F.IsWoundArc γ n i σ ρ)
include hA

/-- The jump is within one of that at another height. -/
theorem abs_sub_le (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) : |J b - J a| ≤ 1 := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  have h₁ := hA.passage_mem ha hb hab v
  have h₂ := hA.passage_mem ha hb hab u
  rw [hJ.sub_eq a ha b hb hab, abs_le]
  constructor <;> linarith

/-- The jump is constant where neither end is passed. -/
theorem eq_of_forall_ne (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) (hab : a ≤ b)
    (h : ∀ t ∈ Ico a b, Circle.exp (ρ t) ≠ u ∧ Circle.exp (ρ t) ≠ v) : J b = J a := by
  have := hJ.sub_eq a ha b hb hab
  rw [hA.passage_eq_zero ha hb hab fun t ht => (h t ht).1,
    hA.passage_eq_zero ha hb hab fun t ht => (h t ht).2] at this
  linarith

variable [RiemannSurface X] (hγ : IsCurveFamily γ)
include hγ

omit hJ hA hγ in
theorem isClosed_lower : IsClosed (circleSet F.lower) :=
  DomainBoundary.isClosed_curves
    (Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint)

/-- **The potential of the wound circle** in the outer half band. -/
theorem potential {U : Set (ℝ × ℝ)} (hU : IsPreconnected U)
    (hUt : ∀ p ∈ U, p.2 ∈ outerHeights) (hUl : ∀ p ∈ U, F.dual i p ∉ circleSet F.lower) {c : ℤ}
    (hc : ∀ p ∈ U, F.dual i p ∈ circleSet γ → J p.2 = c)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) (hpγ : F.dual i p ∉ circleSet γ)
    (hqγ : F.dual i q ∉ circleSet γ) :
    g (F.dual i p) + c * turnIndex σ p = g (F.dual i q) + c * turnIndex σ q := by
  have hnhds : ∀ p ∈ U, ∀ᶠ t in 𝓝 p.2, t ∈ outerHeights := fun p hp =>
    Ioo_mem_nhds (hUt p hp).1 (hUt p hp).2
  refine add_mul_turnIndex_eq (c := γ (F.idx i)) (C := circleSet F.lower ∪ circleSet γ)
    (F.isBand_dual i) (isClosed_lower.union (DomainBoundary.isClosed_curves hγ))
    hJ.eq_of_mem_component (hγ.injective _) (hγ.contMDiff _) (hγ.velocity_ne_zero _)
    (fun w hw => Or.inr (mem_iUnion.2 ⟨_, hw⟩)) hU
    (fun p hp => abs_lt_of_mem_outerHeights (hUt p hp))
    (fun p hp => F.dual_pos i p (abs_lt_of_mem_outerHeights (hUt p hp)))
    (fun p hp => (hnhds p hp).mono fun t ht => (hA.differentiableAt_σ t ht).continuousAt)
    (fun p hp => (hnhds p hp).mono fun t ht => hA.apply_exp t ht)
    (fun p hp _ => ⟨hA.differentiableAt_σ _ (hUt p hp), hA.differentiableAt_ρ _ (hUt p hp),
      hA.deriv_pos _ (hUt p hp)⟩)
    (fun p hp _ => ?_) (fun p hp h => ?_) hp hq
    (fun h => h.elim (hUl p hp) hpγ) (fun h => h.elim (hUl q hq) hqγ)
  · filter_upwards [(F.isBand_dual i).contMDiff.continuous.continuousAt.eventually
        (isClosed_lower.isOpen_compl.mem_nhds (hUl p hp)),
      continuousAt_snd.eventually (hnhds p hp)] with w hwl hwt hw
    obtain ⟨j, x, hx⟩ := mem_iUnion.1 (hw.resolve_left hwl)
    exact (hA.eq_σ j x w hwt hx).2
  · have hγp := h.resolve_left (hUl p hp)
    obtain ⟨j, x, hx⟩ := mem_iUnion.1 hγp
    obtain ⟨-, m, hm⟩ := hA.eq_σ j x p (hUt p hp) hx
    refine hc p hp hγp ▸ hJ.hasJump _ (hUt p hp) ?_
    rw [← (F.isBand_dual i).periodic_int m, ← hm]
    exact hUl p hp

/-- **The exponent is a jump**: the opposite of the jump at the turning height. -/
theorem exponent_eq : F.exponent g i = -J (-17 / 20) := by
  have ht : (-17 / 20 : ℝ) ∈ outerHeights := mem_outerHeights ⟨by norm_num, by norm_num⟩
  have hg0 := F.gap_pos
  have hgπ := F.gap_lt
  have hlow : ∀ s : ℝ, |s| ≤ F.gap → F.dual i (s, -17 / 20) ∉ circleSet F.lower :=
    fun s hs h => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 h
      have := F.near_gap i c s (mem_nearLevel ⟨by norm_num, by norm_num⟩ hc) 0
      simp only [Int.cast_zero, zero_mul, sub_zero] at this
      linarith
  have hd := hA.abs_sub_lt _ ht
  rw [turnShift, turns_turn] at hd
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  have hoff : ∀ s : ℝ, |s| = F.gap → F.dual i (s, -17 / 20) ∉ circleSet γ := fun s hs h => by
    obtain ⟨j, x, hx⟩ := mem_iUnion.1 h
    obtain ⟨-, m, hm⟩ := hA.eq_σ j x (s, -17 / 20) ht hx
    simp only at hm
    have hπ := Real.pi_pos
    have hlo : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by
      push_cast; rcases abs_eq hg0.le |>.1 hs with rfl | rfl <;> nlinarith
    have hhi : ((m - n : ℤ) : ℝ) < 1 := by
      push_cast; rcases abs_eq hg0.le |>.1 hs with rfl | rfl <;> nlinarith
    have hlo' : (-1 : ℤ) < m - n := by exact_mod_cast hlo
    have hhi' : m - n < 1 := by exact_mod_cast hhi
    obtain rfl : m = n := by omega
    rcases abs_eq hg0.le |>.1 hs with rfl | rfl <;> nlinarith
  have key := hJ.potential hA hγ
    (U := Icc (-F.gap) F.gap ×ˢ {(-17 / 20 : ℝ)}) (isPreconnected_Icc.prod isPreconnected_singleton)
    (fun p hp => (hp.2 : p.2 = _) ▸ ht)
    (fun p hp => by
      rw [show p = (p.1, (-17 / 20 : ℝ)) from Prod.ext rfl hp.2]
      exact hlow _ (abs_le.2 hp.1))
    (c := J (-17 / 20)) (fun p hp _ => by rw [(hp.2 : p.2 = _)])
    (p := (F.gap, -17 / 20)) (q := (-F.gap, -17 / 20))
    ⟨⟨by linarith, le_rfl⟩, rfl⟩ ⟨⟨le_rfl, by linarith⟩, rfl⟩
    (hoff _ (abs_of_pos hg0)) (hoff _ ((abs_neg _).trans (abs_of_pos hg0)))
  have hπ := Real.two_pi_pos
  have e1 : turnIndex σ (F.gap, -17 / 20) = n := Int.floor_eq_iff.2
    ⟨by rw [le_div_iff₀ hπ]; simp only; linarith, by rw [div_lt_iff₀ hπ]; simp only; linarith⟩
  have e2 : turnIndex σ (-F.gap, -17 / 20) = n - 1 := Int.floor_eq_iff.2
    ⟨by rw [le_div_iff₀ hπ]; push_cast; linarith, by
      rw [div_lt_iff₀ hπ]; push_cast; linarith⟩
  rw [e1, e2] at key
  rw [exponent, turnLeft, turnRight]
  linarith

/-- The jumps are within one of the opposite of the exponent. -/
theorem abs_le_exponent (ht : t ∈ outerHeights) : |J t| ≤ |F.exponent g i| + 1 := by
  have := hJ.abs_sub_le hA (mem_outerHeights ⟨by norm_num, by norm_num⟩ :
    (-17 / 20 : ℝ) ∈ outerHeights) ht
  rw [hJ.exponent_eq hA hγ, abs_neg]
  linarith [abs_sub_abs_le_abs_sub (J t) (J (-17 / 20))]

/-- Along the tip radius, at a constant jump. -/
theorem apply_tip_eq (ha : -39 / 40 < a) (hb : b ≤ -11 / 20) (hab : a ≤ b)
    (haγ : F.dual i (F.tip i, a) ∉ circleSet γ) (hbγ : F.dual i (F.tip i, b) ∉ circleSet γ)
    (hc : ∀ t ∈ Ioo a b, J t = J b) :
    g (F.dual i (F.tip i, b)) = g (F.dual i (F.tip i, a)) +
      J b * (turnIndex σ (F.tip i, a) - turnIndex σ (F.tip i, b)) := by
  have := hJ.potential hA hγ (U := {F.tip i} ×ˢ Icc a b)
    (isPreconnected_singleton.prod isPreconnected_Icc)
    (fun p hp => ⟨ha.trans_le hp.2.1, by linarith [hp.2.2]⟩)
    (fun p hp => by
      rw [show p = (F.tip i, p.2) from Prod.ext hp.1 rfl]
      exact tip_notMem_lower ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    (c := J b) (fun p hp h => by
      rw [show p = (F.tip i, p.2) from Prod.ext hp.1 rfl] at h
      exact hc _ ⟨hp.2.1.lt_of_ne fun e => haγ (e ▸ h), hp.2.2.lt_of_ne fun e => hbγ (e ▸ h)⟩)
    (p := (F.tip i, a)) (q := (F.tip i, b))
    ⟨rfl, left_mem_Icc.2 hab⟩ ⟨rfl, right_mem_Icc.2 hab⟩ haγ hbγ
  rw [mul_sub]
  linarith

/-- Along the tip radius between heights with whole turns. -/
theorem apply_tip_eq_of_turns {la lb : ℤ} (ha : a ∈ Icc (-19 / 20 : ℝ) (-13 / 20))
    (hb : b ∈ Icc (-19 / 20 : ℝ) (-13 / 20)) (hab : a ≤ b) (hla : turns n a = la)
    (hlb : turns n b = lb) (hc : ∀ t ∈ Ioo a b, J t = J b) :
    g (F.dual i (F.tip i, b)) = g (F.dual i (F.tip i, a)) + J b * (lb - la) := by
  rw [hJ.apply_tip_eq hA hγ (by linarith [ha.1]) (by linarith [hb.2]) hab
    (hA.tip_notMem_of_turns (mem_outerHeights ha) hla)
    (hA.tip_notMem_of_turns (mem_outerHeights hb) hlb) hc,
    hA.turnIndex_tip (mem_outerHeights ha) hla, hA.turnIndex_tip (mem_outerHeights hb) hlb]
  ring

omit [RiemannSurface X] hγ in
/-- The tip radius starts in the region of the basepoint. -/
theorem apply_start : g (F.dual i (F.tip i, -19 / 20)) = g F.z := by
  set C := circleSet F.lower ∪ circleSet γ
  set T := (fun t => F.dual i (F.tip i, t)) '' Icc (-39 / 40 : ℝ) (-19 / 20)
  have hT : T ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact connectedComponentIn_subset _ _ hA.joined
    · rintro (h | h)
      · exact tip_notMem_lower ⟨ht.1, by linarith [ht.2]⟩ h
      · refine hA.tip_notMem_of_turns (l := 0) ⟨hlt, by linarith [ht.2]⟩ ?_ h
        simpa using turns_of_le ht.2
  have hz : F.z ∈ Cᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hA.joined⟩
  refine hJ.eq_of_mem_component _ hz _ ?_
  rw [connectedComponentIn_eq hA.joined]
  exact (isPreconnected_Icc.image _ ((F.isBand_dual i).contMDiff.continuous.comp
    (by fun_prop)).continuousOn).subset_connectedComponentIn ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩ hT
      ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩

/-- **Without ends** the multiplicities on the rising piece are linear in the level, exactly. -/
theorem apply_tipPoint_eq (huv : u = v) (hl : |l| ≤ |n|) :
    g (F.tipPoint n l i) = g F.z - l * F.exponent g i := by
  obtain ⟨ht, htl⟩ := turns_riseHeight hl
  have hc : ∀ a ∈ outerHeights, ∀ b ∈ outerHeights, a ≤ b → J b = J a :=
    fun a ha b hb hab => by
      have := hJ.sub_eq a ha b hb hab
      rw [huv] at this
      linarith
  have ht' : riseHeight n l ∈ Icc (-19 / 20 : ℝ) (-13 / 20) := ⟨by linarith [ht.1], ht.2⟩
  have := hJ.apply_tip_eq_of_turns hA hγ (la := 0) (lb := l) (a := -19 / 20)
    ⟨le_rfl, by norm_num⟩ ht' ht'.1 (by simpa using turns_of_le le_rfl) htl
    fun t h => (hc t ⟨by linarith [h.1], by linarith [h.2, ht.2]⟩ _ (mem_outerHeights ht')
      h.2.le).symm
  rw [tipPoint, this, hJ.apply_start hA, hJ.exponent_eq hA hγ,
    hc _ (mem_outerHeights ⟨by norm_num, by norm_num⟩) _ (mem_outerHeights ht') ht.1]
  ring

omit hJ hγ in
/-- Between classes with the same ends the multiplicities differ linearly in the level. -/
theorem apply_tipPoint_add_eq (hJ : F.IsArcJump γ i σ ρ g u v J)
    (hJ' : F.IsArcJump γ i σ ρ g' u v J') (hγ : IsCurveFamily γ) (hl : |l| ≤ |n|) :
    g (F.tipPoint n l i) - g F.z + l * F.exponent g i =
      g' (F.tipPoint n l i) - g' F.z + l * F.exponent g' i := by
  have := (hJ.sub hJ').apply_tipPoint_eq hA hγ rfl hl
  simp only [exponent, Pi.sub_apply] at this ⊢
  linarith

variable (hu : γ (F.idx i) u ∈ circleSet F.lower) (hv : γ (F.idx i) v ∈ circleSet F.lower)
include hu hv

/-- The change along a part of the tip radius with few turns. -/
theorem abs_apply_sub_le {L : ℤ} (ha : a ∈ Icc (-19 / 20 : ℝ) (-13 / 20))
    (hb : b ∈ Icc (-19 / 20 : ℝ) (-13 / 20)) (hab : a ≤ b)
    (haγ : F.dual i (F.tip i, a) ∉ circleSet γ) (hbγ : F.dual i (F.tip i, b) ∉ circleSet γ)
    (hL : ∀ t ∈ Icc a b, |turns n t| ≤ L) :
    |g (F.dual i (F.tip i, b)) - g (F.dual i (F.tip i, a))| ≤
      3 * ((|F.exponent g i| + 1) * (2 * L + 2 * F.tipErr i)) := by
  classical
  have hI : Icc a b ⊆ Icc (-19 / 20 : ℝ) (-13 / 20) := Icc_subset_Icc ha.1 hb.2
  have hends : ∀ w : Circle, γ (F.idx i) w ∈ circleSet F.lower →
      ∃ p ∈ Icc a b, F.dual i (F.tip i, p) ∉ circleSet γ ∧
        ∀ t ∈ Ioo a b, Circle.exp (ρ t) = w → t = p := by
    intro w hw
    by_cases h : ∃ t ∈ Ioo a b, Circle.exp (ρ t) = w
    · obtain ⟨p, hp, rfl⟩ := h
      have hp' := hI (Ioo_subset_Icc_self hp)
      exact ⟨p, Ioo_subset_Icc_self hp, hA.tip_notMem_of_lower
        ⟨by linarith [hp'.1], by linarith [hp'.2]⟩ (mem_outerHeights hp') hw,
        fun t ht e => hA.eq_of_exp_eq (mem_outerHeights (hI (Ioo_subset_Icc_self ht)))
          (mem_outerHeights hp') e⟩
    · exact ⟨a, left_mem_Icc.2 hab, haγ, fun t ht e => (h ⟨t, ht, e⟩).elim⟩
  have hstep : ∀ a' ∈ Icc a b, ∀ b' ∈ Icc a b, a' ≤ b' →
      F.dual i (F.tip i, a') ∉ circleSet γ → F.dual i (F.tip i, b') ∉ circleSet γ →
      (∀ t ∈ Ioo a' b', Circle.exp (ρ t) ≠ u ∧ Circle.exp (ρ t) ≠ v) →
      |g (F.dual i (F.tip i, b')) - g (F.dual i (F.tip i, a'))| ≤
        (|F.exponent g i| + 1) * (2 * L + 2 * F.tipErr i) := by
    intro a' ha' b' hb' hab' ha'γ hb'γ hne
    have hA' := hI ha'
    have hB' := hI hb'
    rw [hJ.apply_tip_eq hA hγ (by linarith [hA'.1]) (by linarith [hB'.2]) hab' ha'γ hb'γ
      fun t ht => (hJ.eq_of_forall_ne hA (mem_outerHeights (hI ⟨ha'.1.trans ht.1.le,
        ht.2.le.trans hb'.2⟩)) (mem_outerHeights hB') ht.2.le
          fun s hs => hne s ⟨ht.1.trans_le hs.1, hs.2⟩).symm, add_sub_cancel_left, abs_mul]
    refine mul_le_mul (hJ.abs_le_exponent hA hγ (mem_outerHeights hB')) ?_ (abs_nonneg _)
      (by positivity)
    have h₁ := abs_le.1 (hA.abs_turnIndex_tip_add_le (mem_outerHeights hA'))
    have h₂ := abs_le.1 (hA.abs_turnIndex_tip_add_le (mem_outerHeights hB'))
    have l₁ := abs_le.1 (hL a' ha')
    have l₂ := abs_le.1 (hL b' hb')
    rw [← @Int.cast_le ℝ]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨p, hp, hpγ, hpu⟩ := hends u hu
  obtain ⟨q, hq, hqγ, hqv⟩ := hends v hv
  have hr : min p q ∈ Icc a b ∧ F.dual i (F.tip i, min p q) ∉ circleSet γ := by
    rcases min_choice p q with h | h <;> rw [h] <;> [exact ⟨hp, hpγ⟩; exact ⟨hq, hqγ⟩]
  have hs : max p q ∈ Icc a b ∧ F.dual i (F.tip i, max p q) ∉ circleSet γ := by
    rcases max_choice p q with h | h <;> rw [h] <;> [exact ⟨hp, hpγ⟩; exact ⟨hq, hqγ⟩]
  have hne : ∀ t ∈ Ioo a b, t ≠ p → t ≠ q →
      Circle.exp (ρ t) ≠ u ∧ Circle.exp (ρ t) ≠ v := fun t ht hp hq =>
    ⟨fun e => hp (hpu t ht e), fun e => hq (hqv t ht e)⟩
  have s₁ := hstep a (left_mem_Icc.2 hab) _ hr.1 hr.1.1 haγ hr.2 fun t ht =>
    hne t ⟨ht.1, ht.2.trans_le hr.1.2⟩ (ht.2.trans_le (min_le_left p q)).ne
      (ht.2.trans_le (min_le_right p q)).ne
  have s₂ := hstep _ hr.1 _ hs.1 min_le_max hr.2 hs.2 fun t ht =>
    hne t ⟨hr.1.1.trans_lt ht.1, ht.2.trans_le hs.1.2⟩
      (fun e => by rcases le_total p q with h | h <;> simp [h, e] at ht)
      (fun e => by rcases le_total p q with h | h <;> simp [h, e] at ht)
  have s₃ := hstep _ hs.1 b (right_mem_Icc.2 hab) hs.1.2 hs.2 hbγ fun t ht =>
    hne t ⟨hs.1.1.trans_lt ht.1, ht.2⟩ ((le_max_left p q).trans_lt ht.1).ne'
      ((le_max_right p q).trans_lt ht.1).ne'
  rw [abs_le] at s₁ s₂ s₃ ⊢
  constructor <;> linarith

variable (hBu : IsBoundedLevel n ρ B u) (hBv : IsBoundedLevel n ρ B v)
include hBu hBv

omit [RiemannSurface X] hγ hu hv in
/-- The jump is constant where the turns exceed the bound. -/
theorem eq_of_lt_abs_turns (ha : a ∈ outerHeights) (hb : b ∈ outerHeights) (hab : a ≤ b)
    (h : ∀ t ∈ Ico a b, (B : ℝ) < |turns n t|) : J b = J a :=
  hJ.eq_of_forall_ne hA ha hb hab fun t ht =>
    ⟨fun e => (h t ht).not_ge (hBu t ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩ e),
      fun e => (h t ht).not_ge (hBv t ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩ e)⟩

/-- **The multiplicities on the rising piece.** -/
theorem abs_apply_tipPoint_le (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) :
    |g (F.tipPoint n l i) - g F.z + l * F.exponent g i| ≤
        F.tipBound i B * (|F.exponent g i| + 1) ∧
      |g (F.tipPoint n (-l) i) - g F.z -
          l * (F.exponent g i + risen ρ u - risen ρ v)| ≤
        F.tipBound i B * (|F.exponent g i| + 1) := by
  have hlabs : ∀ m : ℤ, |m| ≤ l → |m| ≤ |n| := fun m hm =>
    hm.trans (hln.trans (neg_le_abs n))
  obtain ⟨hT, hTl⟩ := turns_riseHeight (hlabs l (abs_of_pos (by omega)).le)
  obtain ⟨hB, hBl⟩ := turns_riseHeight (hlabs (-l) (by rw [abs_neg, abs_of_pos (by omega)]))
  obtain ⟨hP, hPl⟩ := turns_riseHeight (n := n)
    (hlabs (B + 1) (by rw [abs_of_pos (by omega)]; omega))
  obtain ⟨hM, hMl⟩ := turns_riseHeight (n := n)
    (hlabs (-(B + 1)) (by rw [abs_neg, abs_of_pos (by omega)]; omega))
  rw [Int.cast_neg] at hBl hMl
  push_cast at hPl hMl
  have hlR : (B : ℝ) + 1 < l := by exact_mod_cast hl
  have hnR : (l : ℝ) ≤ -n := by exact_mod_cast hln
  have hn : (n : ℝ) < 0 := by linarith [(B.cast_nonneg : (0 : ℝ) ≤ B)]
  -- the profile
  have hrise : ∀ s t : ℝ, -17 / 20 ≤ s → s ≤ t → t ≤ -13 / 20 → turns n t ≤ turns n s := by
    intro s t hs hst ht
    rw [turns_rise hs (by linarith), turns_rise (hs.trans hst) (by linarith)]
    exact mul_le_mul_of_nonpos_left
      (by linarith [Real.monotone_smoothStep (lo := -17 / 20) (hi := -13 / 20) (by norm_num) hst])
      hn.le
  have hfall : ∀ s t : ℝ, s ≤ t → t ≤ -17 / 20 → turns n s ≤ turns n t := by
    intro s t hst ht
    rw [turns_fall (hst.trans ht), turns_fall ht]
    exact mul_le_mul_of_nonneg_left (Real.monotone_smoothStep (by norm_num) hst) (by linarith)
  obtain ⟨s₁, hs₁, hs₁l⟩ : ∃ s ∈ Icc (-19 / 20 : ℝ) (-17 / 20), turns n s = (B : ℝ) + 1 := by
    refine intermediate_value_Icc (by norm_num) (contDiff_turns n).continuous.continuousOn ?_
    rw [turns_of_le le_rfl, turns_turn]
    exact ⟨by positivity, by linarith⟩
  have hPM : riseHeight n (B + 1) ≤ riseHeight n (-(B + 1)) := by
    by_contra! h
    have := hrise _ _ hM.1 h.le hP.2
    linarith [(B.cast_nonneg : (0 : ℝ) ≤ B)]
  have hMB : riseHeight n (-(B + 1)) ≤ riseHeight n (-l) := by
    by_contra! h
    have := hrise _ _ hB.1 h.le hM.2
    linarith
  have hmem : ∀ {t : ℝ}, t ∈ Icc (-17 / 20 : ℝ) (-13 / 20) → t ∈ Icc (-19 / 20 : ℝ) (-13 / 20) :=
    fun ht => ⟨by linarith [ht.1], ht.2⟩
  have hturn : (-17 / 20 : ℝ) ∈ Icc (-19 / 20 : ℝ) (-13 / 20) := ⟨by norm_num, by norm_num⟩
  have hs₁' : s₁ ∈ Icc (-19 / 20 : ℝ) (-13 / 20) := ⟨hs₁.1, by linarith [hs₁.2]⟩
  -- up to the first crossing of level `B + 1`, and from there to the one on the rise
  set e := F.exponent g i with he
  have he' : J (-17 / 20) = -e := by rw [he, hJ.exponent_eq hA hγ, neg_neg]
  have hup : ∀ t ∈ Icc (-17 / 20 : ℝ) (-13 / 20), ∀ m : ℤ, turns n t = m → (B : ℤ) + 1 ≤ m →
      g (F.dual i (F.tip i, t)) =
        g (F.dual i (F.tip i, s₁)) + -e * (m - ((B : ℤ) + 1)) := by
    intro t ht m hm hmB
    have htB : (B : ℝ) + 1 ≤ turns n t := by rw [hm]; exact_mod_cast hmB
    have hbig : ∀ s ∈ Ico s₁ t, (B : ℝ) < |turns n s| := fun s hs => by
      rcases le_total s (-17 / 20) with h' | h'
      · linarith [hfall _ _ hs.1 h', le_abs_self (turns n s)]
      · linarith [hrise _ _ h' hs.2.le ht.2, le_abs_self (turns n s)]
    have hs₁t : s₁ ≤ t := hs₁.2.trans ht.1
    have hcst : ∀ s ∈ Icc s₁ t, J t = J s := fun s hs =>
      hJ.eq_of_lt_abs_turns hA hBu hBv
        (mem_outerHeights ⟨by linarith [hs.1, hs₁.1], by linarith [hs.2, ht.2]⟩)
        (mem_outerHeights (hmem ht)) hs.2 fun r hr => hbig r ⟨hs.1.trans hr.1, hr.2⟩
    rw [hJ.apply_tip_eq_of_turns hA hγ (la := B + 1) (lb := m) hs₁' (hmem ht) hs₁t
      (by push_cast; exact hs₁l) hm fun s hs => (hcst s (Ioo_subset_Icc_self hs)).symm,
      hcst (-17 / 20) ⟨hs₁.2, ht.1⟩, he']
  have hT' := hup _ hT l hTl hl.le
  have hP' := hup _ hP ((B : ℤ) + 1) (by push_cast; exact hPl) le_rfl
  rw [sub_self, mul_zero, add_zero] at hP'
  -- down from the level `-(B + 1)`
  have hsmall : ∀ s ∈ Ico (riseHeight n (-(B + 1))) (-13 / 20 : ℝ), (B : ℝ) < |turns n s| :=
    fun s hs => by linarith [hrise _ _ hM.1 hs.1 hs.2.le, neg_le_abs (turns n s)]
  have hlast : turns n (-13 / 20) = n := turns_middle le_rfl (by norm_num)
  have hJtop : J (-13 / 20) = -e + risen ρ v - risen ρ u := by
    have hne : ∀ w, IsBoundedLevel n ρ B w → Circle.exp (ρ (-13 / 20)) ≠ w := fun w hw hexp => by
      have := hw _ (mem_outerHeights ⟨by norm_num, le_rfl⟩) hexp
      rw [hlast, abs_of_neg hn] at this
      linarith
    have := hJ.sub_eq _ (mem_outerHeights hturn) _ (mem_outerHeights ⟨by norm_num, le_rfl⟩)
      (by norm_num)
    rw [hA.passage_rise (hne u hBu), hA.passage_rise (hne v hBv), he'] at this
    linarith
  have hJc : ∀ s ∈ Icc (riseHeight n (-(B + 1))) (-13 / 20 : ℝ), J (-13 / 20) = J s := fun s hs =>
    hJ.eq_of_lt_abs_turns hA hBu hBv (mem_outerHeights ⟨by linarith [hs.1, hM.1], hs.2⟩)
      (mem_outerHeights ⟨by norm_num, le_rfl⟩) hs.2 fun r hr => hsmall r ⟨hs.1.trans hr.1, hr.2⟩
  have hdown := hJ.apply_tip_eq_of_turns hA hγ (la := -(B + 1)) (lb := -l) (hmem hM) (hmem hB) hMB
    (by push_cast; exact hMl) (by push_cast; exact hBl)
    fun s hs => (hJc s ⟨hs.1.le, hs.2.le.trans hB.2⟩).symm.trans (hJc _ ⟨hMB, hB.2⟩)
  rw [← hJc _ ⟨hMB, hB.2⟩, hJtop] at hdown
  -- the parts with few turns
  have E₁ := hJ.abs_apply_sub_le hA hγ hu hv (L := B + 1) ⟨le_rfl, by norm_num⟩ hs₁' hs₁.1
    (hA.tip_notMem_of_turns (l := 0) (mem_outerHeights ⟨le_rfl, by norm_num⟩)
      (by simpa using turns_of_le le_rfl))
    (hA.tip_notMem_of_turns (l := B + 1) (mem_outerHeights hs₁') (by push_cast; exact hs₁l))
    fun t ht => by
      have h₁ := hfall _ _ ht.2 hs₁.2
      have h₂ := hfall _ _ ht.1 (ht.2.trans hs₁.2)
      rw [turns_of_le le_rfl] at h₂
      push_cast
      rw [abs_of_nonneg h₂]
      linarith
  have E₂ := hJ.abs_apply_sub_le hA hγ hu hv (L := B + 1) (hmem hP) (hmem hM) hPM
    (hA.tip_notMem_of_turns (l := B + 1) (mem_outerHeights (hmem hP)) (by push_cast; exact hPl))
    (hA.tip_notMem_of_turns (l := -(B + 1)) (mem_outerHeights (hmem hM))
      (by push_cast; exact hMl))
    fun t ht => by
      push_cast
      exact abs_le.2 ⟨by linarith [hrise _ _ (hP.1.trans ht.1) ht.2 hM.2],
        by linarith [hrise _ _ hP.1 ht.1 (ht.2.trans hM.2)]⟩
  rw [hJ.apply_start hA] at E₁
  have hK : (0 : ℤ) ≤ F.tipErr i := by
    unfold tipErr
    have : 0 ≤ ⌈|F.tip i| / π⌉ := Int.ceil_nonneg (by positivity)
    omega
  simp only [tipPoint, tipBound]
  have b₁ : |e * ((B : ℤ) + 1)| ≤ (|e| + 1) * ((B : ℤ) + 1) := by
    rw [abs_mul, abs_of_nonneg (a := (B : ℤ) + 1) (by omega)]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hJb : |(-e + risen ρ v - risen ρ u)| ≤ |e| + 1 := hJtop ▸ hJ.abs_le_exponent hA hγ
    (mem_outerHeights ⟨by norm_num, le_rfl⟩)
  have b₂ : |(-e + risen ρ v - risen ρ u) * ((B : ℤ) + 1)| ≤ (|e| + 1) * ((B : ℤ) + 1) := by
    rw [abs_mul, abs_of_nonneg (a := (B : ℤ) + 1) (by omega)]
    exact mul_le_mul_of_nonneg_right hJb (by omega)
  rw [abs_le] at b₁ b₂ E₁ E₂ ⊢
  have p₁ : 0 ≤ (|e| + 1) * ((B : ℤ) + 1) := by positivity
  have p₂ : 0 ≤ (|e| + 1) * F.tipErr i := mul_nonneg (by positivity) hK
  rw [hP'] at E₂
  refine ⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- **The exponents of classes without negative multiplicities** and with bounded `n_z`: between
`0` and the difference of the types of the ends, as soon as the level is large. -/
theorem exponent_of_nonneg (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) {C : ℤ} (hz : |g F.z| ≤ C)
    (hlC : C + 3 * F.tipBound i B < l) (hT : 0 ≤ g (F.tipPoint n l i))
    (hB : 0 ≤ g (F.tipPoint n (-l) i)) :
    F.exponent g i ≤ 0 ∧ risen ρ v - risen ρ u ≤ F.exponent g i := by
  obtain ⟨h₁, h₂⟩ := hJ.abs_apply_tipPoint_le hA hγ hu hv hBu hBv hl hln
  rw [abs_le] at h₁ h₂ hz
  have hK : (0 : ℤ) ≤ F.tipBound i B := by
    unfold tipBound tipErr
    have : 0 ≤ ⌈|F.tip i| / π⌉ := Int.ceil_nonneg (by positivity)
    omega
  have hr : -1 ≤ risen ρ u - risen ρ v ∧ risen ρ u - risen ρ v ≤ 1 := by
    rcases risen_mem ρ u with h | h <;> rcases risen_mem ρ v with h' | h' <;> omega
  set e := F.exponent g i
  constructor
  · by_contra! h
    rw [abs_of_pos h] at h₁
    nlinarith [h₁.2, mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ e by omega)
      (show (0 : ℤ) ≤ l - F.tipBound i B by omega)]
  · by_contra! h
    have he : |e| ≤ -(e + risen ρ u - risen ρ v) + 1 :=
      abs_le.2 ⟨by omega, by omega⟩
    nlinarith [h₂.2, mul_le_mul_of_nonneg_left he hK,
      mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ -(e + risen ρ u - risen ρ v) by omega)
        (show (0 : ℤ) ≤ l - F.tipBound i B by omega)]

/-- **A non-zero exponent keeps a tip off the level zero.** -/
theorem apply_tipPoint_pos (hl : (B : ℤ) + 1 < l) (hln : l ≤ -n) (hz : 0 ≤ g F.z)
    (hlK : 3 * F.tipBound i B < l) :
    (F.exponent g i < 0 → 0 < g (F.tipPoint n l i)) ∧
      (0 < F.exponent g i + risen ρ u - risen ρ v → 0 < g (F.tipPoint n (-l) i)) := by
  obtain ⟨h₁, h₂⟩ := hJ.abs_apply_tipPoint_le hA hγ hu hv hBu hBv hl hln
  rw [abs_le] at h₁ h₂
  have hK : (0 : ℤ) ≤ F.tipBound i B := by
    unfold tipBound tipErr
    have : 0 ≤ ⌈|F.tip i| / π⌉ := Int.ceil_nonneg (by positivity)
    omega
  have hr : -1 ≤ risen ρ u - risen ρ v ∧ risen ρ u - risen ρ v ≤ 1 := by
    rcases risen_mem ρ u with h | h <;> rcases risen_mem ρ v with h' | h' <;> omega
  set e := F.exponent g i
  constructor <;> intro h
  · rw [abs_of_neg h] at h₁
    nlinarith [h₁.1, mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ -e by omega)
      (show (0 : ℤ) ≤ l - F.tipBound i B by omega)]
  · have he : |e| ≤ e + risen ρ u - risen ρ v + 1 := abs_le.2 ⟨by omega, by omega⟩
    nlinarith [h₂.1, mul_le_mul_of_nonneg_left he hK,
      mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ e + risen ρ u - risen ρ v by omega)
        (show (0 : ℤ) ≤ l - F.tipBound i B by omega)]

end IsArcJump

variable [RiemannSurface X]

/-- **The tips are moved by coboundaries.**  Over a set of ends any two of which are joined by a
function, its values at the two tips are those at the basepoint moved by the differences of
functions of the ends and multiples of the exponent. -/
theorem exists_potential {ι : Type*} (hA : F.IsWoundArc γ n i σ ρ) (hγ : IsCurveFamily γ)
    (hl : |l| ≤ |n|) (w : ι → Circle)
    (hconn : ∀ x y, ∃ g J, F.IsArcJump γ i σ ρ g (w x) (w y) J) :
    ∃ s s' : ι → ℤ, ∀ x y g J, F.IsArcJump γ i σ ρ g (w x) (w y) J →
      g (F.tipPoint n l i) = g F.z - l * F.exponent g i + s x - s y ∧
      g (F.tipPoint n (-l) i) =
        g F.z + l * (F.exponent g i + risen ρ (w x) - risen ρ (w y)) + s' x - s' y := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨o⟩⟩
  · exact ⟨0, 0, fun x => isEmptyElim x⟩
  choose c J hc using fun x => hconn x o
  refine ⟨fun x => c x (F.tipPoint n l i) - c x F.z + l * F.exponent (c x) i,
    fun x => c x (F.tipPoint n (-l) i) - c x F.z - l * (F.exponent (c x) i + risen ρ (w x)),
    fun x y g J₀ hg => ?_⟩
  have h := IsArcJump.apply_tipPoint_add_eq hA (hg.add (hc y)) (hc x) hγ hl
  have h' := IsArcJump.apply_tipPoint_add_eq (l := -l) hA (hg.add (hc y)) (hc x) hγ
    (by rwa [abs_neg])
  simp only [exponent, Pi.add_apply] at h h' ⊢
  constructor <;> linarith

variable {x y : SymmetricProductSpace X d}
  {φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ γ)) x y} {ux uy : Fin d → Circle}

omit [RiemannSurface X] in
/-- The points of a generator on the circles of a family are on lower circles. -/
theorem mem_lower_of_mem_torus {z : SymmetricProductSpace X d} {w : Fin d → Circle}
    (hz : z ∈ torus (range ∘ F.lower))
    (hw : SymmetricProductSpace.mk (fun j => γ j (w j)) = z) (j : Fin d) :
    γ j (w j) ∈ circleSet F.lower := by
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hw
  obtain ⟨m, rfl⟩ := e.surjective j
  rw [show γ (e m) (w (e m)) = p m from (congrFun he m).symm]
  exact mem_iUnion.2 ⟨m, hp m⟩

/-- **The domain of a class jumps across the wound circle**, changing at the ends of the class. -/
theorem exists_isArcJump [Nonempty X] (hA : F.IsWoundArc γ n i σ ρ) (hγ : IsCurveFamily γ)
    (hg : IsDomain (range ∘ F.lower) (range ∘ γ) φ g)
    (hx : SymmetricProductSpace.mk (fun j => γ j (ux j)) = x)
    (hy : SymmetricProductSpace.mk (fun j => γ j (uy j)) = y) :
    ∃ J, F.IsArcJump γ i σ ρ g (ux (F.idx i)) (uy (F.idx i)) J := by
  have hl := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨-, -, s, t', -, -, hs, ht', -, hj⟩ := exists_boundary_jumps hl hγ hg
  have hinj := (isClosedEmbedding_mk_curves hγ).injective
  have hs' : Circle.exp (s (F.idx i)) = uy (F.idx i) := congrFun
    (hinj (a₁ := fun j => Circle.exp (s j)) (a₂ := uy) (hs.trans hy.symm)) _
  have ht'' : Circle.exp (t' (F.idx i)) = ux (F.idx i) := congrFun
    (hinj (a₁ := fun j => Circle.exp (t' j)) (a₂ := ux) (ht'.trans hx.symm)) _
  refine ⟨fun t => crossCount (ρ t) (s (F.idx i)) (t' (F.idx i)),
    fun p hp q hq => hg.eq_of_mem_connectedComponentIn hl.isClosed_range hγ.isClosed_range hp hq,
    fun t ht hoff => hj _ _ fun c hc => hoff (mem_iUnion.2 ⟨c, hA.apply_exp t ht ▸ hc⟩),
    fun a _ b _ _ => ?_⟩
  rw [HS.crossCount_sub_crossCount, passage, passage,
    HS.windowCount_eq_of_exp_eq (hs'.trans (Circle.exp_arg _).symm),
    HS.windowCount_eq_of_exp_eq (ht''.trans (Circle.exp_arg _).symm)]

end WindFrame

end FloerTheory.TorsionNonvanishing
