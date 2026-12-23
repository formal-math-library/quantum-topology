/-
The loop of a plaquette of the Walker–Wang model runs as the projection shows.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.OtherEnd

/-!
# The loop of a plaquette and the lines of sight

The loop of a plaquette is its boundary pushed slightly into the plaquette. On the projected
lattice it has to pass under those edges that lie between it and the viewer, and over the others.
Near a node the pushed boundary consists of two ends, translated by the vector into the plaquette,
and an end of the node lies in front of it when a line of sight meets the end first. The curve
`HigherFusion.WalkerWang.plaquetteLoop` goes down and comes up just where this begins and ceases.

No end is met twice: the ends of the loop, the leg and the vector into the plaquette are in a
special position, `HigherFusion.WalkerWang.IsBalanced`.

## Main definitions

* `HigherFusion.WalkerWang.PassesBehind`: the loop passes behind an end of a node.

## Main results

* `HigherFusion.WalkerWang.chord_plaquetteLoop_iff_passesBehind`: where the loop goes down and
  where it comes up.
-/

open FurtherTheory.WalkerWang FurtherTheory.WalkerWang.OtherEnd

namespace HigherFusion.WalkerWang

open HalfSpaceLattice

/-- Seen by the viewer, the loop of a plaquette passes behind the end `e` at the node of a visit,
turning counterclockwise round the node when `ccw`: its point `p`, on the boundary translated by the
vector into the plaquette, lies behind a point of `e`. At `p` the loop runs in the direction `d`. -/
def PassesBehind (S : HalfSpaceLattice) (v : Visit) (ccw : Bool) (e : End) : Prop :=
  ∃ (p d : Fin 3 → ℝ) (r s t : ℝ), 0 < r ∧ 0 < s ∧ 0 < t ∧ r • S.endVec e = p - s • S.n ∧
    (p = v.inward + t • S.endVec v.back ∧ d = -S.endVec v.back ∨
      p = v.inward + t • S.endVec v.forth ∧ d = S.endVec v.forth) ∧
    (ccw = true ↔ 0 < det3 p d (-S.n))

section Cones

variable {a b l m P q x y z : Fin 3 → ℝ}

/-- A vector lies inside a cone exactly when it is a positive combination of its edges. -/
theorem inCone_iff_exists (h : det3 x y z ≠ 0) : InCone q x y z ↔
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ q = a • x + b • y + c • z := by
  have key : ∀ u : ℝ, 0 < u * det3 x y z ↔ 0 < u / det3 x y z := fun u =>
    mul_pos_iff.trans div_pos_iff.symm
  have hsq : 0 < det3 x y z * det3 x y z := mul_self_pos.2 h
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨_, _, _, (key _).1 h₁, (key _).1 h₂, (key _).1 h₃, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    fin_cases i <;> simp [det3] <;> ring
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    have e₁ : det3 (a • x + b • y + c • z) y z = a * det3 x y z := by simp [det3]; ring
    have e₂ : det3 x (a • x + b • y + c • z) z = b * det3 x y z := by simp [det3]; ring
    have e₃ : det3 x y (a • x + b • y + c • z) = c * det3 x y z := by simp [det3]; ring
    simp only [InCone, e₁, e₂, e₃, mul_assoc]
    exact ⟨mul_pos ha hsq, mul_pos hb hsq, mul_pos hc hsq⟩

/-- The first two edges of a cone may be exchanged. -/
theorem inCone_comm : InCone q x y z ↔ InCone q y x z := by
  have h₁ : det3 y x z = -det3 x y z := det3_swap _ _ _
  have h₂ : det3 y q z = -det3 q y z := det3_swap _ _ _
  have h₃ : det3 q x z = -det3 x q z := det3_swap _ _ _
  have h₄ : det3 y x q = -det3 x y q := det3_swap _ _ _
  simp only [InCone, h₁, h₂, h₃, h₄, neg_mul_neg]
  tauto

/-- The determinant as a linear function of its first vector. -/
def detFirst (y z : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := det3 x y z
  map_add' u v := by simp only [det3, Pi.add_apply]; ring
  map_smul' c v := by simp only [det3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The value of the linear function. -/
theorem detFirst_apply : detFirst y z x = det3 x y z := rfl

/-- The second vector repeated. -/
theorem detFirst_self : detFirst y z y = 0 := by
  simp only [detFirst_apply, det3]; ring

/-- The third vector repeated. -/
theorem detFirst_last : detFirst y z z = 0 := by
  simp only [detFirst_apply, det3]; ring

/-- The ends `a` and `b` of a loop at a node, the leg `l` and the vector `m` into the plaquette: a
nonnegative combination of the three ends is a multiple of `m`, or `m` is the difference of an end
of the loop and the leg. -/
def IsBalanced (a b l m : Fin 3 → ℝ) : Prop :=
  (∃ p q r x : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 < p + q + r ∧ p • a + q • b + r • l = x • m) ∨
    a = l + m ∨ b = l + m

/-- The ends of the loop may be exchanged. -/
theorem IsBalanced.symm (h : IsBalanced a b l m) : IsBalanced b a l m := by
  rcases h with ⟨p, q, r, x, hp, hq, hr, hs, h⟩ | h | h
  · exact Or.inl ⟨q, p, r, x, hq, hp, hr, by linarith, by rw [← h, add_comm (q • b)]⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- The two ends of the loop are not each behind the other one's half. -/
theorem not_inCone_both (hm : det3 a m P ≠ 0) (h : InCone b a m P) : ¬InCone a b m P := by
  rintro ⟨-, -, k₃⟩
  obtain ⟨h₁, -, h₃⟩ := h
  have e : det3 b m a = -det3 a m b := by unfold det3; ring
  rw [e] at k₃
  nlinarith [mul_pos h₁ h₃, mul_pos (mul_self_pos.2 hm) k₃]

/-- A leg that differs from an end of the loop by the vector into the plaquette is not met on the
half of this end. -/
theorem not_inCone_of_eq_add (ha : det3 a m P ≠ 0) (h : a = l + m) : ¬InCone l a m P := by
  intro h₁
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := (inCone_iff_exists ha).1 h₁
  have k := congrArg (detFirst a P) (eq_sub_of_add_eq h.symm ▸ e)
  simp only [map_sub, map_add, map_smul, smul_eq_mul, detFirst_self, detFirst_last, mul_zero,
    add_zero, zero_add, zero_sub, detFirst_apply] at k
  have hm : det3 m a P ≠ 0 := by rwa [det3_swap, neg_ne_zero]
  exact mul_ne_zero (by positivity : 1 + β ≠ 0) hm (by linarith)

/-- A nonnegative combination of three numbers that vanishes, with positive factors. -/
theorem not_sum_eq_zero {p q r α β γ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 0 < p + q + r) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    p * α + q * β + r * γ ≠ 0 := by
  intro h0
  have h₁ := mul_nonneg hp hα.le
  have h₂ := mul_nonneg hq hβ.le
  have h₃ := mul_nonneg hr hγ.le
  have hp0 := (mul_eq_zero.1 (by linarith : p * α = 0)).resolve_right hα.ne'
  have hq0 := (mul_eq_zero.1 (by linarith : q * β = 0)).resolve_right hβ.ne'
  have hr0 := (mul_eq_zero.1 (by linarith : r * γ = 0)).resolve_right hγ.ne'
  linarith

/-- If the loop passes behind its second end on the first half, then not behind the leg on the
second half. -/
theorem IsBalanced.not_inCone (h : IsBalanced a b l m) (ha : det3 a m P ≠ 0)
    (hb : det3 b m P ≠ 0) (h₁ : InCone b a m P) : ¬InCone l b m P := by
  intro h₂
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := (inCone_iff_exists ha).1 h₁
  obtain ⟨α', β', γ', hα', hβ', hγ', e'⟩ := (inCone_iff_exists hb).1 h₂
  rcases h with ⟨p, q, r, x, hp, hq, hr, hs, h⟩ | h | h
  · have k := congrArg (detFirst m P) e
    have k' := congrArg (detFirst m P) e'
    have k'' := congrArg (detFirst m P) h
    simp only [map_add, map_smul, smul_eq_mul, detFirst_self, detFirst_last, mul_zero, add_zero]
      at k k' k''
    rw [k', k] at k''
    refine not_sum_eq_zero hp hq hr hs one_pos hα (mul_pos hα' hα) ?_
    exact (mul_eq_zero.1 (by linarith : _ * detFirst m P a = 0)).resolve_right ha
  · refine not_inCone_both ha h₁ ((inCone_iff_exists hb).2
      ⟨α', β' + 1, γ', hα', by positivity, hγ', ?_⟩)
    rw [h, e']
    module
  · exact not_inCone_of_eq_add hb h h₂

/-- The loop does not pass behind the leg on both halves. -/
theorem IsBalanced.not_inCone_leg (h : IsBalanced a b l m) (ha : det3 a m P ≠ 0)
    (hb : det3 b m P ≠ 0) (h₁ : InCone l a m P) : ¬InCone l b m P := by
  intro h₂
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := (inCone_iff_exists ha).1 h₁
  obtain ⟨α', β', γ', hα', hβ', hγ', e'⟩ := (inCone_iff_exists hb).1 h₂
  rcases h with ⟨p, q, r, x, hp, hq, hr, hs, h⟩ | h | h
  · have k := congrArg (detFirst m P) e
    have k' := congrArg (detFirst m P) e'
    have k'' := congrArg (detFirst m P) h
    simp only [map_add, map_smul, smul_eq_mul, detFirst_self, detFirst_last, mul_zero, add_zero]
      at k k' k''
    refine not_sum_eq_zero hp hq hr hs hα' hα (mul_pos hα' hα) ?_
    refine (mul_eq_zero.1 (?_ : _ * detFirst m P a = 0)).resolve_right ha
    linear_combination α' * k'' - q * (k'.symm.trans k) - α' * r * k
  · exact not_inCone_of_eq_add ha h h₁
  · exact not_inCone_of_eq_add hb h h₂

/-- The loop passes behind the leg alone on the side on which it does not meet its other end. -/
theorem IsBalanced.isCounterclockwise_iff {S : HalfSpaceLattice} (h : IsBalanced a b l m)
    (ha : det3 a m (-S.n) ≠ 0) (hb : det3 b m (-S.n) ≠ 0) (h₁ : InCone l a m (-S.n))
    (h₂ : ¬InCone b a m (-S.n)) : S.IsCounterclockwise a b l ↔ ¬0 < det3 a m (-S.n) := by
  set P := -S.n with hP
  obtain ⟨α, β, γ, hα, hβ, hγ, e⟩ := (inCone_iff_exists ha).1 h₁
  rcases h with ⟨p, q, r, x, hp, hq, hr, hs, h⟩ | h | h
  · have k := congrArg (detFirst m P) e
    have k'' := congrArg (detFirst m P) h
    have j := congrArg (detFirst a P) e
    have j' := congrArg (detFirst b P) e
    simp only [map_add, map_smul, smul_eq_mul, detFirst_self, detFirst_last, mul_zero, add_zero,
      zero_add, detFirst_apply] at k k'' j j'
    rw [k] at k''
    have hq0 : 0 < q := by
      refine lt_of_le_of_ne hq fun h0 => ?_
      refine not_sum_eq_zero hp hq hr hs one_pos one_pos hα ?_
      exact (mul_eq_zero.1 (by rw [← h0] at k'' ⊢; linarith : _ * det3 a m P = 0)).resolve_right ha
    have hsum : q * det3 b m P = -((p + r * α) * det3 a m P) := by linarith
    have hc : 0 ≤ p + r * α := add_nonneg hp (mul_nonneg hr hα.le)
    have s₁ : det3 b l P = -(α * det3 a b P + β * det3 m b P) := by rw [det3_swap, j']
    have s₂ : det3 m b P = -det3 b m P := det3_swap _ _ _
    have s₃ : det3 l a P = -(β * det3 a m P) := by rw [j, det3_swap]; ring
    simp only [IsCounterclockwise, ← hP, s₁, s₂, s₃]
    rcases lt_or_gt_of_ne ha with k | k
    · have ht : 0 < det3 b m P := by
        refine lt_of_le_of_ne (le_of_mul_le_mul_left ?_ hq0) hb.symm
        rw [hsum, mul_zero]
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hc k.le)
      have hβ' : 0 < -(β * det3 a m P) := neg_pos.2 (mul_neg_of_pos_of_neg hβ k)
      refine iff_of_true ?_ k.not_gt
      rcases lt_or_ge 0 (det3 a b P) with h0 | h0
      · exact Or.inr (Or.inr ⟨hβ', h0⟩)
      · refine Or.inr (Or.inl ⟨?_, hβ'⟩)
        nlinarith [mul_pos hβ ht, mul_nonneg hα.le (neg_nonneg.2 h0)]
    · have ht : det3 b m P < 0 := by
        refine lt_of_le_of_ne (le_of_mul_le_mul_left ?_ hq0) hb
        rw [hsum, mul_zero]
        exact neg_nonpos.2 (mul_nonneg hc k.le)
      refine iff_of_false ?_ (not_not.2 k)
      have hβ' := mul_pos hβ k
      rintro (⟨h0, h1⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
      · nlinarith [mul_pos hα h0, mul_pos hβ (neg_pos.2 ht)]
      · linarith
      · linarith
  · exact absurd h₁ (not_inCone_of_eq_add ha h)
  · refine absurd ((inCone_iff_exists ha).2 ⟨α, β + 1, γ, hα, by positivity, hγ, ?_⟩) h₂
    rw [h, e]
    module

end Cones

variable {S : HalfSpaceLattice}

section Ends

/-- The component along `f` of a cubic end. -/
theorem height_eq (d : Fin 3 × Bool) : height S d = ∑ i, S.endVec (Sum.inl d) i * S.f i := by
  rw [endVec_inl_dot, height]
  split_ifs <;> ring

/-- A relation between the ends and the vector into the plaquette, in coordinates. -/
theorem isBalanced_of_forall {a b l m : Fin 3 → ℝ} (p q r x : ℝ)
    (h : ∀ i, p * a i + q * b i + r * l i = x * m i) (hp : 0 ≤ p := by norm_num)
    (hq : 0 ≤ q := by norm_num) (hr : 0 ≤ r := by norm_num) (hs : 0 < p + q + r := by norm_num) :
    IsBalanced a b l m :=
  Or.inl ⟨p, q, r, x, hp, hq, hr, hs, funext h⟩

/-- Where the loop goes from the cubic end `u` to the segment and the leg is the cubic end `d`, the
three ends at the node are balanced. -/
theorem isBalanced_of_inl {x : Node} {u w d : Fin 3 × Bool} {s : Bool} (huw : u.1 ≠ w.1)
    (hu : Sum.inl u ∈ S.ends x) (hd : Sum.inl d ∈ S.ends x) (hdu : d ≠ u)
    (hs : OnCorner S x u w (Sum.inr s)) (hns : Sum.inr (!s) ∉ S.ends x) :
    IsBalanced (S.endVec (Sum.inl u)) (S.endVec (Sum.inr s)) (S.endVec (Sum.inl d))
      (diag u w) := by
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and] at hu hd hns
  by_cases h₁ : d.1 = u.1
  · obtain ⟨k, c⟩ := u
    obtain ⟨k', c'⟩ := d
    obtain rfl : k' = k := h₁
    by_cases hc : c' = c
    · exact absurd (congrArg (Prod.mk k') hc) hdu
    · refine isBalanced_of_forall 1 0 1 0 fun i => ?_
      cases c <;> cases c' <;> simp [endVec, axisVec] at hc ⊢
      all_goals split_ifs <;> norm_num
  by_cases h₂ : d.1 = w.1
  · obtain ⟨k, c⟩ := w
    obtain ⟨k', c'⟩ := d
    obtain rfl : k' = k := h₂
    by_cases hc : c' = c
    · subst hc
      exact isBalanced_of_forall 1 0 1 1 fun i => by simp [endVec, diag]
    · refine Or.inr (Or.inl (funext fun i => ?_))
      cases c <;> cases c' <;> simp [endVec, diag, axisVec] at hc ⊢
      all_goals split_ifs <;> norm_num
  -- the leg is along the third axis
  set σ : ℝ := if s then 1 else -1 with hσ
  have hf : ∀ i, S.endVec (Sum.inr s) i = σ * (height S u * axisVec u i +
      height S w * axisVec w i + height S d * axisVec d i) := by
    intro i
    have key : S.f i = height S u * axisVec u i + height S w * axisVec w i +
        height S d * axisVec d i := by
      obtain ⟨u, cu⟩ := u
      obtain ⟨w, cw⟩ := w
      obtain ⟨d, cd⟩ := d
      have h : ∀ i u w d : Fin 3, u ≠ w → d ≠ u → d ≠ w → i = u ∨ i = w ∨ i = d := by decide
      replace h := h i u w d huw h₁ h₂
      simp only at huw h₁ h₂
      rcases h with rfl | rfl | rfl
      · cases cu <;> simp [height, axisVec, huw, Ne.symm h₁]
      · cases cw <;> simp [height, axisVec, huw.symm, Ne.symm h₂]
      · cases cd <;> simp [height, axisVec, h₁, h₂]
    rw [← key, hσ]
    cases s <;> simp [endVec]
  have hsign : 0 ≤ σ * (height S w - height S u) ∧ 0 ≤ -σ * height S d := by
    have hl := S.leaves_inl_of_isEndAt hd
    simp only [leaves, ← height_eq, decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at hl
    have hx := x.2.isLt
    have hux : (S.nodeOf x.1 u : ℕ) = x.2 := congrArg Fin.val hu.2
    cases s
    · simp only [OnCorner, Bool.false_eq_true, if_false] at hs
      simp only [Bool.not_false, IsEndAt] at hns
      have hlt : height S w < height S u := height_lt_of_nodeOf_lt (p := x.1) (by omega)
      have := hl.2 (by omega)
      constructor <;> simp only [hσ, Bool.false_eq_true, if_false] <;> linarith
    · simp only [OnCorner, if_true] at hs
      simp only [Bool.not_true, IsEndAt] at hns
      have hlt : height S u < height S w := height_lt_of_nodeOf_lt (p := x.1) (by omega)
      have := hl.1 (by omega)
      constructor <;> simp only [hσ, if_true] <;> linarith
  refine isBalanced_of_forall (σ * (height S w - height S u)) 1 (-σ * height S d)
    (σ * height S w) (fun i => ?_) hsign.1 zero_le_one hsign.2 (by linarith [hsign.1, hsign.2])
  simp only [hf, diag]
  simp only [endVec]
  ring

/-- The sum of two axes in the other order. -/
theorem diag_comm (u w : Fin 3 × Bool) : diag u w = diag w u := funext fun _ => add_comm _ _

/-- The axes of a corner may be exchanged. -/
theorem onCorner_comm {x : Node} {u w : Fin 3 × Bool} {e : End} :
    OnCorner S x u w e ↔ OnCorner S x w u e := by
  rcases e with d | s
  · exact or_comm
  · simp only [OnCorner, min_comm (S.nodeOf x.1 w : ℕ), max_comm (S.nodeOf x.1 w : ℕ)]

/-- Where the loop goes from a cubic end to the segment the ends are balanced. -/
theorem isBalanced_inl_inr {x : Node} {u w d : Fin 3 × Bool} {s : Bool} {l : End}
    (huw : u.1 ≠ w.1) (hd : OnCorner S x u w (Sum.inl d)) (hs : OnCorner S x u w (Sum.inr s))
    (hl : ∀ e, e = l ↔ e ∈ S.ends x ∧ e ≠ Sum.inl d ∧ e ≠ Sum.inr s)
    (hdx : Sum.inl d ∈ S.ends x) :
    IsBalanced (S.endVec (Sum.inl d)) (S.endVec (Sum.inr s)) (S.endVec l) (diag u w) := by
  wlog hdu : d = u generalizing u w
  · rw [diag_comm]
    exact this huw.symm (onCorner_comm.1 hd) (onCorner_comm.1 hs) (hd.resolve_left hdu)
  subst hdu
  obtain ⟨hlx, hld, hls⟩ := (hl l).1 rfl
  rcases l with c | t
  · refine isBalanced_of_inl huw hdx hlx (fun h => hld (congrArg _ h)) hs fun h => ?_
    have := (hl _).2 ⟨h, by simp, by simp⟩
    simp at this
  · obtain rfl : t = !s := by cases s <;> cases t <;> simp at hls ⊢
    refine isBalanced_of_forall 0 1 1 0 fun i => ?_
    cases s <;> simp [endVec]

/-- **The ends at a node of a loop and the vector into its plaquette are balanced.** -/
theorem isBalanced_visit (P : Plaquette) (i : Fin (loopLength S P)) :
    IsBalanced (S.endVec (visit S P i).back) (S.endVec (visit S P i).forth)
      (S.endVec (S.leg (visit S P i))) (visit S P i).inward := by
  obtain ⟨u, w, huw, hm, -, hb, hf⟩ := exists_corner P i
  obtain ⟨hbx, hfx, hbf⟩ := visit_mem_ends (S := S) P i
  have hl := S.leg_iff P i
  rw [hm]
  generalize S.leg (visit S P i) = l at hl ⊢
  generalize (visit S P i).back = a at *
  generalize (visit S P i).forth = b at *
  rcases a with d | s <;> rcases b with d' | s'
  · have : diag u w = S.endVec (Sum.inl d) + S.endVec (Sum.inl d') := by
      rcases hb with rfl | rfl <;> rcases hf with rfl | rfl
      · exact absurd rfl hbf
      · rfl
      · exact diag_comm _ _
      · exact absurd rfl hbf
    exact isBalanced_of_forall 1 1 0 1 fun i => by rw [this, Pi.add_apply]; ring
  · exact isBalanced_inl_inr huw hb hf hl hbx
  · refine (isBalanced_inl_inr huw hf hb (fun e => ?_) hfx).symm
    rw [hl, and_comm (a := e ≠ Sum.inr s)]
  · obtain rfl : s' = !s := by cases s <;> cases s' <;> simp at hbf ⊢
    refine isBalanced_of_forall 1 1 0 0 fun i => ?_
    cases s <;> simp [endVec]

/-- The viewer sees no end of the loop along the vector into the plaquette. -/
theorem det3_inward_ne_zero (P : Plaquette) (i : Fin (loopLength S P)) :
    det3 (S.endVec (visit S P i).back) (visit S P i).inward (-S.n) ≠ 0 ∧
      det3 (S.endVec (visit S P i).forth) (visit S P i).inward (-S.n) ≠ 0 := by
  obtain ⟨u, w, huw, hm, -, hb, hf⟩ := exists_corner P i
  have key : ∀ e, OnCorner S (visit S P i).node u w e →
      det3 (S.endVec e) (diag u w) (-S.n) ≠ 0 := by
    rintro (d | s) h
    · rcases h with rfl | rfl
      · exact det3_axis_ne_zero huw
      · rw [diag_comm]
        exact det3_axis_ne_zero huw.symm
    · have hne := det3_segment_ne_zero (S := S) huw
      cases s
      · intro h0
        apply hne
        simp only [det3, endVec, Bool.false_eq_true, if_false] at h0 ⊢
        linarith
      · simpa [endVec] using hne
  rw [hm]
  exact ⟨key _ hb, key _ hf⟩

/-- The slots of a visit follow each other clockwise exactly when the ends of the loop, exchanged,
and the leg follow each other counterclockwise. -/
theorem visitOri_eq_false_iff (P : Plaquette) (i : Fin (loopLength S P)) :
    visitOri S P i = false ↔ S.IsCounterclockwise (S.endVec (visit S P i).forth)
      (S.endVec (visit S P i).back) (S.endVec (S.leg (visit S P i))) := by
  constructor
  · intro h
    have := isCounterclockwise_slotEnd (S := S) P i 1
    rw [h] at this
    exact this
  · intro h
    rw [← Bool.not_eq_true]
    intro h'
    simp only [visitOri, decide_eq_true_eq] at h'
    exact not_isCounterclockwise_swap S (isCounterclockwise_rotate (isCounterclockwise_rotate h))
      (isCounterclockwise_rotate (isCounterclockwise_rotate h'))

end Ends

section Passages

/-- The loop passes behind an end when the end lies in one of the two cones from the loop to the
viewer. -/
theorem passesBehind_iff {v : Visit} {c : Bool} {e : End}
    (ha : det3 (S.endVec v.back) v.inward (-S.n) ≠ 0)
    (hb : det3 v.inward (S.endVec v.forth) (-S.n) ≠ 0) :
    PassesBehind S v c e ↔
      InCone (S.endVec e) (S.endVec v.back) v.inward (-S.n) ∧
          (c = true ↔ 0 < det3 (S.endVec v.back) v.inward (-S.n)) ∨
        InCone (S.endVec e) v.inward (S.endVec v.forth) (-S.n) ∧
          (c = true ↔ 0 < det3 v.inward (S.endVec v.forth) (-S.n)) := by
  rw [inCone_iff_exists ha, inCone_iff_exists hb]
  have e₁ : ∀ t : ℝ, det3 (v.inward + t • S.endVec v.back) (-S.endVec v.back) (-S.n) =
      det3 (S.endVec v.back) v.inward (-S.n) := fun t => by
    simp only [det3, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have e₂ : ∀ t : ℝ, det3 (v.inward + t • S.endVec v.forth) (S.endVec v.forth) (-S.n) =
      det3 v.inward (S.endVec v.forth) (-S.n) := fun t => by
    simp only [det3, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨p, d, r, s, t, hr, hs, ht, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hc⟩
    · refine Or.inl ⟨⟨r⁻¹ * t, r⁻¹, r⁻¹ * s, by positivity, by positivity, by positivity, ?_⟩,
        hc.trans (by rw [e₁])⟩
      rw [← inv_smul_smul₀ hr.ne' (S.endVec e), h]
      module
    · refine Or.inr ⟨⟨r⁻¹, r⁻¹ * t, r⁻¹ * s, by positivity, by positivity, by positivity, ?_⟩,
        hc.trans (by rw [e₂])⟩
      rw [← inv_smul_smul₀ hr.ne' (S.endVec e), h]
      module
  · rintro (⟨⟨x, y, z, hx, hy, hz, h⟩, hc⟩ | ⟨⟨x, y, z, hx, hy, hz, h⟩, hc⟩)
    · refine ⟨_, _, y⁻¹, y⁻¹ * z, y⁻¹ * x, by positivity, by positivity, by positivity, ?_,
        Or.inl ⟨rfl, rfl⟩, hc.trans (by rw [e₁])⟩
      rw [h]
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hy.ne']
      module
    · refine ⟨_, _, x⁻¹, x⁻¹ * z, x⁻¹ * y, by positivity, by positivity, by positivity, ?_,
        Or.inr ⟨rfl, rfl⟩, hc.trans (by rw [e₂])⟩
      rw [h]
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hx.ne']
      module

/-- Whether the loop passes behind the end in a slot, one way round: `A₁` and `A₂` stand for the
second end and the leg on the first half, which turns counterclockwise when `c`, and `B₀` and `B₂`
for the first end and the leg on the second half, with `c'`. -/
def behindCode (c c' A₁ A₂ B₀ B₂ t : Bool) : Fin 3 → Bool :=
  ![B₀ && t == c', A₁ && t == c, A₂ && t == c || B₂ && t == c']

/-- What the loop passes under at a node, from the ends that it passes behind. -/
def routeCode (c c' A₁ A₂ B₀ B₂ : Bool) : Option (Fin 3 × Bool) :=
  if A₁ && A₂ then some (0, !c) else if A₁ then some (1, c) else if A₂ then some (2, c)
  else if B₀ && B₂ then some (1, !c') else if B₀ then some (0, c')
  else if B₂ then some (2, c') else none

/-- The dips of a loop that passes behind no end twice. -/
theorem dips_routeCode : ∀ (o c c' A₁ A₂ B₀ B₂ : Bool), (A₁ && B₀) = false →
    (A₁ && B₂) = false → (A₂ && B₀) = false → (A₂ && B₂) = false → (A₂ && !A₁ → o = !c) →
    (B₂ && !B₀ → o = !c') → ∀ j : Fin 3,
      ((Patch.dips o (routeCode c c' A₁ A₂ B₀ B₂)).map Prod.fst = some j ↔
        (behindCode c c' A₁ A₂ B₀ B₂ true (Patch.succSlot o j) &&
            !behindCode c c' A₁ A₂ B₀ B₂ true j ||
          behindCode c c' A₁ A₂ B₀ B₂ false j &&
            !behindCode c c' A₁ A₂ B₀ B₂ false (Patch.succSlot o j)) = true) ∧
      ((Patch.dips o (routeCode c c' A₁ A₂ B₀ B₂)).map Prod.snd = some j ↔
        (behindCode c c' A₁ A₂ B₀ B₂ true j &&
            !behindCode c c' A₁ A₂ B₀ B₂ true (Patch.succSlot o j) ||
          behindCode c c' A₁ A₂ B₀ B₂ false (Patch.succSlot o j) &&
            !behindCode c c' A₁ A₂ B₀ B₂ false j) = true) := by
  decide

/-- What the loop passes under at a node is read off the cones. -/
theorem route_eq_routeCode (v : Visit) {c c' A₁ A₂ B₀ B₂ : Bool}
    (hc : c = true ↔ 0 < det3 (S.endVec v.back) v.inward (-S.n))
    (hc' : c' = true ↔ 0 < det3 v.inward (S.endVec v.forth) (-S.n))
    (h₁ : A₁ = true ↔ InCone (S.endVec v.forth) (S.endVec v.back) v.inward (-S.n))
    (h₂ : A₂ = true ↔ InCone (S.endVec (S.leg v)) (S.endVec v.back) v.inward (-S.n))
    (k₀ : B₀ = true ↔ InCone (S.endVec v.back) v.inward (S.endVec v.forth) (-S.n))
    (k₂ : B₂ = true ↔ InCone (S.endVec (S.leg v)) v.inward (S.endVec v.forth) (-S.n)) :
    S.route v = routeCode c c' A₁ A₂ B₀ B₂ := by
  simp only [HalfSpaceLattice.route, routeCode, ← hc, ← hc', ← h₁, ← h₂, ← k₀, ← k₂,
    Bool.and_eq_true, Bool.decide_eq_true]

/-- Where a loop goes down and comes up at a node, for balanced ends. -/
theorem dips_route_of_isBalanced (v : Visit) {o : Bool}
    (ha : det3 (S.endVec v.back) v.inward (-S.n) ≠ 0)
    (hb : det3 (S.endVec v.forth) v.inward (-S.n) ≠ 0)
    (hbal : IsBalanced (S.endVec v.back) (S.endVec v.forth) (S.endVec (S.leg v)) v.inward)
    (ho : o = true ↔
      S.IsCounterclockwise (S.endVec v.back) (S.endVec v.forth) (S.endVec (S.leg v)))
    (ho' : o = false ↔
      S.IsCounterclockwise (S.endVec v.forth) (S.endVec v.back) (S.endVec (S.leg v)))
    {behind : Bool → Fin 3 → Prop}
    (hbehind : ∀ t k, behind t k ↔ PassesBehind S v t (![v.back, v.forth, S.leg v] k))
    (j : Fin 3) :
    ((Patch.dips o (S.route v)).map Prod.fst = some j ↔
        behind true (Patch.succSlot o j) ∧ ¬behind true j ∨
          behind false j ∧ ¬behind false (Patch.succSlot o j)) ∧
      ((Patch.dips o (S.route v)).map Prod.snd = some j ↔
        behind true j ∧ ¬behind true (Patch.succSlot o j) ∨
          behind false (Patch.succSlot o j) ∧ ¬behind false j) := by
  have hb' : det3 v.inward (S.endVec v.forth) (-S.n) ≠ 0 := by
    rw [det3_swap]; exact neg_ne_zero.2 hb
  have bool : ∀ p : Prop, ∃ t : Bool, t = true ↔ p := fun p => by
    classical exact ⟨decide p, decide_eq_true_iff⟩
  obtain ⟨c, hc⟩ := bool (0 < det3 (S.endVec v.back) v.inward (-S.n))
  obtain ⟨c', hc'⟩ := bool (0 < det3 v.inward (S.endVec v.forth) (-S.n))
  obtain ⟨A₁, h₁⟩ := bool (InCone (S.endVec v.forth) (S.endVec v.back) v.inward (-S.n))
  obtain ⟨A₂, h₂⟩ := bool (InCone (S.endVec (S.leg v)) (S.endVec v.back) v.inward (-S.n))
  obtain ⟨B₀, k₀⟩ := bool (InCone (S.endVec v.back) v.inward (S.endVec v.forth) (-S.n))
  obtain ⟨B₂, k₂⟩ := bool (InCone (S.endVec (S.leg v)) v.inward (S.endVec v.forth) (-S.n))
  replace hbehind : ∀ t k, behind t k ↔ behindCode c c' A₁ A₂ B₀ B₂ t k = true := by
    intro t k
    have hself : ∀ x : Fin 3 → ℝ, det3 x x (-S.n) = 0 := fun x => by simp only [det3]; ring
    have e₀ : ¬InCone (S.endVec v.back) (S.endVec v.back) v.inward (-S.n) := fun h => by
      simpa [hself] using h.2.1
    have e₁ : ¬InCone (S.endVec v.forth) v.inward (S.endVec v.forth) (-S.n) := fun h => by
      simpa [hself] using h.1
    have hbool : ∀ x y : Bool, (x == y) = true ↔ (x = true ↔ y = true) := by decide
    rw [hbehind, passesBehind_iff ha hb', ← hc, ← hc']
    match k with
    | 0 =>
      simp only [behindCode, Matrix.cons_val_zero, e₀, false_and, false_or, ← k₀,
        Bool.and_eq_true, hbool]
    | 1 =>
      simp only [behindCode, Matrix.cons_val_one, Matrix.cons_val_zero, e₁, false_and, or_false,
        ← h₁, Bool.and_eq_true, hbool]
    | 2 =>
      simp only [behindCode, Matrix.cons_val, ← h₂, ← k₂, Bool.and_eq_true, Bool.or_eq_true,
        hbool]
  rw [route_eq_routeCode v hc hc' h₁ h₂ k₀ k₂]
  simp only [hbehind]
  have key := dips_routeCode o c c' A₁ A₂ B₀ B₂ ?_ ?_ ?_ ?_ ?_ ?_ j
  · simpa only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
      using key
  all_goals simp only [← Bool.not_eq_true, h₁, h₂, k₀, k₂, Bool.and_eq_true,
    Bool.not_eq_true', inCone_comm (x := v.inward)]
  · exact fun h => not_inCone_both ha h.1 h.2
  · exact fun h => hbal.not_inCone ha hb h.1 h.2
  · exact fun h => hbal.symm.not_inCone hb ha h.2 h.1
  · exact fun h => hbal.not_inCone_leg ha hb h.1 h.2
  · rintro ⟨h, h'⟩
    have := hbal.isCounterclockwise_iff ha hb h h'
    rw [Bool.eq_iff_iff, ho, this, Bool.not_eq_true', ← Bool.not_eq_true, hc]
  · rintro ⟨h, h'⟩
    have := hbal.symm.isCounterclockwise_iff hb ha h h'
    have e : o = false ↔ c' = true := by
      rw [ho', this, hc', det3_swap, neg_pos]
      exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hb'.symm, fun h => h.not_gt⟩
    cases o <;> cases c' <;> simp at e ⊢

/-- **The loop of a plaquette runs as the projection shows.** Coming to a node along an end of the
loop, in slot `0`, it goes down through the corner after slot `j` exactly when it begins there to
pass behind an end of the node; to slot `1` it comes up through the corner where this ceases. When
it passes behind no end, it stays in the upper sheet. -/
theorem chord_plaquetteLoop_iff_passesBehind (P : Plaquette) (i : Fin (loopLength S P))
    (j : Fin 3)
    (x : (Patch.prism (visitOri S P)).SidePoint (plaquetteLoop S P).mid (plaquetteLoop S P).corner)
    (hx : x.2.1 = false) :
    let next := Patch.succSlot (visitOri S P i)
    let behind ccw k := PassesBehind S (visit S P i) ccw (slotEnd S P i k)
    let y := (plaquetteLoop S P).chord x
    (x.1 = (false, i, 0) → (y.1 = (false, i, j) ∧ y.2.1 = true ↔
        behind true (next j) ∧ ¬behind true j ∨ behind false j ∧ ¬behind false (next j))) ∧
      (x.1 = (false, i, 1) → (y.1 = (false, i, j) ∧ y.2.1 = true ↔
        behind true j ∧ ¬behind true (next j) ∨ behind false (next j) ∧ ¬behind false j)) := by
  intro next behind y
  obtain ⟨ha, hb⟩ := det3_inward_ne_zero (S := S) P i
  have hori : visitOri S P i = true ↔ S.IsCounterclockwise (S.endVec (visit S P i).back)
      (S.endVec (visit S P i).forth) (S.endVec (S.leg (visit S P i))) := by
    classical exact decide_eq_true_iff
  obtain ⟨h₁, h₂⟩ := dips_route_of_isBalanced (visit S P i) ha hb (isBalanced_visit P i) hori
    (visitOri_eq_false_iff P i) (behind := behind) (fun _ _ => Iff.rfl) j
  obtain ⟨⟨s, i', k⟩, c, t, n⟩ := x
  obtain rfl : c = false := hx
  have hon := (Patch.onSide_point (visitOri S P) (fun i => S.route (visit S P i))
    ⟨(s, i', k), false, t, n⟩).2
  obtain rfl : t = true := by
    cases t
    · cases Patch.dips (visitOri S P i') (S.route (visit S P i')) <;> simp [Patch.onSide] at hon
    · rfl
  obtain ⟨e₁, e₂, -⟩ := Patch.chord_sides (visitOri S P) (fun i => S.route (visit S P i))
    ⟨(s, i', k), false, true, n⟩
  have e : ∀ d : Patch.Dart (loopLength S P), (y.1 = d ∧ y.2.1 = true ↔ _ = d ∧ _ = true) :=
    fun _ => and_congr (Eq.congr_left e₁) (Eq.congr_left e₂)
  refine ⟨fun h => (e _).trans ?_, fun h => (e _).trans ?_⟩ <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · rw [← h₁]
    cases Patch.dips (visitOri S P i') (S.route (visit S P i')) <;> simp [Patch.partner]
  · rw [← h₂]
    cases Patch.dips (visitOri S P i') (S.route (visit S P i')) <;> simp [Patch.partner]

end Passages

end HigherFusion.WalkerWang
