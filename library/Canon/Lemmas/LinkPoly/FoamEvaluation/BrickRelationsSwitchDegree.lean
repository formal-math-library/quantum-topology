/-
The degrees of the colourings at a switch window.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchKernel
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebDegree

/-!
# The evaluation of the switch

The families with different heights below and above the window correspond, with equal degrees, in
the two squares.  The others are those of the height with a pigment moved, their degree being that
of the height changed by the numbers of movers above and below the pigment.

* `GlFoam.Brick.windowTurn`, `GlFoam.Brick.turning_add_single`: the rotation number of a change at
  the brick of a window, with `GlFoam.Brick.windowTurn_step` for a step.
* `GlFoam.Brick.IsSwitchWindow.familyDegree_move`, `familyDegree_of_step`.
* `GlFoam.Brick.IsSwitchWindow.moyEvaluation_switch`: the relation of the three evaluations.
-/

namespace GlFoam

namespace Brick

variable {N : ℕ}

/-- The count at the corners near a brick, between columns of heights `L` and `R` and between the
values `D` below and `U` above, as a function of its own value `x`. -/
def windowTurn (D U L R x : ℤ) : ℤ :=
  (if D < x ∧ L < x then 1 else 0) + (if x < U ∧ L < U then 1 else 0) -
    (if x < R ∧ x < U then 1 else 0) - if D < R ∧ D < x then 1 else 0

/-- The change of the rotation number by a change at one brick between constant columns. -/
theorem turning_add_single {g : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (hL : g (upperLeft p) = g (lowerLeft p))
    (hR : g (upperRight p) = g (lowerRight p)) (m : ℤ) :
    turning (g + Finsupp.single p m) - turning g =
      windowTurn (g (below p)) (g (above p)) (g (lowerLeft p)) (g (lowerRight p)) (g p + m) -
        windowTurn (g (below p)) (g (above p)) (g (lowerLeft p)) (g (lowerRight p)) (g p) := by
  obtain ⟨i, j⟩ := p
  rw [turning_sub_eq_sum
    (S := {(i, j), (i, j + 1), (i + 1, j), (i + 1, j - 1)}) fun q hq => ?_]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at hL hR ⊢
    have hval : ∀ q, (g + Finsupp.single (i, j) m) q = g q + if q = (i, j) then m else 0 :=
      fun q => by simp [Finsupp.single_apply, eq_comm]
    have e₁ : (i + 1 - 1, j) = ((i, j) : ℤ × ℤ) := by simp
    have e₂ : (i + 1 - 1, j + 1) = ((i, j + 1) : ℤ × ℤ) := by simp
    simp only [cornerTurn, windowTurn, hval, hL, hR, add_sub_cancel_right, sub_add_cancel,
      Prod.mk.injEq, add_eq_left, sub_eq_self, one_ne_zero, and_false, false_and,
      and_true, if_false, if_true, add_zero, lt_irrefl, sub_zero, zero_sub]
    generalize g (i, j) = x, g (i, j - 1) = D, g (i, j + 1) = U, g (i - 1, j) = L,
      g (i + 1, j - 1) = R, g (i - 1, j + 1 + 1) = L', g (i + 1, j - 1 - 1) = R'
    omega
  · obtain ⟨a, b⟩ := q
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hq
    refine cornerTurn_congr ?_ ?_ ?_ ?_ <;>
      simp [Finsupp.single_apply, Prod.ext_iff] <;> omega

/-- The count for a raising between level bricks below and above. -/
theorem windowTurn_raise (P L R : ℤ) :
    windowTurn P P L R (P + 1) - windowTurn P P L R P =
      (if L ≤ P then 1 else 0) - if P < R then 1 else 0 := by
  simp only [windowTurn, lt_irrefl, false_and, and_false, if_false, lt_add_iff_pos_right,
    zero_lt_one, true_and, Int.lt_add_one_iff]
  simp [show ¬ P + 1 < P from (le_add_of_nonneg_right zero_le_one).not_gt]

/-- The count for a lowering between level bricks below and above. -/
theorem windowTurn_lower (P L R : ℤ) :
    windowTurn P P L R (P + -1) - windowTurn P P L R P =
      (if L < P then 1 else 0) - if P ≤ R then 1 else 0 := by
  simp only [windowTurn, lt_irrefl, false_and, and_false, if_false]
  simp [show ¬ P < P + -1 from (add_le_of_le_of_nonpos le_rfl (by norm_num)).not_gt, show P + -1 < P
      by omega]
  split_ifs <;> omega

/-- The values of a pigment of a family of the raised square at the window, in which it is lowered
by `δ` on passing to the other square: it is raised below, or lowered above, or stays. -/
def IsStepPigment (D P U L R δ : ℤ) : Prop :=
  δ = -1 ∧ P = D + 1 ∧ U = D + 1 ∧ L = D + 1 ∧ R = D ∨
    δ = -1 ∧ P = D ∧ U = D - 1 ∧ L = D ∧ R = D - 1 ∨
      δ = 0 ∧ P = D ∧ U = D ∧ (L = D ∨ L = D + 1) ∧ (R = D ∨ R = D - 1)

/-- The count depends only on differences. -/
theorem windowTurn_sub (D U L R x : ℤ) :
    windowTurn D U L R x = windowTurn 0 (U - D) (L - D) (R - D) (x - D) := by
  simp only [windowTurn, sub_lt_sub_iff_right, sub_pos]

/-- A step keeps the count of every pair of pigments. -/
theorem windowTurn_step {D P U L R δ D' P' U' L' R' δ' : ℤ} (h : IsStepPigment D P U L R δ)
    (h' : IsStepPigment D' P' U' L' R' δ') :
    windowTurn (D - D') (U - U') (L - L') (R - R') (P - P' + (δ - δ')) =
      windowTurn (D - D') (U - U') (L - L') (R - R') (P - P') := by
  rw [windowTurn_sub, windowTurn_sub _ _ _ _ (P - P')]
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl | rfl, rfl | rfl⟩ <;>
    rcases h' with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl | rfl, rfl | rfl⟩ <;>
    ring_nf <;> rfl

/-- The difference of two pigments of a changed family. -/
theorem raise_sub_raise (h : Fin N → ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (δ : Fin N → ℤ) (a b : Fin N) :
    raise h p δ a - raise h p δ b = (h a - h b) + Finsupp.single p (δ a - δ b) := by
  simp only [Brick.raise, Finsupp.single_sub]
  abel

namespace IsSwitchWindow

variable {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- Moving one pigment at the window changes the degree by the numbers of movers beyond it. -/
theorem familyDegree_move (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c : Fin N} {ε : ℤ}
    (hc : ε = 1 ∧ c ∈ rightMovers p γ ∨ ε = -1 ∧ c ∈ leftMovers p γ) :
    familyDegree (Brick.raise γ p (Pi.single c ε)) =
      familyDegree γ + switchDegree (rightMovers p γ) (leftMovers p γ) c := by
  have hpair : ∀ a b, a < b →
      turning (Brick.raise γ p (Pi.single c ε) a - Brick.raise γ p (Pi.single c ε) b) -
        turning (γ a - γ b) =
      (if a = c then ((if b ∈ rightMovers p γ then 1 else 0) -
          if b ∈ leftMovers p γ then 1 else 0) else 0) +
        if b = c then -((if a ∈ rightMovers p γ then 1 else 0) -
          if a ∈ leftMovers p γ then 1 else 0) else 0 := fun a b hab => by
    obtain ⟨⟨hu, hv⟩, ⟨ha₁, ha₂⟩, -, ⟨ha₃, ha₄⟩, -⟩ :=
      hw.around (m := 0) (by simpa using hγ) a
    obtain ⟨⟨hu', hv'⟩, ⟨hb₁, hb₂⟩, -, ⟨hb₃, hb₄⟩, -⟩ :=
      hw.around (m := 0) (by simpa using hγ) b
    obtain ⟨hea, hfa⟩ := hw.flat hγ a
    obtain ⟨heb, hfb⟩ := hw.flat hγ b
    rw [raise_sub_raise, turning_add_single (by simp [hu, hu']) (by simp [hv, hv'])]
    simp only [rightMovers, leftMovers, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    simp only [Finsupp.sub_apply, hea, hfa, heb, hfb]
    rcases eq_or_ne a c with rfl | hac
    · rw [if_pos rfl, if_neg hab.ne', Pi.single_eq_same, Pi.single_eq_of_ne hab.ne', sub_zero]
      rcases hc with ⟨rfl, hl, hr⟩ | ⟨rfl, hl, hr⟩
      · rw [windowTurn_raise]; split_ifs <;> omega
      · rw [windowTurn_lower]; split_ifs <;> omega
    · rcases eq_or_ne b c with rfl | hbc
      · rw [if_neg hac, if_pos rfl, Pi.single_eq_same, Pi.single_eq_of_ne hac, zero_sub]
        rcases hc with ⟨rfl, hl, hr⟩ | ⟨rfl, hl, hr⟩
        · rw [windowTurn_lower]; split_ifs <;> omega
        · rw [neg_neg, windowTurn_raise]; split_ifs <;> omega
      · simp [hac, hbc]
  rw [← sub_eq_iff_eq_add', familyDegree, familyDegree, ← Finset.sum_sub_distrib]
  set w : Fin N → ℤ := fun b =>
    (if b ∈ rightMovers p γ then 1 else 0) - if b ∈ leftMovers p γ then 1 else 0
  have hsplit : ∀ a b, ((if a < b then turning (Brick.raise γ p (Pi.single c ε) a -
      Brick.raise γ p (Pi.single c ε) b) else 0) - if a < b then turning (γ a - γ b) else 0) =
        (if a = c then (if a < b then w b else 0) else 0) +
          if b = c then (if a < b then -w a else 0) else 0 := fun a b => by
    by_cases hab : a < b
    · simp only [hab, if_true]
      exact hpair a b hab
    · simp [hab]
  simp only [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b = c then (if a < b then -w a else 0) else 0)]
  have key : switchDegree (rightMovers p γ) (leftMovers p γ) c = ∑ b, orderSign c b * w b := by
    simp only [switchDegree, w, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.univ_inter]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy c b with h | rfl | h
  · simp [orderSign, h, h.not_gt]
  · simp [orderSign]
  · simp [orderSign, h, h.not_gt]

/-- A step between families of the two squares with different heights below and above keeps the
degree: each pair of pigments keeps its rotation number. -/
theorem familyDegree_of_step (hw : IsSwitchWindow N H p) {a b : Fin N → ℤ × ℤ →₀ ℤ}
    (ha : IsHeightFamily (H + Finsupp.single p 1) a)
    (hb : IsHeightFamily (H + Finsupp.single p (-1)) b) (hs : IsStep p b a)
    (hne : ∃ x, a x (below p) ≠ a x (above p)) : familyDegree a = familyDegree b := by
  obtain ⟨c, d, hcd, hc, hd⟩ := hw.exists_raised ha
  have hne' : c ≠ d := fun he => by
    subst he
    obtain ⟨x, hx⟩ := hne
    have := hcd x
    omega
  set δ : Fin N → ℤ := fun x => b x p - a x p
  have hb' : b = Brick.raise a p δ := funext fun x => Finsupp.ext fun r => by
    rcases eq_or_ne r p with rfl | hr
    · simp [δ]
    · rw [raise_apply_of_ne _ _ x hr, (hs x).1 r hr]
  have hzero : ∀ x, x ≠ c → x ≠ d → δ x = 0 := fun x hxc hxd => by
    have hnn : ∀ y, 0 ≤ -δ y := fun y => by simp only [δ]; obtain ⟨-, h⟩ := hs y; omega
    have htot : ∑ y, -δ y = 2 := by
      simp only [δ, neg_sub, Finset.sum_sub_distrib]
      rw [← Finsupp.finsetSum_apply, ← Finsupp.finsetSum_apply, ha.1, hb.1]
      simp
    have hmoved : ∀ y, y = c ∨ y = d → δ y = -1 := fun y hy => by
      have hsum := (hs y).2
      obtain ⟨e₁, e₂⟩ := hcd y
      have h1 := hw.below_eq
      have h2 := hw.above_eq
      have hout := (hs y).1
      obtain ⟨i, j⟩ := p
      have k₁ := (isHeightFamily_iff.1 hb).2 y ((i, j), 0)
      have k₂ := (isHeightFamily_iff.1 hb).2 y ((i, j + 1), 0)
      have o₁ := hout (i, j - 1) (by simp)
      have o₂ := hout (i, j + 1) (by simp)
      simp only [jump, leftBrick, rightBrick, below, above, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq, true_and, add_sub_cancel_right] at *
      simp at k₁ k₂
      simp only [δ]
      rcases hy with rfl | rfl
      · rw [if_pos rfl] at e₁
        rw [if_neg hne'] at e₂
        omega
      · rw [if_neg hne'.symm] at e₁
        rw [if_pos rfl] at e₂
        omega
    have := Finset.sum_le_univ_sum_of_nonneg hnn (s := {x, c, d})
    rw [Finset.sum_insert (by simp [hxc, hxd]), Finset.sum_pair hne', hmoved c (Or.inl rfl),
      hmoved d (Or.inr rfl), htot] at this
    have := hnn x
    omega
  have hδ : ∀ x, IsStepPigment (a x (below p)) (a x p) (a x (above p)) (a x (lowerLeft p))
      (a x (lowerRight p)) (δ x) := fun x => by
    obtain ⟨-, hsum⟩ := hs x
    have hout := (hs x).1
    obtain ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := hw.around ha x
    obtain ⟨e₁, e₂⟩ := hcd x
    have o₁ := hout (below p) (by simp [below, Prod.ext_iff])
    have o₂ := hout (above p) (by simp [above, Prod.ext_iff])
    obtain ⟨k₁, k₂⟩ : (-1 ≤ b x p - b x (below p) ∧ b x p - b x (below p) ≤ 0) ∧
        0 ≤ b x (above p) - b x p ∧ b x (above p) - b x p ≤ 1 := by
      have g1 := hw.below_eq
      have g2 := hw.above_eq
      obtain ⟨i, j⟩ := p
      have k₁ := (isHeightFamily_iff.1 hb).2 x ((i, j), 0)
      have k₂ := (isHeightFamily_iff.1 hb).2 x ((i, j + 1), 0)
      simp only [jump, leftBrick, rightBrick, below, above, Finsupp.add_apply, Finsupp.single_apply,
        Prod.mk.injEq, true_and, add_sub_cancel_right] at *
      simp at k₁ k₂
      omega
    rcases eq_or_ne x c with rfl | hxc
    · rw [if_pos rfl] at e₁
      rw [if_neg hne'] at e₂
      exact Or.inl ⟨by simp only [δ]; omega, e₁, by omega, hc.1, hc.2⟩
    · rw [if_neg hxc] at e₁
      rcases eq_or_ne x d with rfl | hxd
      · rw [if_pos rfl] at e₂
        exact Or.inr (Or.inl ⟨by simp only [δ]; omega, sub_eq_zero.1 (sub_eq_iff_eq_add'.2 e₁),
            by omega, by omega, by omega⟩)
      · rw [if_neg hxd] at e₂
        have hx0 : δ x = 0 := hzero x hxc hxd
        exact Or.inr (Or.inr ⟨hx0, sub_eq_zero.1 (sub_eq_iff_eq_add'.2 e₁), by omega, by omega,
            by omega⟩)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · obtain ⟨⟨hu, hv⟩, -⟩ := hw.around ha x
    obtain ⟨⟨hu', hv'⟩, -⟩ := hw.around ha y
    rw [hb', raise_sub_raise, eq_comm, ← sub_eq_zero,
      turning_add_single (by simp [hu, hu']) (by simp [hv, hv'])]
    simp only [Finsupp.sub_apply]
    rw [windowTurn_step (hδ x) (hδ y), sub_self]
  · rfl

end IsSwitchWindow

end Brick

end GlFoam
