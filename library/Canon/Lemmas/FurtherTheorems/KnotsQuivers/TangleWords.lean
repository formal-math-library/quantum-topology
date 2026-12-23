import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TangleTwists

/-!
# The coordinates of plats on four strands by continued fractions
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K] {q a : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
  {f : ℕ → ℕ → K}

/-- The coordinates of two cups, up to a twist. -/
def cupsPair (k _ : ℕ) : K := if k = 0 then 1 else 0

/-- The coordinates of the tangles of continued fractions, with a parity. -/
inductive IsTangle : ℤ → (ℕ → ℕ → K) → Prop
  | cups : IsTangle 0 cupsPair
  | twist {p : ℤ} {f : ℕ → ℕ → K} (h : IsTangle p f) {n : ℤ} (hn : n ≠ -1) :
      IsTangle (p + n) ((crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹) f)

/-- A double crossing acts on two cups by a twist. -/
theorem turnPerm_inv_cupsPair :
    (turnPerm hq hq0 ha)⁻¹ cupsPair = (twistPerm hq0 ha ^ (2 : ℤ)) cupsPair := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  funext h n
  rw [twistPerm_zpow_apply]
  change expandPair q
    (fun k l => (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * cupsPair k l) h n = _
  rw [expandPair, sum_range_succ', sum_eq_zero fun u _ => by rw [cupsPair, if_neg (by omega)]; ring]
  rcases eq_or_ne h 0 with rfl | hh
  · simp [cupsPair, crossCoeff_zero hp, twistFactor]
  · simp [cupsPair, hh]

/-- The constant monomial. -/
theorem isPhaseMonomial_one {ι : Type*} [Fintype ι] {b : K} :
    IsPhaseMonomial q b 0 fun _ : ι → ℕ => 1 :=
  ⟨0, 0, 0, Matrix.isSymm_zero, fun _ => by simp, fun _ => by simp⟩

include hq in
/-- Two cups are in the first quiver form. -/
theorem isPlusForm_cupsPair : IsPlusForm q a cupsPair := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  refine ⟨0, 1, fun _ => 1, fun _ => 1, isPhaseMonomial_one.congr (by funext i; simp), fun g => ?_⟩
  have hmem (d) : d ∈ classFiber (fun _ : Fin 1 => (1 : Fin 2)) g ↔ 0 = g 0 ∧ d 0 = g 1 := by
    rw [mem_classFiber, funext_iff, Fin.forall_fin_two]
    simp [classSum]
  rw [plusFamily, normPair, cupsPair]
  split_ifs with h
  · rw [sum_eq_single (fun _ => g 1) (fun d hd h' => absurd (funext fun i => by
      rw [Subsingleton.elim i 0]; exact ((hmem d).1 hd).2) h') fun h' => absurd ((hmem _).2
      ⟨h.symm, rfl⟩) h', h, quiverWeight]
    have := hne (g 1)
    simp
    field_simp
  · rw [mul_zero, zero_div, sum_eq_zero fun d hd => absurd ((hmem d).1 hd).1.symm h]

/-- The two kinds of crossings, up to a twist. -/
theorem crossPerm_inv_mul_turnPerm_inv : (crossPerm hq hq0)⁻¹ * (turnPerm hq hq0 ha)⁻¹ =
    twistPerm hq0 ha ^ (2 : ℤ) * (turnPerm hq hq0 ha * crossPerm hq hq0) := by
  have h := turnPerm_mul_crossPerm_mul_turnPerm hq hq0 ha
  rw [eq_mul_inv_iff_mul_eq.2 h]
  group

section Closure

include hq hq0 ha

/-- A negative double crossing keeps the quiver form of the closure. -/
theorem HasClosureForm.turnPerm_inv (h : HasClosureForm q a f) :
    HasClosureForm q a ((turnPerm hq hq0 ha)⁻¹ f) :=
  h.congr hq0 ha 2 (closePair_turnPerm_inv hq hq0 ha f)

/-- A positive double crossing keeps the quiver form of the closure. -/
theorem HasClosureForm.turnPerm (h : HasClosureForm q a f) :
    HasClosureForm q a (turnPerm hq hq0 ha f) := by
  refine h.congr hq0 ha (-2) fun j => ?_
  have ht : twistFactor q a j ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  have h1 := closePair_turnPerm_inv hq hq0 ha (KnotsQuivers.turnPerm hq hq0 ha f) j
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h1
  rw [h1, ← mul_assoc, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul]

/-- The closure of a rational tangle is in quiver form for one of the two parities. -/
theorem IsTangle.isForm {p : ℤ} (h : IsTangle hq hq0 ha p f) : IsForm q a p f ∧ ∀ n : ℤ,
    Odd (p + n) → HasClosureForm q a ((crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹) f) := by
  induction h with
  | cups =>
    have h0 : IsForm q a 0 cupsPair := by
      rw [IsForm, if_pos (by simp)]
      exact isPlusForm_cupsPair hq
    refine ⟨h0, fun n hn => ?_⟩
    rcases eq_or_ne n (-1) with rfl | h2
    · have h1 := (h0.zpow hq hq0 ha (n := 1) (by decide)).2 (by decide) (by decide)
      have h3 := ((commute_twistPerm_crossPerm hq hq0 ha).zpow_left 2).eq
      rw [zpow_one, Equiv.Perm.mul_apply, turnPerm_inv_cupsPair, ← Equiv.Perm.mul_apply, ← h3] at h1
      have h4 := h1.twist hq0 ha (-2)
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at h4
      rw [zpow_neg_one, crossPerm_inv_mul_turnPerm_inv]
      exact (h4.turnPerm hq hq0 ha).twist hq0 ha 2
    · exact (h0.zpow hq hq0 ha h2).2 (by rintro rfl; simp at hn) hn
  | @twist p f h m hm ih =>
    have h0 := (ih.1.zpow hq hq0 ha hm).1
    refine ⟨h0, fun n hn => ?_⟩
    rcases eq_or_ne n 0 with rfl | h1
    · rw [zpow_zero, one_mul]
      exact (ih.2 m (by simpa using hn)).turnPerm_inv hq hq0 ha
    rcases eq_or_ne n (-1) with rfl | h2
    · have h3 := ih.2 (1 + m) (by
        obtain ⟨k, hk⟩ := hn
        exact ⟨k + 1, by omega⟩)
      rw [zpow_neg_one, crossPerm_inv_mul_turnPerm_inv]
      rw [zpow_one_add, mul_assoc] at h3
      exact (h3.turnPerm hq hq0 ha).twist hq0 ha 2
    · exact (h0.zpow hq hq0 ha h2).2 h1 hn

end Closure

/-- Coordinates indexed by pairs. -/
def pairCoord (c : ℕ → ℕ → K) (k l : ℕ) : K := c (k + l) k

/-- The exchange of indices on pairs. -/
theorem pairCoord_swapCoord (q : K) (c : ℕ → ℕ → K) :
    pairCoord (swapCoord q c) = swapOp q (pairCoord c) := by
  funext k l
  rw [pairCoord, swapCoord, swapOp, pairCoord, Nat.add_sub_cancel_left, add_comm l k, mul_assoc]

/-- The rewriting of webs on pairs. -/
theorem pairCoord_expandCoord (q : K) (c : ℕ → ℕ → K) :
    pairCoord (expandCoord q c) = expandPair q (pairCoord c) := by
  funext k l
  rw [pairCoord, expandCoord, expandPair, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun u hu => ?_
  rw [pairCoord, show k + u + (l - u) = k + l by have := mem_range.1 hu; omega]

/-- The closure of coordinates indexed by pairs. -/
theorem closePair_pairCoord (c : ℕ → ℕ → K) (j : ℕ) :
    closePair q a (pairCoord c) j = closeCoord q a c j := by
  rw [closePair, closeCoord, closeCoord]
  refine sum_congr rfl fun i hi => ?_
  rw [pairCoord, show i + (j - i) = j by have := mem_range.1 hi; omega]

/-- The positive crossing on pairs. -/
theorem pairCoord_mulPosCoord (c : ℕ → ℕ → K) :
    pairCoord (mulPosCoord q c) = crossPerm hq hq0 (pairCoord c) := by
  rw [mulPosCoord, pairCoord_expandCoord, pairCoord_swapCoord]
  rfl

/-- The negative crossing on pairs. -/
theorem pairCoord_mulNegCoord (c : ℕ → ℕ → K) :
    pairCoord (mulNegCoord q c) = (crossPerm hq hq0)⁻¹ (pairCoord c) := by
  rw [mulNegCoord, pairCoord_swapCoord, pairCoord_expandCoord]
  rfl

/-- The positive double crossing on pairs. -/
theorem pairCoord_turnPosCoord (c : ℕ → ℕ → K) :
    pairCoord (turnPosCoord q a c) = turnPerm hq hq0 ha (pairCoord c) := by
  have h := pairCoord_expandCoord q⁻¹ c
  funext k l
  exact congrArg ((twistFactor q a k / twistFactor q a (k + l)) ^ 2 * ·) (congrFun₂ h k l)

/-- The negative double crossing on pairs. -/
theorem pairCoord_turnNegCoord (c : ℕ → ℕ → K) :
    pairCoord (turnNegCoord q a c) = (turnPerm hq hq0 ha)⁻¹ (pairCoord c) := by
  rw [turnNegCoord, pairCoord_expandCoord]
  rfl

/-- The coordinates of a twisted continued fraction. -/
def IsRationalPair (f : ℕ → ℕ → K) : Prop :=
  ∃ (p n e : ℤ) (g : ℕ → ℕ → K), IsTangle hq hq0 ha p g ∧
    f = (twistPerm hq0 ha ^ e * (crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹)) g

variable {hq hq0 ha}

/-- A twist of a twisted continued fraction. -/
theorem IsRationalPair.twist (h : IsRationalPair hq hq0 ha f) (s : ℤ) :
    IsRationalPair hq hq0 ha ((twistPerm hq0 ha ^ s) f) := by
  obtain ⟨p, n, e, g, hg, rfl⟩ := h
  exact ⟨p, n, s + e, g, hg, by rw [← Equiv.Perm.mul_apply, zpow_add, mul_assoc]⟩

/-- Crossings on a twisted continued fraction. -/
theorem IsRationalPair.cross (h : IsRationalPair hq hq0 ha f) (s : ℤ) :
    IsRationalPair hq hq0 ha ((crossPerm hq hq0 ^ s) f) := by
  obtain ⟨p, n, e, g, hg, rfl⟩ := h
  have hM := ((commute_twistPerm_crossPerm hq hq0 ha).zpow_zpow e s).eq
  exact ⟨p, s + n, e, g, hg, by
    rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← hM, zpow_add, mul_assoc, mul_assoc]⟩

/-- A continued fraction is a twisted continued fraction. -/
theorem IsTangle.isRationalPair {p : ℤ} (h : IsTangle hq hq0 ha p f) :
    IsRationalPair hq hq0 ha f := by
  cases h with
  | cups =>
    refine ⟨0, 0, -2, cupsPair, .cups, ?_⟩
    rw [Equiv.Perm.mul_apply, zpow_zero, one_mul, turnPerm_inv_cupsPair, ← Equiv.Perm.mul_apply,
      ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  | twist h hn => exact ⟨_, _, 0, _, h, by rw [zpow_zero, one_mul]⟩

/-- A negative double crossing on a twisted continued fraction. -/
theorem IsRationalPair.turn_inv (h : IsRationalPair hq hq0 ha f) :
    IsRationalPair hq hq0 ha ((turnPerm hq hq0 ha)⁻¹ f) := by
  obtain ⟨p, n, e, g, hg, rfl⟩ := h
  have hD : Commute (twistPerm hq0 ha ^ e) (turnPerm hq hq0 ha)⁻¹ :=
    ((commute_twistPerm_turnPerm hq hq0 ha).zpow_left e).inv_right
  rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← hD.eq, mul_assoc, Equiv.Perm.mul_apply]
  refine IsRationalPair.twist ?_ e
  rcases eq_or_ne n (-1) with rfl | hn
  · have h : (turnPerm hq hq0 ha)⁻¹ * (crossPerm hq hq0 ^ (-1 : ℤ) * (turnPerm hq hq0 ha)⁻¹) =
        twistPerm hq0 ha ^ (2 : ℤ) * crossPerm hq hq0 ^ (1 : ℤ) := by
      rw [zpow_neg_one, ← mul_inv_rev, ← mul_inv_rev, turnPerm_mul_crossPerm_mul_turnPerm,
        mul_inv_rev, inv_inv, ← zpow_neg, neg_neg, zpow_one,
        ((commute_twistPerm_crossPerm hq hq0 ha).zpow_left 2).eq]
    rw [h]
    exact (hg.isRationalPair.cross 1).twist 2
  · exact ⟨_, 0, 0, _, hg.twist hn, by rw [zpow_zero, zpow_zero, one_mul, one_mul]; rfl⟩

/-- A positive double crossing on a twisted continued fraction. -/
theorem IsRationalPair.turn (h : IsRationalPair hq hq0 ha f) :
    IsRationalPair hq hq0 ha (turnPerm hq hq0 ha f) := by
  have h' : turnPerm hq hq0 ha = twistPerm hq0 ha ^ (-2 : ℤ) * (crossPerm hq hq0 ^ (-1 : ℤ) *
      ((turnPerm hq hq0 ha)⁻¹ * crossPerm hq hq0 ^ (-1 : ℤ))) := by
    have h := turnPerm_mul_crossPerm_mul_turnPerm hq hq0 ha
    rw [← mul_assoc _ (crossPerm hq hq0 ^ (-1 : ℤ)), zpow_neg_one, ← h]
    group
  rw [h']
  exact ((h.cross (-1)).turn_inv.cross (-1)).twist (-2)

/-- A crossing keeps the coordinates of twisted continued fractions. -/
theorem IsRationalPair.coordStep (s sgn : Bool) {x : Fin 3 × (ℕ → ℕ → K)}
    (h : IsRationalPair hq hq0 ha (pairCoord x.2)) :
    IsRationalPair hq hq0 ha (pairCoord (coordStep q a s sgn x).2) := by
  have hpos : ∀ {c}, IsRationalPair hq hq0 ha (pairCoord c) →
      IsRationalPair hq hq0 ha (pairCoord (mulPosCoord q c)) := fun {c} h => by
    rw [pairCoord_mulPosCoord hq hq0]
    exact h.cross 1
  have hneg : ∀ {c}, IsRationalPair hq hq0 ha (pairCoord c) →
      IsRationalPair hq hq0 ha (pairCoord (mulNegCoord q c)) := fun {c} h => by
    rw [pairCoord_mulNegCoord hq hq0]
    exact h.cross (-1)
  have htp : ∀ {c}, IsRationalPair hq hq0 ha (pairCoord c) →
      IsRationalPair hq hq0 ha (pairCoord (turnPosCoord q a c)) := fun {c} h => by
    rw [pairCoord_turnPosCoord hq hq0 ha]
    exact h.turn
  have htn : ∀ {c}, IsRationalPair hq hq0 ha (pairCoord c) →
      IsRationalPair hq hq0 ha (pairCoord (turnNegCoord q a c)) := fun {c} h => by
    rw [pairCoord_turnNegCoord hq hq0 ha]
    exact h.turn_inv
  obtain ⟨p, c⟩ := x
  fin_cases p <;> cases s <;> cases sgn <;>
    simp only [RibbonSkein.coordStep] <;>
    first
      | exact h
      | exact hpos h
      | exact hneg h
      | exact htp h
      | exact htn h
      | exact hpos (htp (hneg h))
      | exact hpos (htn (hneg h))

/-- The coordinates of a plat are those of a twisted continued fraction. -/
theorem isRationalPair_wordCoord (W : List (Fin 3 × Bool)) :
    IsRationalPair hq hq0 ha (pairCoord (wordCoord q a W).2) := by
  induction W with
  | nil =>
    have h : pairCoord (wordCoord q a []).2 = (twistPerm hq0 ha ^ (1 : ℤ)) cupsPair := by
      funext k l
      rw [twistPerm_zpow_apply, zpow_one]
      simp [pairCoord, wordCoord, cupsCoord, cupsPair]
    rw [h]
    exact IsTangle.cups.isRationalPair.twist 1
  | cons l W ih => exact ih.coordStep _ _

end FurtherTheorems.KnotsQuivers
