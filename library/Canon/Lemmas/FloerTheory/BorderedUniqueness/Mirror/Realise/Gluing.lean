/-
The squares of a code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The squares of a code

Each corner of a code has one big square, with the crossing at its vertex `0`, the middles of
the two arcs at its vertices `1` and `3` and the middle of the face at `2`; it is cut into four
squares, one at each vertex.  Two permutations glue them: the next corner of the face along the
half of a side next to an arc, and another along the half next to the middle of the face.  When
they differ by a cycle through one corner of each marked face, the marked faces have one middle,
and a slit joins their squares to one planar region.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.squares`: the glued squares.
* `FloerTheory.BorderedUniqueness.Realise.facePerm`: the next corner as a permutation.
* `FloerTheory.BorderedUniqueness.Realise.IsSlit`: the permutations that join the marked faces.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.exists_isSlit`: such a permutation exists.
-/

noncomputable section

open Function Equiv Equiv.Perm HeegaardFloer

namespace FloerTheory.BorderedUniqueness.Realise

variable {m : ℕ}

/-- The small squares: a corner and a vertex of its big square. -/
abbrev Sub (m : ℕ) : Type :=
  (Fin m × ZMod 4) × ZMod 4

variable (ν σ : Perm (Fin m × ZMod 4))

/-- The square across the first side of a small square; there it is the last side. -/
def sideMap : Perm (Sub m) where
  toFun x :=
    if x.2 = 0 then ((x.1.1, x.1.2 - 1), 0)
    else if x.2 = 1 then (ν x.1, 3)
    else if x.2 = 2 then (σ.symm x.1, 2)
    else ((x.1.1, x.1.2 + 1), 1)
  invFun x :=
    if x.2 = 0 then ((x.1.1, x.1.2 + 1), 0)
    else if x.2 = 3 then (ν.symm x.1, 1)
    else if x.2 = 2 then (σ x.1, 2)
    else ((x.1.1, x.1.2 - 1), 3)
  left_inv x := by
    obtain ⟨⟨p, j⟩, k⟩ := x
    rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
      simp +decide
  right_inv x := by
    obtain ⟨⟨p, j⟩, k⟩ := x
    rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;>
      simp +decide

/-- The glued squares. -/
def squares : SquareGluing (Sub m) where
  pair s :=
    if s.2 = 0 then (sideMap ν σ s.1, 3)
    else if s.2 = 3 then ((sideMap ν σ).symm s.1, 0)
    else if s.2 = 1 then ((s.1.1, s.1.2 + 1), 2)
    else ((s.1.1, s.1.2 - 1), 1)
  pair_pair s := by
    obtain ⟨x, i⟩ := s
    rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> simp +decide
  pair_ne s h := by
    have h2 := congrArg Prod.snd h
    obtain ⟨x, i⟩ := s
    rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> simp +decide at h2

variable {ν σ}

theorem pair_zero (x : Sub m) : (squares ν σ).pair (x, 0) = (sideMap ν σ x, 3) := rfl

theorem pair_three (x : Sub m) : (squares ν σ).pair (x, 3) = ((sideMap ν σ).symm x, 0) := rfl

theorem pair_one (d : Fin m × ZMod 4) (k : ZMod 4) :
    (squares ν σ).pair ((d, k), 1) = ((d, k + 1), 2) := rfl

theorem pair_two (d : Fin m × ZMod 4) (k : ZMod 4) :
    (squares ν σ).pair ((d, k), 2) = ((d, k - 1), 1) := rfl

theorem sideMap_zero (d : Fin m × ZMod 4) : sideMap ν σ (d, 0) = ((d.1, d.2 - 1), 0) := rfl

theorem sideMap_one (d : Fin m × ZMod 4) : sideMap ν σ (d, 1) = (ν d, 3) := rfl

theorem sideMap_two (d : Fin m × ZMod 4) : sideMap ν σ (d, 2) = (σ.symm d, 2) := rfl

theorem sideMap_three (d : Fin m × ZMod 4) : sideMap ν σ (d, 3) = ((d.1, d.2 + 1), 1) := rfl

theorem sideMap_symm_zero (d : Fin m × ZMod 4) :
    (sideMap ν σ).symm (d, 0) = ((d.1, d.2 + 1), 0) := rfl

theorem sideMap_symm_one (d : Fin m × ZMod 4) :
    (sideMap ν σ).symm (d, 1) = ((d.1, d.2 - 1), 3) := rfl

theorem sideMap_symm_two (d : Fin m × ZMod 4) : (sideMap ν σ).symm (d, 2) = (σ d, 2) := rfl

theorem sideMap_symm_three (d : Fin m × ZMod 4) :
    (sideMap ν σ).symm (d, 3) = (ν.symm d, 1) := rfl

/-- The next corner at a vertex of a big square. -/
theorem rot_zero (x : Sub m) : (squares ν σ).rot (x, 0) = ((sideMap ν σ).symm x, 0) := rfl

/-- The next corner at the middle of a side of a big square, across it. -/
theorem rot_one (x : Sub m) : (squares ν σ).rot (x, 1) = (sideMap ν σ x, 3) := rfl

/-- The next corner at the centre of a big square. -/
theorem rot_two (d : Fin m × ZMod 4) (k : ZMod 4) :
    (squares ν σ).rot ((d, k), 2) = ((d, k + 1), 2) := rfl

/-- The next corner at the middle of a side of a big square, inside it. -/
theorem rot_three (d : Fin m × ZMod 4) (k : ZMod 4) :
    (squares ν σ).rot ((d, k), 3) = ((d, k - 1), 1) := rfl

/-- A point that returns after four steps and not after two has four corners. -/
theorem order_eq_four {Q : Type} {S : SquareGluing Q} {c : Q × ZMod 4}
    (h4 : S.rot (S.rot (S.rot (S.rot c))) = c) (h2 : S.rot (S.rot c) ≠ c) :
    minimalPeriod S.rot c = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact minimalPeriod_eq_prime_pow (p := 2) (k := 1) h2 h4

/-! ### The permutations of a code -/

variable {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- The next corner of a face, as a permutation. -/
def facePerm (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (h : Involutive edge) :
    Perm (Fin m × ZMod 4) :=
  h.toPerm.trans ((Equiv.refl _).prodCongr (Equiv.subRight 1))

theorem facePerm_apply (h : Involutive edge) (d : Fin m × ZMod 4) :
    facePerm edge h d = faceNext edge d := rfl

theorem facePerm_symm_apply (h : Involutive edge) (d : Fin m × ZMod 4) :
    (facePerm edge h).symm d = edge (d.1, d.2 + 1) := rfl

/-- The permutation `ρ` moves only marked corners, followed by `ν` it has one cycle through all
marked corners, and its cycles are one fewer than the corners for each marked face but one. -/
structure IsSlit {α : Type*} (ν ρ : Perm α) (P : Set α) (r : ℕ) : Prop where
  /-- The other corners stay. -/
  apply_eq : ∀ d, d ∉ P → ρ d = d
  /-- All marked corners are on one cycle. -/
  sameCycle : ∀ d ∈ P, ∀ e ∈ P, (ν * ρ).SameCycle d e
  /-- The number of cycles. -/
  card_cycles : Nat.card (Quotient (SameCycle.setoid ρ)) + r = Nat.card α + 1

/-- One cycle through one element of each of the `r` marked orbits joins them. -/
theorem exists_isSlit {α : Type*} [Fintype α] [DecidableEq α] (ν : Perm α) (P : Finset α)
    (hP : P.Nonempty) (f : α → Finset α)
    (hf : ∀ d e, f d = f e ↔ ν.SameCycle d e) :
    ∃ ρ, IsSlit ν ρ P (P.image f).card := by
  classical
  have hpick : ∀ F : (P.image f : Finset (Finset α)), ∃ d ∈ P, f d = F := fun F =>
    Finset.mem_image.1 F.2
  choose pick hpick hfp using hpick
  set l := (P.image f).attach.toList.map pick with hl
  have hinj : Injective pick := fun F G e => Subtype.ext (by rw [← hfp F, ← hfp G, e])
  have hnd : l.Nodup := (Finset.nodup_toList _).map hinj
  have hlen : l.length = (P.image f).card := by simp [hl]
  have hmem : ∀ x, x ∈ l ↔ ∃ F, pick F = x := fun x => by simp [hl]
  set ρ := l.formPerm with hρ
  set σ := ν * ρ
  have hout : ∀ d, d ∉ l → ρ d = d := fun d => List.formPerm_apply_of_notMem
  have huniq : ∀ x ∈ l, ∀ y ∈ l, ν.SameCycle x y → x = y := fun x hx y hy h => by
    obtain ⟨F, rfl⟩ := (hmem x).1 hx
    obtain ⟨G, rfl⟩ := (hmem y).1 hy
    exact congrArg pick (Subtype.ext ((hfp F).symm.trans (((hf _ _).2 h).trans (hfp G))))
  -- from the corner after a representative the two permutations agree until it comes back
  have hwalk : ∀ x ∈ l, ∀ k : ℕ, k < minimalPeriod ν x →
      σ.SameCycle (ν x) ((⇑ν)^[k + 1] x) := by
    intro x hx k
    induction k with
    | zero => exact fun _ => .refl _ _
    | succ k ih =>
      intro hk
      refine (ih (k.lt_succ_self.trans hk)).trans ⟨1, ?_⟩
      have hy : (⇑ν)^[k + 1] x ∉ l := fun hy => by
        have e := huniq x hx _ hy (by
          rw [← Equiv.Perm.coe_pow]; exact sameCycle_pow_right.2 (.refl _ _))
        have h0 : IsPeriodicPt ν (k + 1) x := e.symm
        have := h0.minimalPeriod_le k.succ_pos
        omega
      rw [zpow_one, show σ ((⇑ν)^[k + 1] x) = ν (ρ ((⇑ν)^[k + 1] x)) from rfl, hout _ hy,
        ← Function.iterate_succ_apply' ν]
  have hback : ∀ x ∈ l, σ.SameCycle (ν x) x := fun x hx => by
    have hpos := minimalPeriod_pos_of_mem_periodicPts (ν.injective.mem_periodicPts x)
    have := hwalk x hx (minimalPeriod ν x - 1) (by omega)
    rwa [Nat.sub_add_cancel hpos, iterate_minimalPeriod] at this
  have hstep : ∀ x, σ.SameCycle x (ρ x) := fun x => by
    by_cases hx : x ∈ l
    · exact SameCycle.trans ⟨1, rfl⟩ (hback _ (List.formPerm_mem_iff_mem.2 hx))
    · rw [hout x hx]
  have hρσ : ∀ x y, ρ.SameCycle x y → σ.SameCycle x y := fun x y h => by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    induction i with
    | zero => exact .refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (ih (sameCycle_pow_right.2 (.refl _ _))).trans (hstep _)
  have hjoin : ∀ x ∈ l, ∀ y ∈ l, ρ.SameCycle x y := fun x hx y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have key : ∀ a (ha : a < l.length), ρ.SameCycle l[0] l[a] := fun a ha => by
      refine ⟨(a : ℤ), ?_⟩
      rw [zpow_natCast, hρ, List.formPerm_pow_apply_getElem l hnd a 0 (by omega)]
      simp [Nat.mod_eq_of_lt ha]
    exact (key i hi).symm.trans (key j hj)
  refine ⟨ρ, ⟨fun d hd => hout d fun h => ?_, ?_, ?_⟩⟩
  · obtain ⟨F, rfl⟩ := (hmem d).1 h
    exact hd (hpick F)
  · have hrep : ∀ d ∈ P, ∃ x ∈ l, σ.SameCycle d x := fun d hd => by
      set x := pick ⟨f d, Finset.mem_image_of_mem f hd⟩
      have hx : x ∈ l := (hmem _).2 ⟨_, rfl⟩
      refine ⟨x, hx, ?_⟩
      have h : ν.SameCycle x d := (hf _ _).1 (hfp _)
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      have hpos := minimalPeriod_pos_of_mem_periodicPts (ν.injective.mem_periodicPts x)
      rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq] at hi
      rw [← hi]
      rcases Nat.eq_zero_or_eq_succ_pred (i % minimalPeriod ν x) with e | e
      · rw [e]
        exact .refl _ _
      · rw [e]
        exact (hwalk x hx _ (by have := Nat.mod_lt i hpos; omega)).symm.trans (hback x hx)
    intro d hd e he
    obtain ⟨x, hx, hdx⟩ := hrep d hd
    obtain ⟨y, hy, hey⟩ := hrep e he
    exact hdx.trans ((hρσ x y (hjoin x hx y hy)).trans hey.symm)
  · have hl0 : 0 < l.length := by
      rw [hlen]
      exact (hP.image f).card_pos
    let E : Option {x : α // x ∉ l} → Quotient (SameCycle.setoid ρ) := fun o =>
      Option.elim o (Quotient.mk _ l[0]) fun x => Quotient.mk _ x.1
    have hfix : ∀ x y, x ∉ l → ρ.SameCycle x y → y = x := fun x y hx h =>
      (h.eq_of_left (hout x hx)).symm
    have hE : Bijective E := by
      refine ⟨?_, fun q => ?_⟩
      · rintro (_ | x) (_ | y) h
        · rfl
        · exact absurd (hfix _ _ y.2 (Quotient.exact h).symm ▸ List.getElem_mem hl0) y.2
        · exact absurd (hfix _ _ x.2 (Quotient.exact h) ▸ List.getElem_mem hl0) x.2
        · exact congrArg some (Subtype.ext (hfix _ _ x.2 (Quotient.exact h)).symm)
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        by_cases hx : x ∈ l
        · exact ⟨none, Quotient.sound (hjoin _ (List.getElem_mem hl0) x hx)⟩
        · exact ⟨some ⟨x, hx⟩, rfl⟩
    rw [← Nat.card_eq_of_bijective E hE, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_subtype_compl, Nat.card_eq_fintype_card, ← hlen]
    have hc : Fintype.card {x // x ∈ l} = l.length := by
      rw [Fintype.card_of_subtype l.toFinset (by simp), List.toFinset_card_of_nodup hnd]
    have := Fintype.card_subtype_le fun x => x ∈ l
    omega

end FloerTheory.BorderedUniqueness.Realise

end
