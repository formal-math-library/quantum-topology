/-
The skein relation between closed braids in the skein of the annulus.
-/
import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ShellRetract
import Canon.Lemmas.Homfly.FramedSkein.Spanning.SwitchStraight
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Switch

/-!
# The skein relation of closed braids

In the skein of the thickened annulus the closed braids of `w₁ σᵢ w₂`, `w₁ σᵢ⁻¹ w₂` and `w₁ w₂`
satisfy `L₊ - L₋ = z L₀`.  The relation is read on the torus, where the two strands of the
crossing are straight, and carried back by the shell.

## Main results

* `Homfly.TorusLoop.decorate_closure_sub`: the relation on the torus.
* `Homfly.FramedAnnulus.closure_sub_closure`: the relation in the annulus.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped ContDiff Topology

variable {n : ℕ} {w₁ w₂ : List (Fin (n - 1) × Bool)} {i : Fin (n - 1)} {w : ℝ}

/-- Loops with lifts without windings after `q` turns. -/
theorem lift_zpow {π : Equiv.Perm (Fin n)} {y : Fin n → ℝ → ℝ}
    (hy : ∀ k θ, y k (θ + 2 * Real.pi) = y (π k) θ) (q : ℤ) (k : Fin n) (θ : ℝ) :
    y k (θ + q * (2 * Real.pi)) = y ((π ^ q) k) θ :=
  Braid.shift_int_mul hy q k θ

/-- The strand in the slot `j` at the top of the letter. -/
def slotStrand (w₁ : List (Fin (n - 1) × Bool)) (j : ℕ) (hj : j < n) : Fin n :=
  (strandPerm w₁).symm ⟨j, hj⟩

/-- The slot of that strand. -/
theorem slotStrand_val (w₁ : List (Fin (n - 1) × Bool)) (j : ℕ) (hj : j < n) :
    (strandPerm w₁ (slotStrand w₁ j hj)).val = j := by
  simp [slotStrand]

/-- The exchange of the two strands of the letter followed by their slots is the slots followed
by the transposition of the letter. -/
theorem adjSwap_slot (hi : i.val < n) (hi' : i.val + 1 < n) (k : Fin n) :
    BraidGroup.adjSwap n i (strandPerm w₁
      (Equiv.swap (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi) k)) =
      strandPerm w₁ k := by
  have h : BraidGroup.adjSwap n i = Equiv.swap (strandPerm w₁ (slotStrand w₁ (i.val + 1) hi'))
      (strandPerm w₁ (slotStrand w₁ i.val hi)) := by
    rw [BraidGroup.adjSwap, Equiv.swap_comm]
    congr 1 <;> exact Fin.ext (slotStrand_val ..).symm
  rw [h, (strandPerm w₁).injective.swap_apply, Equiv.swap_apply_self]

/-- The strands in the two slots are distinct. -/
theorem slotStrand_ne (w₁ : List (Fin (n - 1) × Bool)) (hi : i.val < n) (hi' : i.val + 1 < n) :
    slotStrand w₁ (i.val + 1) hi' ≠ slotStrand w₁ i.val hi := fun e => by
  have := congrArg Fin.val (congrArg (strandPerm w₁) e)
  rw [slotStrand_val, slotStrand_val] at this
  omega

/-- The other strands are in other slots. -/
theorem slot_ne (hi : i.val < n) (hi' : i.val + 1 < n) {k : Fin n}
    (ha : k ≠ slotStrand w₁ (i.val + 1) hi') (hb : k ≠ slotStrand w₁ i.val hi) :
    (strandPerm w₁ k).val ≠ i.val ∧ (strandPerm w₁ k).val ≠ i.val + 1 :=
  ⟨fun e => hb ((strandPerm w₁).injective (Fin.ext (e.trans (slotStrand_val ..).symm))),
    fun e => ha ((strandPerm w₁).injective (Fin.ext (e.trans (slotStrand_val ..).symm)))⟩

/-- The straight angles stay within a quarter turn, below zero. -/
theorem straightY_mem (hw : IsStraightWidth w₁ w₂ i w) (k : Fin n) (θ : ℝ) :
    straightY w₁ w₂ i w k θ ∈ Ioo (-(Real.pi / 2)) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := window_subset hw
  have hi' : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  suffices ∀ k θ, θ ∈ Ico 0 (2 * Real.pi) →
      straightY w₁ w₂ i w k θ ∈ Ioo (-(Real.pi / 2)) 0 by
    obtain ⟨q, τ, hτ, e⟩ := exists_int_mul_add_mem_Ico θ
    rw [e, lift_zpow (straightY_add_two_pi w)]
    exact this _ τ hτ
  intro k θ hθ
  rcases le_or_gt (3 / 2 * w) |θ - midAngle w₁ w₂| with h | h
  · rw [straightY_of_far hw k hθ h]
    exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_zero.2
      (by linarith [one_le_strandPos_fst (switchWord w₁ w₂ i true) k θ])⟩
  rw [abs_lt] at h
  have e : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)) :=
    ⟨by linarith, by linarith⟩
  by_cases hk : (strandPerm w₁ k).val = i.val ∨ (strandPerm w₁ k).val = i.val + 1
  · obtain ⟨l, u⟩ := (straightY_pair k hk e hw hθ.2).1
    refine ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) l, u.trans_lt ?_⟩
    refine Real.arctan_lt_zero.2 ?_
    have : (i.val : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hi'
    linarith
  · rw [straightY_other k (by omega) (by omega) e hw hθ.2]
    refine ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_zero.2 ?_⟩
    have : ((strandPerm w₁ k).val : ℝ) + 1 ≤ n := by exact_mod_cast (strandPerm w₁ k).isLt
    linarith

/-- The angles `y₀` and heights `h₀` are those of the smoothed crossing over the turn of the
closed braid: the strands outside the window, with the two strands of the letter exchanged after
it, and inside the window the strand of the lower slot above the one of the upper slot. -/
structure IsSmoothing (w₁ w₂ : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (w : ℝ)
    (A B : Fin n) (y₀ h₀ : Fin n → ℝ → ℝ) : Prop where
  /-- After a turn the angles are those of the next slot. -/
  shift : ∀ k θ, y₀ k (θ + 2 * Real.pi) =
    y₀ ((strandPerm (switchWord w₁ w₂ i true) * Equiv.swap A B) k) θ
  /-- Before the crossing. -/
  before : ∀ k θ, 0 ≤ θ → θ ≤ midAngle w₁ w₂ - w →
    y₀ k θ = straightY w₁ w₂ i w k θ ∧ h₀ k θ = wordH (switchWord w₁ w₂ i true) k θ
  /-- After the crossing. -/
  after : ∀ k θ, midAngle w₁ w₂ + w ≤ θ → θ ≤ 2 * Real.pi →
    y₀ k θ = straightY w₁ w₂ i w (Equiv.swap A B k) θ ∧
      h₀ k θ = wordH (switchWord w₁ w₂ i true) (Equiv.swap A B k) θ
  /-- In the window. -/
  middle : ∀ θ, |θ - midAngle w₁ w₂| < w →
    (∀ k, k ≠ A → k ≠ B → y₀ k θ = straightY w₁ w₂ i w k θ) ∧ y₀ B θ < y₀ A θ ∧
      |y₀ A θ - levelY n (i.val + 1 / 2)| ≤ 4 * w ∧ |y₀ B θ - levelY n (i.val + 1 / 2)| ≤ 4 * w

/-- The switch of the straightened crossing. -/
theorem exists_smoothing {R : Type*} [CommRing R] (a z δ : R) (hw : IsStraightWidth w₁ w₂ i w)
    (hi : i.val < n) (hi' : i.val + 1 < n) :
    ∃ (y₀ h₀ : Fin n → ℝ → ℝ) (H₀ : IsLoop (strandPerm (switchWord w₁ w₂ i true) *
        Equiv.swap (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi)) y₀ h₀),
      TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ (switchWord w₁ w₂ i true)) -
        TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ (switchWord w₁ w₂ i false)) =
        z • element a z δ H₀ ∧
      IsSmoothing w₁ w₂ i w (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi) y₀ h₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := window_subset hw
  have hw0 := hw.1
  set T := switchWord w₁ w₂ i with hT
  set π := strandPerm (T true) with hπ
  set y := straightY w₁ w₂ i w with hy
  set θ₀ := midAngle w₁ w₂ with hθ₀
  set A := slotStrand w₁ (i.val + 1) hi' with hA
  set B := slotStrand w₁ i.val hi with hB
  have eA : (strandPerm w₁ A).val = i.val + 1 := slotStrand_val _ _ _
  have eB : (strandPerm w₁ B).val = i.val := slotStrand_val _ _ _
  have hAB : A ≠ B := slotStrand_ne w₁ hi hi'
  have hslot : ∀ k, k ≠ A → k ≠ B →
      (strandPerm w₁ k).val ≠ i.val ∧ (strandPerm w₁ k).val ≠ i.val + 1 :=
    fun k => slot_ne hi hi'
  have hrange' : ∀ k θ, -(Real.pi / 2) < y k θ ∧ y k θ < 0 := fun k θ => straightY_mem hw k θ
  have hyshift : ∀ k θ, y k (θ + 2 * Real.pi) = y (π k) θ := straightY_add_two_pi w
  -- the loops of the two signs
  have hfst : ∀ b, wordY (T b) = wordY (T true) := fun b => by
    funext k θ
    simp only [wordY, hT, strandPos_switchWord_fst w₁ w₂ i b]
  have hloop : ∀ b, IsLoop π (wordY (T true)) (wordH (T b)) := fun b => by
    have := isLoop_word (T b)
    rwa [hfst, hT, strandPerm_switchWord] at this
  have hstraight : ∀ b, IsLoop π y (wordH (T b)) := fun b => by
    obtain ⟨Y, Z, -, -, hYZ, -, -, e₁, e₂⟩ := homotopic_straightY b hw (hloop b)
    have := hYZ 1 (right_mem_Icc.2 zero_le_one)
    rwa [e₁, e₂] at this
  have helem : ∀ b, TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ (T b)) =
      element a z δ (hstraight b) := fun b => by
    rw [element_word]
    refine element_congr (Eq.trans ?_
      (loopClass_eq_of_homotopic (homotopic_straightY b hw (hloop b)) (hloop b) _))
    exact (loopClass_relabel _ (Equiv.refl _) _
      (fun k θ => congrArg Circle.exp (congrFun (congrFun (hfst b).symm k) θ)) fun k θ => rfl).symm
  -- values at and near the crossing
  have hturn : ∀ θ, |θ - θ₀| ≤ 3 / 2 * w →
      θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)) ∧
        θ < 2 * Real.pi := fun θ h => by
    rw [abs_le] at h
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hlineA : ∀ θ, |θ - θ₀| ≤ w → y A θ = levelY n (i.val + 1 / 2) - (θ - θ₀) := fun θ h => by
    obtain ⟨e, e'⟩ := hturn θ (h.trans (by linarith))
    rw [hy, (straightY_pair A (Or.inr eA) e hw e').2 h, crossY, if_neg (by omega), if_pos eA]
  have hlineB : ∀ θ, |θ - θ₀| ≤ w → y B θ = levelY n (i.val + 1 / 2) + (θ - θ₀) := fun θ h => by
    obtain ⟨e, e'⟩ := hturn θ (h.trans (by linarith))
    rw [hy, (straightY_pair B (Or.inl eB) e hw e').2 h, crossY, if_pos eB]
  have hA₀ : y A θ₀ = levelY n (i.val + 1 / 2) := by
    rw [hlineA θ₀ (by simpa using hw0.le), sub_self, sub_zero]
  have hs₀ : crossBump (θ₀ / letterAngle w₁ w₂ - w₁.length) = 1 := by
    rw [hθ₀, midAngle, mul_div_cancel_left₀ _ (letterAngle_pos w₁ w₂).ne', add_sub_cancel_left,
      crossBump_half]
  obtain ⟨hI₀, hI₀'⟩ := hturn θ₀ (by simp; linarith)
  have hHA : ∀ b, wordH (T b) A θ₀ = bif b then 1 / 2 else -(1 / 2) := fun b => by
    rw [hT, (wordH_letter b A hI₀).2.2 eA, hs₀, mul_one]
  have hHB : ∀ b, wordH (T b) B θ₀ = bif b then -(1 / 2) else 1 / 2 := fun b => by
    rw [hT, (wordH_letter b B hI₀).2.1 eB, hs₀, mul_one]
  -- the switch
  obtain ⟨y₀, h₀, H₀, hrel, hl₀, hleft, hright, hmid⟩ :=
    exists_switch (a' := a) (z := z) (δ := δ) (hstraight true) (m := 0)
      (fun k θ => by simp [hy, straightY_add_two_pi, hπ, hT]) (a := A) (b := B) hAB
      (θ₀ := θ₀) (p := -1) (q := 1) (w := w)
      (by norm_num) hw0 (fun θ h => by rw [hlineA θ h, hA₀]; ring)
      (fun θ h => by rw [hlineB θ h, hA₀]; ring)
      (by rw [hHA, hHB]; norm_num)
      (fun k ha hb he => by
        exfalso
        obtain ⟨e1, e2⟩ := hslot k ha hb
        rw [hA₀, hy, straightY_other k e1 e2 hI₀ hw hI₀'] at he
        have hk := (levelY_strictMono n).injective (eq_of_exp_eq he (by
          have b1 := abs_lt.1 (abs_arctan_lt (-((n : ℝ) - (strandPerm w₁ k).val)))
          have b2 := abs_lt.1 (abs_arctan_lt (-((n : ℝ) - (i.val + 1 / 2))))
          simp only [levelY]
          rw [abs_lt]
          constructor <;> linarith [Real.pi_pos]))
        have : (2 : ℝ) * (strandPerm w₁ k).val = 2 * i.val + 1 := by linarith
        have : 2 * (strandPerm w₁ k).val = 2 * i.val + 1 := by exact_mod_cast this
        omega)
      (hstraight false) (by rw [hHA, hHB]; norm_num)
      (fun θ hθ k l hkl he hx hlt => by
        obtain ⟨q, τ, hτ, eθ⟩ := exists_int_mul_add_mem_Ico θ
        have hk' := fun b => (add_turns (hstraight b) k τ q).2
        have hl' := fun b => (add_turns (hstraight b) l τ q).2
        rw [eθ, (add_turns (hstraight true) k τ q).1, (add_turns (hstraight true) l τ q).1] at he
        rw [eθ, hk', hl'] at hlt
        rw [eθ, hk', hl']
        generalize hk₁ : (π ^ q) k = k₁ at he hlt ⊢
        generalize hl₁ : (π ^ q) l = l₁ at he hlt ⊢
        have hne : k₁ ≠ l₁ := by rw [← hk₁, ← hl₁]; exact (π ^ q).injective.ne hkl
        by_cases hI : τ ∈ Ioo (letterAngle w₁ w₂ * w₁.length)
            (letterAngle w₁ w₂ * (w₁.length + 1))
        swap
        · rwa [wordH, wordH, hT, strandPos_switchWord_eq _ _ _ false _ hτ.1 hτ.2.le hI,
            strandPos_switchWord_eq _ _ _ false _ hτ.1 hτ.2.le hI]
        have hI' : τ ∈ Icc (letterAngle w₁ w₂ * w₁.length)
            (letterAngle w₁ w₂ * (w₁.length + 1)) := Ioo_subset_Icc_self hI
        have heq : y k₁ τ = y l₁ τ := eq_of_exp_eq he (by
          have r1 := hrange' k₁ τ
          have r2 := hrange' l₁ τ
          rw [abs_lt]
          constructor <;> linarith [Real.pi_pos])
        -- the only meeting in the letter is the crossing
        have hmeet : ∀ k l, strandPerm w₁ k < strandPerm w₁ l → y k τ = y l τ →
            (τ = θ₀ ∧ k = B ∧ l = A) := by
          intro k l hkl he
          obtain ⟨g1, g2⟩ := straightY_lt hkl hI' hw hτ.2
          by_cases hp : (strandPerm w₁ k).val = i.val ∧ (strandPerm w₁ l).val = i.val + 1
          · rcases lt_trichotomy τ θ₀ with h | h | h
            · exact absurd he (g2 (Or.inr h)).ne
            · exact ⟨h, (strandPerm w₁).injective (Fin.ext (hp.1.trans eB.symm)),
                (strandPerm w₁).injective (Fin.ext (hp.2.trans eA.symm))⟩
            · exact absurd he (g1 hp h).ne'
          · exact absurd he (g2 (Or.inl hp)).ne
        obtain ⟨hτ₀, hpair⟩ : τ = θ₀ ∧ ((k₁ = A ∧ l₁ = B) ∨ (k₁ = B ∧ l₁ = A)) := by
          rcases lt_or_gt_of_ne ((strandPerm w₁).injective.ne hne) with h | h
          · obtain ⟨e, e1, e2⟩ := hmeet _ _ h heq
            exact ⟨e, Or.inr ⟨e1, e2⟩⟩
          · obtain ⟨e, e1, e2⟩ := hmeet _ _ h heq.symm
            exact ⟨e, Or.inl ⟨e2, e1⟩⟩
        subst hτ₀
        have hq : q = 0 := by
          rw [eθ] at hθ
          have a1 : (-1 : ℝ) < q := by nlinarith [hθ.1, Real.pi_pos]
          have a2 : (q : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
          have a1' : -1 < q := by exact_mod_cast a1
          have a2' : q < 1 := by exact_mod_cast a2
          omega
        subst hq
        simp only [zpow_zero, Equiv.Perm.one_apply] at hk₁ hl₁
        subst hk₁ hl₁
        exact absurd ⟨by simpa using eθ, hpair⟩ hx)
  rw [hA₀] at hmid
  have hl₀' : ∀ k θ, y₀ k (θ + 2 * Real.pi) = y₀ ((π * Equiv.swap A B) k) θ := fun k θ => by
    simpa using hl₀ k θ
  refine ⟨y₀, h₀, H₀, by rw [helem, helem, hrel], hl₀', fun k θ hθ hθ' => ?_,
    fun k θ h h' => hright k θ h (by linarith), fun θ h => ?_⟩
  · rcases le_or_gt (θ₀ - Real.pi) θ with h | h
    · exact hleft k θ (by linarith [hw.2.1, Real.pi_pos]) hθ'
    obtain ⟨j, rfl⟩ := (π * Equiv.swap A B).surjective k
    obtain ⟨e1, e2⟩ := hright j (θ + 2 * Real.pi) (by linarith) (by linarith)
    rw [hl₀', hyshift] at e1
    rw [H₀.shift_h, (hstraight true).shift_h] at e2
    exact ⟨by simpa using e1, by simpa using e2⟩
  · have h' := abs_lt.1 h
    obtain ⟨o, hba, b1, b2, -⟩ := hmid θ h
      ⟨by linarith [Real.two_le_pi, hw.2.1], by linarith [Real.two_le_pi, hw.2.1]⟩
    norm_num at b1 b2
    exact ⟨fun k ha hb => (o k ha hb).1, hba, b1, b2⟩

/-- The angles of a smoothing stay within a quarter turn, below zero. -/
theorem IsSmoothing.mem {A B : Fin n} {y₀ h₀ : Fin n → ℝ → ℝ}
    (S : IsSmoothing w₁ w₂ i w A B y₀ h₀) (hw : IsStraightWidth w₁ w₂ i w)
    (k : Fin n) (θ : ℝ) : y₀ k θ ∈ Ioo (-(Real.pi / 2)) 0 := by
  have hi' : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  suffices ∀ k θ, θ ∈ Ico 0 (2 * Real.pi) → y₀ k θ ∈ Ioo (-(Real.pi / 2)) 0 by
    obtain ⟨q, τ, hτ, e⟩ := exists_int_mul_add_mem_Ico θ
    rw [e, lift_zpow S.shift]
    exact this _ τ hτ
  intro k θ hθ
  rcases le_or_gt θ (midAngle w₁ w₂ - w) with h | h
  · rw [(S.before k θ hθ.1 h).1]; exact straightY_mem hw _ _
  rcases le_or_gt (midAngle w₁ w₂ + w) θ with h' | h'
  · rw [(S.after k θ h' hθ.2.le).1]; exact straightY_mem hw _ _
  obtain ⟨o, -, b1, b2⟩ := S.middle θ (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [abs_le] at b1 b2
  have u : levelY n (i.val + 1) < 0 := Real.arctan_lt_zero.2 (by
    have : (i.val : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hi'
    linarith)
  have l : -(Real.pi / 2) < levelY n i.val := Real.neg_pi_div_two_lt_arctan _
  by_cases ha : k = A
  · subst ha
    constructor <;> linarith [hw.2.2.1, hw.2.2.2]
  by_cases hb : k = B
  · subst hb
    constructor <;> linarith [hw.2.2.1, hw.2.2.2]
  rw [o k ha hb]
  exact straightY_mem hw _ _

/-- During the letter a smoothing keeps the strands in their slots. -/
theorem IsSmoothing.lt (hi : i.val < n) (hi' : i.val + 1 < n) {y₀ h₀ : Fin n → ℝ → ℝ}
    (S : IsSmoothing w₁ w₂ i w (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi) y₀ h₀)
    (hw : IsStraightWidth w₁ w₂ i w) {θ : ℝ}
    (hθ : θ ∈ Icc (letterAngle w₁ w₂ * w₁.length) (letterAngle w₁ w₂ * (w₁.length + 1)))
    (hθ' : θ < 2 * Real.pi) {k l : Fin n} (hkl : strandPerm w₁ k < strandPerm w₁ l) :
    y₀ k θ < y₀ l θ := by
  obtain ⟨h1, h2, h3, h4⟩ := window_subset hw
  have hw0 := hw.1
  set θ₀ := midAngle w₁ w₂ with hθ₀
  set A := slotStrand w₁ (i.val + 1) hi' with hA
  set B := slotStrand w₁ i.val hi with hB
  have eA : (strandPerm w₁ A).val = i.val + 1 := slotStrand_val _ _ _
  have eB : (strandPerm w₁ B).val = i.val := slotStrand_val _ _ _
  have hslot : ∀ k, k ≠ A → k ≠ B →
      (strandPerm w₁ k).val ≠ i.val ∧ (strandPerm w₁ k).val ≠ i.val + 1 :=
    fun k => slot_ne hi hi'
  have hkl' : (strandPerm w₁ k).val < (strandPerm w₁ l).val := hkl
  rcases le_or_gt θ (θ₀ - w) with h | h
  · rw [(S.before k θ (h3.trans hθ.1) h).1, (S.before l θ (h3.trans hθ.1) h).1]
    exact (straightY_lt hkl hθ hw hθ').2 (Or.inr (by linarith))
  rcases le_or_gt (θ₀ + w) θ with h' | h'
  · rw [(S.after k θ h' hθ'.le).1, (S.after l θ h' hθ'.le).1]
    by_cases hp : (strandPerm w₁ k).val = i.val ∧ (strandPerm w₁ l).val = i.val + 1
    · obtain rfl : k = B := (strandPerm w₁).injective (Fin.ext (hp.1.trans eB.symm))
      obtain rfl : l = A := (strandPerm w₁).injective (Fin.ext (hp.2.trans eA.symm))
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact (straightY_lt hkl hθ hw hθ').1 hp (by linarith)
    · have hlt : strandPerm w₁ (Equiv.swap A B k) < strandPerm w₁ (Equiv.swap A B l) ∧
          ¬((strandPerm w₁ (Equiv.swap A B k)).val = i.val ∧
            (strandPerm w₁ (Equiv.swap A B l)).val = i.val + 1) := by
        have hcase' : ∀ k, ((strandPerm w₁ k).val = i.val + 1 ∧ Equiv.swap A B k = B) ∨
            ((strandPerm w₁ k).val = i.val ∧ Equiv.swap A B k = A) ∨
            (((strandPerm w₁ k).val ≠ i.val ∧ (strandPerm w₁ k).val ≠ i.val + 1) ∧
              Equiv.swap A B k = k) := fun k => by
          by_cases ha : k = A
          · subst ha; exact Or.inl ⟨eA, Equiv.swap_apply_left _ _⟩
          by_cases hb : k = B
          · subst hb; exact Or.inr (Or.inl ⟨eB, Equiv.swap_apply_right _ _⟩)
          exact Or.inr (Or.inr ⟨hslot k ha hb, Equiv.swap_apply_of_ne_of_ne ha hb⟩)
        rw [Fin.lt_def]
        rcases hcase' k with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
          rcases hcase' l with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ <;>
          rw [b, b'] <;> simp only [eA, eB] at * <;> omega
      exact (straightY_lt hlt.1 hθ hw hθ').2 (Or.inl hlt.2)
  have hin : |θ - θ₀| < w := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨o, hba, b1, b2⟩ := S.middle θ hin
  rw [abs_le] at b1 b2
  have hbound : ∀ k, k = A ∨ k = B →
      levelY n i.val < y₀ k θ ∧ y₀ k θ < levelY n (i.val + 1) := by
    rintro k (rfl | rfl) <;> constructor <;> linarith [hw.2.2.1, hw.2.2.2]
  have hother : ∀ k, k ≠ A → k ≠ B → y₀ k θ = levelY n (strandPerm w₁ k).val := fun k ha hb => by
    rw [o k ha hb, straightY_other k (hslot k ha hb).1 (hslot k ha hb).2 hθ hw hθ']
  have hcase : ∀ k, (k = A ∨ k = B) ∨ (k ≠ A ∧ k ≠ B) := fun k => by tauto
  rcases hcase k with hk | hk <;> rcases hcase l with hl | hl
  · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · exact absurd hkl (lt_irrefl _)
    · rw [eA, eB] at hkl'; omega
    · exact hba
    · exact absurd hkl (lt_irrefl _)
  · rw [hother l hl.1 hl.2]
    refine (hbound k hk).2.trans_le ((levelY_strictMono n).monotone ?_)
    have e := hslot l hl.1 hl.2
    have : i.val + 1 ≤ (strandPerm w₁ l).val := by
      rcases hk with rfl | rfl <;> omega
    exact_mod_cast this
  · rw [hother k hk.1 hk.2]
    refine lt_of_le_of_lt ((levelY_strictMono n).monotone ?_) (hbound l hl).1
    have e := hslot k hk.1 hk.2
    have : (strandPerm w₁ k).val ≤ i.val := by
      rcases hl with rfl | rfl <;> omega
    exact_mod_cast this
  · rw [hother k hk.1 hk.2, hother l hl.1 hl.2]
    exact levelY_strictMono n (by exact_mod_cast hkl')

/-- A smoothing is a loop of configurations of the half-plane reading the word without the
letter, at the angles of the torus. -/
theorem IsSmoothing.exists_readsOn (hi : i.val < n) (hi' : i.val + 1 < n)
    {y₀ h₀ : Fin n → ℝ → ℝ}
    (S : IsSmoothing w₁ w₂ i w (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi) y₀ h₀)
    (hw : IsStraightWidth w₁ w₂ i w)
    (H₀ : IsLoop (strandPerm (switchWord w₁ w₂ i true) *
      Equiv.swap (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi)) y₀ h₀) :
    ∃ r₀, (∀ k θ, Real.arctan (-(r₀ k θ)) = y₀ k θ) ∧
      IsConfLoop (strandPerm (switchWord w₁ w₂ i true) *
        Equiv.swap (slotStrand w₁ (i.val + 1) hi') (slotStrand w₁ i.val hi)) r₀ h₀ ∧
      ReadsOn r₀ h₀ (w₁ ++ w₂) (Equiv.refl _) 0 (2 * Real.pi) := by
  obtain ⟨h1, h2, h3, h4⟩ := window_subset hw
  have hw0 := hw.1
  set T := switchWord w₁ w₂ i with hT
  set π := strandPerm (T true) with hπ
  set y := straightY w₁ w₂ i w with hy
  set θ₀ := midAngle w₁ w₂ with hθ₀
  set A := slotStrand w₁ (i.val + 1) hi' with hA
  set B := slotStrand w₁ i.val hi with hB
  have hrange₀' : ∀ k θ, -(Real.pi / 2) < y₀ k θ ∧ y₀ k θ < 0 := fun k θ => S.mem hw k θ
  have hyshift : ∀ k θ, y k (θ + 2 * Real.pi) = y (π k) θ := straightY_add_two_pi w
  set r₀ : Fin n → ℝ → ℝ := fun k θ => -Real.tan (y₀ k θ) with hr₀
  have hatan : ∀ k θ, Real.arctan (-(r₀ k θ)) = y₀ k θ := fun k θ => by
    rw [hr₀, neg_neg]
    exact Real.arctan_tan (hrange₀' k θ).1 (by linarith [(hrange₀' k θ).2, Real.pi_pos])
  have hc₀ : IsConfLoop (π * Equiv.swap A B) r₀ h₀ := by
    refine ⟨fun k => (contDiff_iff_contDiffAt.2 fun θ => ?_).neg, H₀.contDiff_h,
      fun k θ => neg_pos.2 (Real.tan_neg_of_neg_of_pi_div_two_lt (hrange₀' k θ).2 (hrange₀' k θ).1),
      fun θ k l e e' => H₀.inj θ k l ?_ e', fun k θ => by simp only [hr₀]; rw [S.shift], H₀.shift_h⟩
    · refine (Real.contDiffAt_tan.2 ?_).comp θ (H₀.contDiff_y k).contDiffAt
      exact (Real.cos_pos_of_mem_Ioo
        ⟨(hrange₀' k θ).1, by linarith [(hrange₀' k θ).2, Real.pi_pos]⟩).ne'
    · rw [← hatan k θ, ← hatan l θ, e]
  refine ⟨r₀, hatan, hc₀, ?_⟩
  set δ' := letterAngle w₁ w₂ with hδ'
  have hδ : 0 < δ' := letterAngle_pos w₁ w₂
  have hm : δ' * ((w₁.length : ℝ) + 1 + w₂.length) = 2 * Real.pi := letterAngle_mul w₁ w₂
  have hidle : ∀ α β, δ' * w₁.length ≤ α → β ≤ δ' * (w₁.length + 1) → β < 2 * Real.pi →
      IdleOn r₀ (strandPerm w₁) α β := fun α β ha hb hb' θ hθ k l hkl =>
    neg_lt_neg (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (hrange₀' k θ).1
      (by linarith [(hrange₀' l θ).2, Real.pi_pos])
      (S.lt hi hi' hw ⟨ha.trans hθ.1, hθ.2.trans hb⟩ (lt_of_le_of_lt hθ.2 hb') hkl))
  have hside : ∀ k θ, y k θ = wordY (T true) k θ → -Real.tan (y k θ) = (strandPos (T true) k θ).1 :=
    fun k θ e => by rw [e, wordY, Real.tan_arctan, neg_neg]
  have hafter : ReadsOn r₀ h₀ w₂ (strandPerm w₁) (θ₀ + w) (2 * Real.pi) := by
    have hread : ∀ θ ∈ Icc (θ₀ + w) (2 * Real.pi), ∀ k,
        δ' * (w₁.length + 1) ≤ θ →
        r₀ k θ = (n : ℝ) - (strand w₂ (strandPerm w₁ k) ((θ - δ' * (w₁.length + 1)) / δ')).re ∧
        h₀ k θ = -(strand w₂ (strandPerm w₁ k) ((θ - δ' * (w₁.length + 1)) / δ')).im := by
      intro θ hθ k hθ₁
      obtain ⟨e1, e2⟩ := S.after k θ hθ.1 hθ.2
      have hfar : ∀ c, y c θ = wordY (T true) c θ := fun c => by
        rcases hθ.2.lt_or_eq with hlt | rfl
        · exact straightY_of_far hw c ⟨by linarith, hlt⟩
            (le_trans (by linarith) (le_abs_self _))
        · have e := hyshift c 0
          rw [zero_add] at e
          rw [e, hy, straightY_of_far hw _ ⟨le_rfl, by linarith⟩
            (le_trans (by linarith) (neg_le_abs _)), ← wordY_add_two_pi, zero_add]
      have hval : strandPos (T true) (Equiv.swap A B k) θ =
          pagePos n (strand w₂ (strandPerm w₁ k) ((θ - δ' * (w₁.length + 1)) / δ')) := by
        rw [hT, strandPos_switchWord_of_mem _ _ _ _ _ (by linarith) hθ.2,
          strand_switchWord_after _ _ _ _ _ (by rw [le_div_iff₀ hδ]; linarith),
          adjSwap_slot hi hi']
        congr 2
        show θ / δ' - _ - 1 = _
        field_simp
        ring
      refine ⟨?_, ?_⟩
      · show -Real.tan (y₀ k θ) = _
        rw [e1]
        exact (hside _ θ (hfar _)).trans (congrArg Prod.fst hval)
      · exact e2.trans (congrArg Prod.snd hval)
    rcases eq_or_ne w₂ [] with rfl | hne
    · refine ⟨by linarith, fun θ hθ k l hkl => ?_⟩
      rcases le_or_gt θ (δ' * (w₁.length + 1)) with h | h
      · rcases hθ.2.lt_or_eq with hlt | rfl
        · exact hidle θ θ (by linarith [hθ.1]) h hlt θ ⟨le_rfl, le_rfl⟩ k l hkl
        · rw [(hread _ hθ k (by simpa using hm.le)).1, (hread _ hθ l (by simpa using hm.le)).1]
          simp only [strand_nil, Complex.natCast_re]
          have : ((strandPerm w₁ k).val : ℝ) < (strandPerm w₁ l).val := by exact_mod_cast hkl
          linarith
      · exfalso
        simp only [List.length_nil, Nat.cast_zero, add_zero] at hm
        linarith [hθ.2]
    have hlen : (1 : ℝ) ≤ (w₂.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hne
    have hlt : δ' * (w₁.length + 1) < 2 * Real.pi := by nlinarith
    refine ReadsOn.extend_left (by linarith) (hidle _ _ (by linarith) le_rfl hlt) ?_
    refine readsOn_of_strand (n : ℝ) hδ w₂ _ hlt (by linarith)
      (fun θ hθ k => (hread θ ⟨by linarith [hθ.1], hθ.2⟩ k hθ.1).1)
      fun θ hθ k => (hread θ ⟨by linarith [hθ.1], hθ.2⟩ k hθ.1).2
  have hbefore : ReadsOn r₀ h₀ w₂ (strandPerm w₁) (δ' * w₁.length) (2 * Real.pi) :=
    ReadsOn.extend_left (by linarith) (hidle _ _ le_rfl (by linarith) (by linarith)) hafter
  rcases eq_or_ne w₁ [] with rfl | hne
  · simpa [Equiv.Perm.one_def] using hbefore
  have hlen : (1 : ℝ) ≤ (w₁.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hne
  have hfirst : ∀ θ ∈ Icc 0 (δ' * w₁.length), ∀ k,
      r₀ k θ = (n : ℝ) - (strand w₁ k ((θ - 0) / δ')).re ∧
        h₀ k θ = -(strand w₁ k ((θ - 0) / δ')).im := by
    intro θ hθ k
    obtain ⟨e1, e2⟩ := S.before k θ hθ.1 (by linarith [hθ.2])
    have hfar : y k θ = wordY (T true) k θ := straightY_of_far hw k
      ⟨hθ.1, by linarith [hθ.2]⟩ (le_trans (by linarith [hθ.2]) (neg_le_abs _))
    have hval : strandPos (T true) k θ = pagePos n (strand w₁ k ((θ - 0) / δ')) := by
      rw [hT, strandPos_switchWord_of_mem _ _ _ _ _ hθ.1 (by linarith [hθ.2]), switchWord,
        strand_append_of_le _ _ _ (by rw [div_le_iff₀ hδ]; linarith [hθ.2]), sub_zero]
    refine ⟨?_, ?_⟩
    · show -Real.tan (y₀ k θ) = _
      rw [e1]
      exact (hside _ θ hfar).trans (congrArg Prod.fst hval)
    · exact e2.trans (congrArg Prod.snd hval)
  refine ReadsOn.append (readsOn_of_strand (n : ℝ) hδ w₁ _ (α := 0)
    (β := δ' * w₁.length) (by nlinarith) (by linarith)
    (fun θ hθ k => by rw [Equiv.refl_apply]; exact (hfirst θ hθ k).1)
    fun θ hθ k => by rw [Equiv.refl_apply]; exact (hfirst θ hθ k).2) ?_
  rwa [GridPosition.slotsAfter_eq_trans_strandPerm, Equiv.refl_trans]

/-- **The skein relation of closed braids on the torus.** -/
theorem decorate_closure_sub {R : Type*} [CommRing R] (a z δ : R)
    (w₁ w₂ : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ (w₁ ++ (i, true) :: w₂)) -
      TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ (w₁ ++ (i, false) :: w₂)) =
      z • TorusAlgebra.decorate a z δ 1 (FramedAnnulus.closure a z δ (w₁ ++ w₂)) := by
  obtain ⟨w, hw⟩ := exists_isStraightWidth w₁ w₂ i
  have hi : i.val < n := lt_of_lt_of_le i.isLt (Nat.sub_le n 1)
  have hi' : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  obtain ⟨y₀, h₀, H₀, hrel, S⟩ := exists_smoothing a z δ hw hi hi'
  obtain ⟨r₀, hatan, hc₀, hread⟩ := S.exists_readsOn hi hi' hw H₀
  rw [← element_eq_of_readsOn hc₀ hread]
  refine hrel.trans (congrArg (z • ·) (element_congr ?_))
  exact loopClass_relabel _ (Equiv.refl _) _ (fun k θ => by simp [hatan]) fun k θ => rfl

end Homfly.TorusLoop

namespace Homfly.FramedAnnulus

/-- **The skein relation of closed braids**, `L₊ - L₋ = z L₀`. -/
theorem closure_sub_closure {R : Type*} [CommRing R] (a z δ : R) {n : ℕ}
    (w₁ w₂ : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    closure a z δ (w₁ ++ (i, true) :: w₂) - closure a z δ (w₁ ++ (i, false) :: w₂) =
      z • closure a z δ (w₁ ++ w₂) :=
  TorusAlgebra.decorate_one_injective a z δ <| by
    rw [map_sub, map_smul]
    exact TorusLoop.decorate_closure_sub a z δ w₁ w₂ i

end Homfly.FramedAnnulus
