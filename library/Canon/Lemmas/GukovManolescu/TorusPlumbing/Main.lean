import Canon.Lemmas.GukovManolescu.TorusPlumbing.Base
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Numbering

/-!
# The torus knot as a plumbed knot

The star with centre `-1` and the two legs of `T(a, b)` is negative definite, and the torus knot is
the fibre over its centre.

## Main results

* `Plumbing.exists_isTorusKnotLegs_isPlumbedKnot`.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Plumbing

/-- **The torus knot is a plumbed knot** of the star with the legs of its plumbing graph. -/
theorem exists_isTorusKnotLegs_isPlumbedKnot {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    ∃ (l₁ l₂ : ℕ) (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ),
      IsTorusKnotLegs a b k₁ k₂ ∧ (twoLegStar k₁ k₂).IsNegativeDefinite ∧
        IsPlumbedKnot ((twoLegStar k₁ k₂).attachChain
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) ![0])
          (Fin.last (1 + (l₁ + 1) + (l₂ + 1))) (torusKnot a b hab) := by
  obtain ⟨α, β, hα, hαa, hαc, hβ, hβb, hβc, he⟩ :=
    exists_leg_numerators ha hb (by simpa [Int.gcd_natCast_natCast] using hab)
  have he' : (α : ℤ) * b + (β : ℤ) * a + 1 = (a : ℤ) * b := by exact_mod_cast he
  obtain ⟨l₁, k₁, hk₁, hc₁, m₁, hm₁, L₁, T₁, par₁, w₁, p₁, q₁, g₁, h₁, hL₁, hg₁, hpar₁, hold₁,
      hhead₁, hnew₁⟩ :=
    IsStage.exists_chain hα hαa hαc (TorusModel.isStage_base he') 2 (by decide)
      (by simp [TorusModel.baseW]) (by simp [TorusModel.baseP]) (by simp [TorusModel.baseQ])
  obtain ⟨hw3, hp3, hq3⟩ := hold₁ 3 (by omega) (by simp)
  obtain ⟨l₂, k₂, hk₂, hc₂, m, hm, L, T, par, w, p, q, g, h, hL, hg, hpar, hold, hhead, hnew⟩ :=
    IsStage.exists_chain hβ hβb hβc h₁ ⟨3, by omega⟩ (by simp)
      (by simpa [TorusModel.baseW] using hw3) (by simpa [TorusModel.baseP] using hp3)
      (by simpa [TorusModel.baseQ] using hq3)
  refine ⟨l₁, l₂, k₁, k₂, ⟨hk₁, hk₂, α, β, he, hc₁, hc₂⟩,
    isNegativeDefinite_twoLegStar k₁ k₂ (by omega) (by omega) he hk₁ hk₂ hc₁ hc₂, ?_⟩
  subst hm₁
  -- the values on the components of the base link
  have hbase : ∀ i, i < 4 → par i = 0 := fun i hi => by
    rw [hpar i (by omega), hpar₁ i (by omega)]
  refine h.isPlumbedKnot k₁ k₂ (by omega) (fun t => ?_) (fun x hx => ?_) (hbase 1 (by omega))
    (fun i => ?_) ?_
  · exact (hL 0 (by omega) t).trans ((hL₁ 0 (by omega) t).trans (TorusModel.baseLink_zero t))
  · -- the parents
    have hx' := x.isLt
    rcases lt_trichotomy x.val (2 + l₁) with hlt | heq | hgt
    · rcases (by omega : x.val = 1 ∨ 2 ≤ x.val) with h2 | h3
      · rw [h2, show stageIndex l₁ 1 = 2 by unfold stageIndex; (repeat' split) <;> omega,
          hbase 2 (by omega)]
        unfold stageIndex starParent
        (repeat' split) <;> omega
      · obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le h3
        have hv := (hnew₁ ⟨a', by omega⟩).1
        simp only [Fin.val_two] at hv
        rw [show stageIndex l₁ x.val = 2 + 2 + a' by unfold stageIndex; (repeat' split) <;> omega,
          hpar _ (by omega), hv]
        unfold stageIndex starParent
        (repeat' split) <;> omega
    · rw [heq, show stageIndex l₁ (2 + l₁) = 3 by unfold stageIndex; (repeat' split) <;> omega,
        hbase 3 (by omega)]
      unfold stageIndex starParent
      (repeat' split) <;> omega
    · obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le hgt
      have hv := (hnew ⟨a', by omega⟩).1
      simp only at hv
      rw [show stageIndex l₁ x.val = 2 + l₁ + 2 + a' by
        unfold stageIndex; (repeat' split) <;> omega, hv]
      unfold stageIndex starParent
      (repeat' split) <;> omega
  · -- the weights and coefficients
    have hkeep : ∀ y, y < 4 → y ≠ 2 → y ≠ 3 → w y = TorusModel.baseW y ∧
        p y = TorusModel.baseP a b y ∧ q y = TorusModel.baseQ α β y := fun y hy h2 h3 => by
      obtain ⟨a1, a2, a3⟩ := hold y (by omega) h3
      obtain ⟨b1, b2, b3⟩ := hold₁ y (by omega) (by simpa using h2)
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.fin_one_eq_zero i]
        simpa [stageIndex, twoLegStar, Graph.attachChain, TorusModel.baseW, TorusModel.baseP,
          TorusModel.baseQ] using hkeep 0 (by omega) (by omega) (by omega)
      | right i =>
        have hw : (twoLegStar k₁ k₂).weight (Fin.castAdd (l₂ + 1) (Fin.natAdd 1 i)) = k₁ i := by
          simp [twoLegStar, Graph.attachChain]
        rw [hw]
        induction i using Fin.cases with
        | zero =>
          obtain ⟨a1, a2, a3⟩ := hold 2 (by omega) (by simp)
          obtain ⟨b1, b2, b3⟩ := hhead₁
          simp only [Fin.val_two] at b1 b2 b3
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero]
          rw [show stageIndex l₁ (1 + 0) = 2 by unfold stageIndex; (repeat' split) <;> omega]
          exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
        | succ i =>
          obtain ⟨-, b1, b2, b3⟩ := hnew₁ i
          obtain ⟨a1, a2, a3⟩ := hold (2 + 2 + i) (by omega) (by simp only; omega)
          simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ]
          rw [show stageIndex l₁ (1 + (i.val + 1)) = 2 + 2 + i.val by
            unfold stageIndex; (repeat' split) <;> omega]
          exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    | right i =>
      have hw : (twoLegStar k₁ k₂).weight (Fin.natAdd (1 + (l₁ + 1)) i) = k₂ i := by
        simp [twoLegStar, Graph.attachChain]
      rw [hw]
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.val_natAdd, Fin.val_zero]
        rw [show stageIndex l₁ (1 + (l₁ + 1) + 0) = 3 by
          unfold stageIndex; (repeat' split) <;> omega]
        exact hhead
      | succ i =>
        simp only [Fin.val_natAdd, Fin.val_succ]
        rw [show stageIndex l₁ (1 + (l₁ + 1) + (i.val + 1)) = 2 + l₁ + 2 + i.val by
          unfold stageIndex; (repeat' split) <;> omega]
        exact (hnew i).2
  · -- the image of the leaf
    have e₁ : Set.range (L₁ 1) = Set.range (TorusModel.baseLink 1) :=
      congrArg Set.range (funext fun t => hL₁ 1 (by omega) t)
    have e₂ : Set.range (L 1) = Set.range (L₁ 1) :=
      congrArg Set.range (funext fun t => hL 1 (by omega) t)
    rw [← TorusModel.image_leaf (α := (α : ℤ)) (β := (β : ℤ)) hab, ← hg₁, e₂, hg, e₁]

end Plumbing

end
