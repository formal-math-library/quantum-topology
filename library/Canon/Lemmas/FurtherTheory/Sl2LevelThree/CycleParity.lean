/-
The parities of the framings of a closed braid.
-/
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.WellFounded
import Mathlib.Tactic.LinearCombination

/-!
# The writhe of a component and the number of its strands

The writhe of a component of a closed braid in the blackboard framing has the parity opposite to
the number of its strands (`FurtherTheory.Sl2LevelThree.even_linkingMatrix_self_add_card`): its
crossings with itself give a product of transpositions equal to the cycle of the component.
-/

namespace FurtherTheory.Sl2LevelThree

open Equiv ReshetikhinTuraev

variable {n : ℕ}

/-- A permutation that follows the strands of a set, keeping their order in the slots, has the
sign of the number of the crossings among them. -/
theorem exists_perm_strictMonoOn (S : Finset (Fin n)) (w : List (Fin (n - 1) × Bool))
    (p q : Perm (Fin n)) (hq : ∀ a ∉ S, q a = a) (hmono : StrictMonoOn (fun a => p⁻¹ (q a)) S) :
    ∃ (q' : Perm (Fin n)) (m : ℤ), (∀ a ∉ S, q' a = a) ∧
      StrictMonoOn (fun a => (p * (Braid.strandPerm w)⁻¹)⁻¹ (q' a)) S ∧
      Perm.sign q' = Perm.sign q * (-1) ^ m ∧
      (∑ a, ∑ b, (if a ∈ S then 1 else 0) * (if b ∈ S then 1 else 0) * crossingAux w p a b) =
        2 * m := by
  induction w generalizing p q with
  | nil =>
    refine ⟨q, 0, hq, ?_, by simp, by simp [crossingAux]⟩
    simpa [Braid.strandPerm_nil] using hmono
  | cons l w ih =>
    set σ := Braid.BraidGroup.adjSwap n l.1 with hσ
    set i₀ : Fin n := ⟨l.1.val, by omega⟩ with hi
    set i₁ : Fin n := ⟨l.1.val + 1, by omega⟩ with hi'
    have hσswap : σ = Equiv.swap i₀ i₁ := rfl
    have hperm : p * (Braid.strandPerm (l :: w))⁻¹ = p * σ * (Braid.strandPerm w)⁻¹ := by
      rw [Braid.strandPerm_cons, mul_inv_rev, mul_assoc, hσ, Braid.BraidGroup.adjSwap, swap_inv]
    rw [hperm, sum_crossingAux_cons]
    by_cases hS : p i₀ ∈ S ∧ p i₁ ∈ S
    · have hmono' : StrictMonoOn
          (fun a => (p * σ)⁻¹ ((Equiv.swap (p i₀) (p i₁) * q : Perm (Fin n)) a)) S := by
        have he : ∀ a, (p * σ)⁻¹ ((Equiv.swap (p i₀) (p i₁) * q : Perm (Fin n)) a) = p⁻¹ (q a) := by
          intro a
          simp [hσswap, mul_inv_rev, Equiv.swap_apply_apply]
        simpa only [he] using hmono
      have hq' : ∀ a ∉ S, (Equiv.swap (p i₀) (p i₁) * q) a = a := fun a ha => by
        rw [Perm.mul_apply, hq a ha]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hS.1)) fun h => ha (h ▸ hS.2)
      obtain ⟨q', m, h1, h2, h3, h4⟩ := ih _ _ hq' hmono'
      refine ⟨q', (if l.2 then 1 else -1) + m, h1, h2, ?_, ?_⟩
      · rw [h3, map_mul, Perm.sign_swap (p.injective.ne (by simp [hi, hi', Fin.ext_iff])),
          zpow_add]
        cases l.2 <;> simp [mul_comm]
      · rw [h4]
        simp only [← hi, ← hi', hS, if_true]
        ring
    · have hmono' : StrictMonoOn (fun a => (p * σ)⁻¹ (q a)) S := by
        intro a ha b hb hab
        have h := hmono ha hb hab
        have hmem : ∀ c ∈ S, q c ∈ S := fun c hc => by
          by_contra h'
          exact h' (by rwa [q.injective (hq _ h')])
        have hne : ¬ (p⁻¹ (q a) = i₀ ∧ p⁻¹ (q b) = i₁) := fun hh => hS
          ⟨by rw [← hh.1]; simpa using hmem a ha, by rw [← hh.2]; simpa using hmem b hb⟩
        have hswap : ∀ u v : Fin n, u < v → ¬ (u = i₀ ∧ v = i₁) → σ u < σ v :=
            fun u v huv huv' => by
          simp only [Fin.lt_def, Fin.ext_iff, hi, hi'] at huv huv' ⊢
          rw [hσswap]
          simp only [Equiv.swap_apply_def, Fin.ext_iff, hi, hi', apply_ite Fin.val]
          split_ifs <;> omega
        simpa [mul_inv_rev, hσswap] using hswap _ _ h hne
      obtain ⟨q', m, h1, h2, h3, h4⟩ := ih _ _ hq hmono'
      refine ⟨q', m, h1, h2, h3, ?_⟩
      rw [h4]
      rcases not_and_or.1 hS with h0 | h0 <;> simp [← hi, ← hi', h0]

/-- **The parity of the framing of a component.**  The writhe of a component of a closed braid
plus the number of its strands is odd. -/
theorem even_linkingMatrix_self_add_card (w : List (Fin (n - 1) × Bool)) (c : Component w) :
    Even (linkingMatrix w c c + (Finset.univ.filter fun a => Component.mk w a = c).card + 1) := by
  classical
  obtain ⟨x, rfl⟩ := Component.mk_surjective w c
  set π := Braid.strandPerm w with hπ
  set S := Finset.univ.filter fun a => Component.mk w a = Component.mk w x with hSdef
  have hmemS : ∀ a, a ∈ S ↔ π.SameCycle x a := fun a => by
    rw [hSdef, Finset.mem_filter]
    exact ⟨fun h => ((Component.mk_eq_mk_iff w a x).1 h.2).symm,
      fun h => ⟨Finset.mem_univ a, (Component.mk_eq_mk_iff w a x).2 h.symm⟩⟩
  obtain ⟨q, m, h1, h2, h3, h4⟩ := exists_perm_strictMonoOn S w 1 1 (fun a _ => rfl)
    (fun a _ b _ h => by simpa using h)
  rw [one_mul, inv_inv, ← hπ] at h2
  have hmap : ∀ a : {a // a ∈ S}, π (q a) ∈ S := fun a => by
    have hqa : q a ∈ S := by
      by_contra h'
      exact h' (by rw [q.injective (h1 _ h')]; exact a.2)
    rw [hmemS] at hqa ⊢
    exact hqa.apply_right
  let f : {a // a ∈ S} → {a // a ∈ S} := fun a => ⟨π (q a), hmap a⟩
  have hf : StrictMono f := fun a b h => h2 a.2 b.2 h
  have hfid : ∀ a, f a = a := fun a => le_antisymm (hf.le_id a) (hf.id_le a)
  have hcyc : q⁻¹ = π.cycleOf x := by
    refine inv_eq_of_mul_eq_one_left (Equiv.ext fun a => ?_)
    rw [Perm.mul_apply, Perm.one_apply, Perm.cycleOf_apply]
    by_cases ha : a ∈ S
    · rw [if_pos ((hmemS _).1 (show q a ∈ S by
        by_contra h'
        exact h' (by rw [q.injective (h1 _ h')]; exact ha)))]
      exact congrArg Subtype.val (hfid ⟨a, ha⟩)
    · rw [h1 a ha, if_neg fun h => ha ((hmemS a).2 h)]
  have hsign : Perm.sign (π.cycleOf x) = (-1 : ℤˣ) ^ ((S.card : ℤ) + 1) := by
    by_cases hx : π x = x
    · have hcard : S = {x} := by
        ext a
        rw [hmemS, Finset.mem_singleton]
        exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h ▸ Perm.SameCycle.refl _ _⟩
      rw [(Perm.cycleOf_eq_one_iff π).2 hx, map_one, hcard, Finset.card_singleton]
      norm_num
    · have hsupp : (π.cycleOf x).support = S := by
        ext a
        rw [Perm.mem_support_cycleOf_iff' hx, hmemS]
      rw [(Perm.isCycle_cycleOf π hx).sign, hsupp, zpow_add, zpow_natCast]
      simp
  rw [← hcyc, map_inv, h3, map_one, one_mul] at hsign
  have hB : linkingMatrix w (Component.mk w x) (Component.mk w x) = m := by
    have h := two_mul_linkingMatrix w (Component.mk w x) (Component.mk w x)
    have h5 : (∑ a, ∑ b, if Component.mk w a = Component.mk w x ∧ Component.mk w b =
        Component.mk w x then crossing w a b else 0) = 2 * m := by
      rw [← h4]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, crossing, ite_and, ite_mul,
        one_mul, zero_mul]
    omega
  rw [hB, ← zpow_neg] at *
  rcases Int.even_or_odd (-m) with he | he <;>
    rcases Int.even_or_odd ((S.card : ℤ) + 1) with he' | he'
  · rw [Int.even_iff] at he he' ⊢
    omega
  · rw [he.neg_one_zpow, he'.neg_one_zpow] at hsign
    exact absurd hsign (by decide)
  · rw [he.neg_one_zpow, he'.neg_one_zpow] at hsign
    exact absurd hsign (by decide)
  · rw [Int.odd_iff] at he he'
    rw [Int.even_iff]
    omega

end FurtherTheory.Sl2LevelThree
