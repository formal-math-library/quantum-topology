/-
The components of a closed braid as labels of its strands.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Lescop.ClosureStates

/-!
# The components of a closed braid as labels of the strands

Each strand at the top of a braid word lies on one component of the closure diagram, two strands
on one component exactly when the permutation of the word joins them.  Variables on the components
thus give colours of the strands that come back below the word, and a colouring of the darts.

* `Lescop.coloursAfter_eq`: the colours below a word.
* `Lescop.exists_componentLabel`: the labels, with the colouring of the darts.
-/

namespace Lescop

open Braid Diagram

variable {n : ℕ} {R : Type*} [CommRing R] {w : List (Fin (n + 1 - 1) × Bool)}

/-- The colours below a word are those of the strands that come down. -/
theorem coloursAfter_eq : ∀ (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    (q : Fin (n + 1)), coloursAfter w T q = T ((strandPerm w)⁻¹ q)
  | [], _, _ => rfl
  | a :: w, T, q => by
    rw [coloursAfter, coloursAfter_eq w, strandPerm_cons, mul_inv_rev, Equiv.Perm.mul_apply]
    rfl

/-- A strand at a position without crossings comes back to it. -/
theorem strandPerm_of_not_touches : ∀ (w : List (Fin (n + 1 - 1) × Bool)) (q : Fin (n + 1)),
    (∀ a ∈ w, q.val ≠ a.1.val ∧ q.val ≠ a.1.val + 1) → strandPerm w q = q
  | [], _, _ => rfl
  | a :: w, q, h => by
    obtain ⟨h1, h2⟩ := h a (List.mem_cons_self ..)
    rw [strandPerm_cons, Equiv.Perm.mul_apply, BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne
      (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e))]
    exact strandPerm_of_not_touches w q fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- A point of the top of the flow reaches the levels along the strands. -/
theorem closureFlow_pow_top (hw : 0 < w.length) {k : ℕ} (hk : k ≤ w.length) (p : Fin (n + 1)) :
    (closureFlow w ^ k) (⟨0, hw⟩, (strandPerm (w.take k))⁻¹ p) =
      ((finRotate w.length ^ k) ⟨0, hw⟩, p) := by
  have h : (strandPerm (w.take k))⁻¹ =
      BraidGroup.toPerm (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk (w.take k))) := by
    rw [strandPerm_eq_toPerm_inv, inv_inv]
  rw [h]
  exact closureFlow_pow_take w hw k hk p

/-- Once around, the flow moves the strands by the permutation of the word. -/
theorem closureFlow_pow_length (hw : 0 < w.length) (p : Fin (n + 1)) :
    ∀ r : ℕ, (closureFlow w ^ (w.length * r)) (⟨0, hw⟩, p) =
      (⟨0, hw⟩, (strandPerm w ^ r) p)
  | 0 => rfl
  | r + 1 => by
    have h := closureFlow_pow_top hw le_rfl (strandPerm w ((strandPerm w ^ r) p))
    rw [List.take_length, Equiv.Perm.inv_eq_iff_eq.2 rfl, finRotate_pow_self] at h
    rw [Nat.mul_succ, Nat.add_comm (w.length * r), pow_add, Equiv.Perm.mul_apply,
      closureFlow_pow_length hw p r, h,
      pow_succ', Equiv.Perm.mul_apply]

/-- The levels of the flow move on by one each step. -/
theorem closureFlow_pow_fst (x : Fin w.length × Fin (n + 1)) :
    ∀ i : ℕ, ((closureFlow w ^ i) x).1 = (finRotate w.length ^ i) x.1
  | 0 => rfl
  | i + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, closureFlow_apply, pow_succ', Equiv.Perm.mul_apply,
      closureFlow_pow_fst x i]

/-- The flow joins two strands at the top exactly when the permutation of the word does. -/
theorem sameCycle_closureFlow_top_iff (hw : 0 < w.length) (p q : Fin (n + 1)) :
    (closureFlow w).SameCycle (⟨0, hw⟩, p) (⟨0, hw⟩, q) ↔ (strandPerm w).SameCycle p q := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    have h0 := closureFlow_pow_fst (⟨0, hw⟩, p) i
    rw [hi] at h0
    have hv := congrArg Fin.val h0
    rw [val_finRotate_pow, zero_add] at hv
    obtain ⟨r, rfl⟩ : w.length ∣ i := Nat.dvd_of_mod_eq_zero hv.symm
    rw [closureFlow_pow_length hw p r] at hi
    exact sameCycle_of_pow_eq (Prod.mk.inj hi).2
  · intro h
    obtain ⟨r, rfl⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_pow_eq (closureFlow_pow_length hw p r)

/-- Two darts lie on one component exactly when their points lie on one orbit of the flow. -/
theorem componentOf_eq_iff_dartPoint (d d' : Fin w.length × ZMod 4) :
    (closureDiagram w).componentOf d = (closureDiagram w).componentOf d' ↔
      (closureFlow w).SameCycle (dartPoint w d) (dartPoint w d') := by
  rw [← strandSetoid_iff_sameCycle w d d']
  exact Sum.inl_injective.eq_iff.trans Quotient.eq

/-- **The strands at the top are labelled by the components.** -/
theorem exists_componentLabel (w : List (Fin (n + 1 - 1) × Bool)) :
    ∃ lab : Fin (n + 1) → (closureDiagram w).Component, Function.Surjective lab ∧
      (∀ p q, lab p = lab q ↔ (strandPerm w).SameCycle p q) ∧
      ∀ X : (closureDiagram w).Component → Rˣ, coloursAfter w (X ∘ lab) = X ∘ lab ∧
        IsColouring w (X ∘ lab) fun d => X ((closureDiagram w).componentOf d) := by
  classical
  have hcard : Fintype.card {q : Fin (n + 1) // ¬∃ j, Touches w q.val j} =
      (closureDiagram w).loops := by
    rw [loops_closureDiagram_eq_natCard, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun q => not_exists)
  let e : {q : Fin (n + 1) // ¬∃ j, Touches w q.val j} ≃ Fin (closureDiagram w).loops :=
    Fintype.equivFinOfCardEq hcard
  let lab : Fin (n + 1) → (closureDiagram w).Component := fun q =>
    if h : ∃ j, Touches w q.val j then
      (closureDiagram w).componentOf
        (exists_sameCycle_dartPoint ⟨0, h.choose.pos⟩ h.choose_spec).choose
    else (closureDiagram w).loopComponent (e ⟨q, h⟩)
  have hfix : ∀ q : Fin (n + 1), (¬∃ j, Touches w q.val j) → strandPerm w q = q := fun q hq =>
    strandPerm_of_not_touches w q
      ((forall_not_touches_iff w q.val).1 (not_exists.1 hq))
  -- the label of a touched strand
  have hlab : ∀ (hw : 0 < w.length) (q : Fin (n + 1)) (d : Fin w.length × ZMod 4),
      (closureFlow w).SameCycle (⟨0, hw⟩, q) (dartPoint w d) →
        lab q = (closureDiagram w).componentOf d := by
    intro hw q d hd
    have h : ∃ j, Touches w q.val j := by
      by_contra hne
      exact not_sameCycle_dartPoint _ (not_exists.1 hne) d hd
    simp only [lab, dif_pos h]
    exact (componentOf_eq_iff_dartPoint _ _).2
      ((exists_sameCycle_dartPoint ⟨0, h.choose.pos⟩ h.choose_spec).choose_spec.symm.trans hd)
  have hdart : ∀ (j : Fin w.length) (q : Fin (n + 1)) (d : Fin w.length × ZMod 4),
      dartPoint w d = (j, q) →
        lab ((strandPerm (w.take j.val))⁻¹ q) = (closureDiagram w).componentOf d := by
    intro j q d hd
    refine hlab j.pos _ d ?_
    rw [hd]
    exact sameCycle_of_pow_eq
      ((closureFlow_pow_top j.pos j.isLt.le q).trans (by rw [finRotate_pow_zero j.val j.isLt]))
  have hiff : ∀ p q, lab p = lab q ↔ (strandPerm w).SameCycle p q := by
    intro p q
    have huntouched : ∀ p q : Fin (n + 1), (¬∃ j, Touches w p.val j) →
        (lab p = lab q ↔ (strandPerm w).SameCycle p q) := by
      intro p q hp
      have hpq : (strandPerm w).SameCycle p q ↔ p = q :=
        ⟨fun h => h.eq_of_left (hfix p hp), fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩
      rw [hpq]
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      by_cases hq : ∃ j, Touches w q.val j
      · simp only [lab, dif_neg hp, dif_pos hq] at h
        exact absurd h.symm ((closureDiagram w).componentOf_ne_loopComponent _ _)
      · simp only [lab, dif_neg hp, dif_neg hq] at h
        exact congrArg Subtype.val (e.injective ((closureDiagram w).loopComponent_injective h))
    by_cases hp : ∃ j, Touches w p.val j
    swap
    · exact huntouched p q hp
    by_cases hq : ∃ j, Touches w q.val j
    swap
    · rw [eq_comm, Equiv.Perm.sameCycle_comm]
      exact huntouched q p hq
    obtain ⟨j, hj⟩ := hp
    obtain ⟨k, hk⟩ := hq
    obtain ⟨d, hd⟩ := exists_sameCycle_dartPoint ⟨0, j.pos⟩ hj
    obtain ⟨d', hd'⟩ := exists_sameCycle_dartPoint ⟨0, j.pos⟩ hk
    rw [hlab _ p d hd, hlab _ q d' hd', componentOf_eq_iff_dartPoint,
      ← sameCycle_closureFlow_top_iff j.pos]
    exact ⟨fun h => (hd.trans h).trans hd'.symm, fun h => (hd.symm.trans h).trans hd'⟩
  refine ⟨lab, ?_, hiff, fun X => ⟨?_, fun j => ?_⟩⟩
  · intro a
    rcases a with d | k
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep d
      exact ⟨_, hdart _ _ d rfl⟩
    · refine ⟨(e.symm k).1, ?_⟩
      simp only [lab, dif_neg (e.symm k).2, Subtype.coe_eta, Equiv.apply_symm_apply]
      rfl
  · funext q
    rw [coloursAfter_eq]
    exact congrArg X ((hiff _ _).2
      (sameCycle_of_pow_eq (i := 1) (by rw [pow_one]; exact (strandPerm w).apply_symm_apply q)))
  · have hlo : dartPoint w (j, 2) = (j, Burau.lo (w.get j).1) :=
      Prod.ext rfl (Fin.ext rfl)
    have hhi : dartPoint w (j, 1) = (j, Burau.hi (w.get j).1) :=
      Prod.ext rfl (Fin.ext rfl)
    rw [coloursAfter_eq, coloursAfter_eq]
    refine ⟨congrArg X (hdart j _ _ hlo).symm, congrArg X (hdart j _ _ hhi).symm, ?_, ?_⟩
    · exact congrArg X ((closureDiagram w).componentOf_opp (j, 2))
    · exact congrArg X ((closureDiagram w).componentOf_opp (j, 1))

end Lescop
