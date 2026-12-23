/-
Integral cocycles of a lattice.
-/
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreLink
import Canon.Lemmas.FurtherTheorems.WalkerWang.EdgeChains
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeChain

/-!
# Cocycles of a lattice

An integral function of the directed edges of a lattice vanishes on the boundary of each two-cell if
and only if, on the flags of each two-cell, it is the change of another function along the edges.

## Main definitions

* `FurtherNotions.BoundaryStrings.edgeStep`: the value of a function of the directed edges at one step
  of a curve.

## Main results

* `FurtherNotions.BoundaryStrings.sum_mul_edgeChain_eq`: the value on a curve is a sum over its steps.
* `FurtherNotions.BoundaryStrings.forall_sum_loop_eq_zero_iff`: the functions that vanish on the
  boundary of each two-cell.
-/

namespace FurtherNotions.BoundaryStrings

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] {Γ : CombinatorialMapB D V E F} (w : D → ℤ)

section Step

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The value of a function of the directed edges at one step of a curve: its change from the edge
backwards to the edge forwards, and zero for a step round a corner. -/
def edgeStep (x : Γ.SidePoint mid corner) : ℤ :=
  if x.2.1 then 0 else w x.1 - w (Γ.flip x.1)

/-- A step in the other direction has the opposite value. -/
theorem edgeStep_joinPoint : ∀ x : Γ.SidePoint mid corner,
    edgeStep w (joinPoint x) = -edgeStep w x
  | ⟨_, true, _, _⟩ => rfl
  | ⟨d, false, _, _⟩ => by
    change w (Γ.flip d) - w (Γ.flip (Γ.flip d)) = -(w d - w (Γ.flip d))
    rw [Γ.flip_flip, neg_sub]

/-- The value of a function of the directed edges on a curve is the sum of its values at the steps
of the curve. -/
theorem sum_mul_edgeChain_eq [DecidableEq D] (l : List (Γ.SidePoint mid corner)) :
    ∑ d, w d * edgeChain l d = (l.map (edgeStep w)).sum := by
  have h := FurtherTheorems.WalkerWang.sum_mul_edgeChain (m := fun d => w d - w (Γ.flip d))
    (fun d => by rw [Γ.flip_flip, neg_sub]) l
  have h' : ∑ d, w (Γ.flip d) * edgeChain l d = -∑ d, w d * edgeChain l d := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Γ.flip]
    exact Finset.sum_congr rfl fun d _ => by rw [Γ.flip_flip, edgeChain_flip, mul_neg]
  simp only [sub_mul, Finset.sum_sub_distrib, h', sub_neg_eq_add, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

end Step

variable {w} [DecidableEq D] {P : Type*} {L : PlaquetteCurves Γ P}

/-- A function that vanishes on the boundary of each two-cell is, at each step of a curve, the
change of a function of the points that is constant along chords. -/
theorem exists_potential (h : ∀ p, ((L.loop p).map (edgeStep w)).sum = 0) :
    ∃ β : Γ.SidePoint L.mid L.corner → ℤ, (∀ x, β (L.chord x) = β x) ∧
      ∀ x, β (joinPoint x) = β x + edgeStep w x := by
  have hpos : ∀ p, 0 < minimalPeriod L.next (L.start p) := fun p =>
    minimalPeriod_pos_of_mem_periodicPts
      (L.isCurveFamily.next_injective.mem_periodicPts (L.start p))
  -- the sum along a curve from its start depends on the end only
  let s : P → ℕ → ℤ := fun p n => ∑ j ∈ Finset.range n, edgeStep w (L.next^[j + 1] (L.start p))
  have hs : ∀ p n m, L.next^[n] (L.start p) = L.next^[m] (L.start p) → s p n = s p m := by
    intro p n m hnm
    have h0 : s p (minimalPeriod L.next (L.start p)) = 0 := by
      have h := h p
      rw [PlaquetteCurves.loop, ← List.range_map_iterate, List.map_map] at h
      change ∑ j ∈ Finset.range _, _ = 0 at h
      rw [← add_left_inj (edgeStep w (L.start p)), zero_add]
      refine (Finset.sum_range_succ' (fun j => edgeStep w (L.next^[j] (L.start p))) _).symm.trans ?_
      rw [Finset.sum_range_succ, iterate_minimalPeriod]
      exact (congrArg (· + _) h).trans (zero_add _)
    have hper : Periodic (s p) (minimalPeriod L.next (L.start p)) := fun k => by
      change ∑ j ∈ Finset.range (k + _), _ = _
      rw [add_comm k, Finset.sum_range_add]
      refine (congrArg (· + _) h0).trans ((zero_add _).trans (Finset.sum_congr rfl fun j _ => ?_))
      rw [add_assoc, add_comm, iterate_add_apply, iterate_minimalPeriod]
    rw [← hper.map_mod_nat, ← hper.map_mod_nat m]
    refine congrArg (s p) ((iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ (hpos p))
      (Nat.mod_lt _ (hpos p))).1 ?_)
    rw [iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq, hnm]
  have hcover : ∀ x, ∃ p n, L.next^[n] (L.start p) = x ∨ L.next^[n] (L.start p) = L.chord x :=
    fun x => (L.cover x).exists
  choose p n hn using hcover
  have key : ∀ x q m, L.next^[m] (L.start q) = x ∨ L.next^[m] (L.start q) = L.chord x →
      s (p x) (n x) = s q m := fun x q m hm => by
    obtain rfl := (L.cover x).unique ⟨n x, hn x⟩ ⟨m, hm⟩
    refine hs _ _ _ ?_
    rcases hn x with h | h <;> rcases hm with h' | h'
    · exact h.trans h'.symm
    · exact absurd ⟨m, h'⟩ (L.isCurveFamily.not_entersAt_chord ⟨n x, h⟩)
    · exact absurd ⟨n x, h⟩ (L.isCurveFamily.not_entersAt_chord ⟨m, h'⟩)
    · exact h.trans h'.symm
  refine ⟨fun x => -s (p x) (n x), fun x => congrArg Neg.neg
    (key (L.chord x) (p x) (n x) (by rw [L.chord_chord]; exact (hn x).symm)), fun x => ?_⟩
  dsimp only
  rcases hn x with h | h
  · obtain ⟨k, hk⟩ : ∃ k, L.next^[k + 1] (L.start (p x)) = x :=
      ⟨n x + (minimalPeriod L.next (L.start (p x)) - 1), by
        rw [add_assoc, Nat.sub_add_cancel (hpos _), iterate_add_apply, iterate_minimalPeriod, h]⟩
    rw [key x _ _ (Or.inl hk), key (joinPoint x) (p x) k (Or.inr ?_)]
    · change _ = -(∑ j ∈ Finset.range (k + 1), _) + _
      rw [Finset.sum_range_succ, hk]
      ring
    · nth_rw 2 [← hk]
      rw [iterate_succ_apply', PlaquetteCurves.next, joinPoint_joinPoint, L.chord_chord]
  · have hk : L.next^[n x + 1] (L.start (p x)) = joinPoint x := by
      rw [iterate_succ_apply', h, PlaquetteCurves.next, L.chord_chord]
    rw [key (joinPoint x) _ _ (Or.inl hk)]
    change -(∑ j ∈ Finset.range (n x + 1), _) = _
    rw [Finset.sum_range_succ, hk, edgeStep_joinPoint]
    ring

/-- A function of the directed edges vanishes on the boundary of a two-cell if it is the change of a
function of the flags along the edges that does not change at the vertices. -/
theorem sum_loop_eq_zero {b : L.Flag → ℤ} (h0 : ∀ f, b (L.change 0 f) = b f + edgeStep w f.1.1)
    (h1 : ∀ f, b (L.change 1 f) = b f) (p : P) : ((L.loop p).map (edgeStep w)).sum = 0 := by
  classical
  have hT : ∀ i ∈ ({0, 1} : Set (Fin 4)), ∀ f : L.Flag,
      EntersAt L.chord joinPoint L.start p (L.change i f).1.1 ↔
        EntersAt L.chord joinPoint L.start p (L.chord f.1.1) := by
    rintro i (rfl | rfl) f
    · rw [show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq]
      exact L.isCurveFamily.entersAt_join_iff p _
    · obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
      rw [show L.change 1 = L.otherEdge from rfl, L.otherEdge_eq f hk hend]
      change EntersAt L.chord joinPoint L.start p (L.chord (L.next^[k] f.1.1)) ↔ _
      clear hk hend
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', PlaquetteCurves.next, entersAt_chord_join_iff, ih]
  have hsum : ∀ i ∈ ({0, 1} : Set (Fin 4)),
      ∑ f : L.Flag with EntersAt L.chord joinPoint L.start p f.1.1, b (L.change i f) =
        ∑ f : L.Flag with EntersAt L.chord joinPoint L.start p (L.chord f.1.1), b f := fun i hi =>
    Finset.sum_equiv (L.involutive_change i).toPerm (fun f => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hT i hi, Function.Involutive.coe_toPerm, L.involutive_change i f]) fun f _ => rfl
  have key : ∑ f : L.Flag with EntersAt L.chord joinPoint L.start p f.1.1,
      edgeStep w f.1.1 = 0 := by
    have h : ∀ f : L.Flag, edgeStep w f.1.1 = b (L.change 0 f) - b (L.change 1 f) := fun f => by
      rw [h0, h1, add_sub_cancel_left]
    simp only [h, Finset.sum_sub_distrib]
    rw [hsum 0 (by simp), hsum 1 (by simp), sub_self]
  rw [Finset.sum_filter, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool] at key
  rw [← Finset.smul_sum, smul_eq_zero_iff_right two_ne_zero] at key
  rw [← L.sum_filter_entersAt, Finset.sum_filter,
    ← Finset.sum_filter_of_ne (p := fun x : Γ.SidePoint L.mid L.corner => x.2.1 = false),
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  · exact key
  · intro x _ hx
    by_contra h
    simp [edgeStep, h] at hx

/-- **Cocycles.** A function of the directed edges vanishes on the boundary of each two-cell if and
only if it is the change along the edges of a function of the flags that depends only on vertex and
two-cell. -/
theorem forall_sum_loop_eq_zero_iff : (∀ p, ∑ d, w d * edgeChain (L.loop p) d = 0) ↔
    ∃ b : L.Flag → ℤ, (∀ f, b (L.change 0 f) = b f + edgeStep w f.1.1) ∧
      (∀ f, b (L.change 1 f) = b f) ∧ ∀ f, b (L.change 3 f) = b f := by
  simp only [sum_mul_edgeChain_eq]
  refine ⟨fun h => ?_, fun ⟨b, h0, h1, _⟩ => sum_loop_eq_zero h0 h1⟩
  obtain ⟨β, hchord, hjoin⟩ := exists_potential h
  refine ⟨fun f => β f.1.1, fun f => ?_, fun f => ?_, fun _ => rfl⟩
  · rw [show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq]
    exact hjoin _
  · obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
    dsimp only
    rw [show L.change 1 = L.otherEdge from rfl, L.otherEdge_eq f hk hend, hchord]
    clear hend
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' := hk k (Nat.lt_succ_self k)
      rw [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at hk'
      rw [← ih fun j hj => hk j (hj.trans (Nat.lt_succ_self k)), iterate_succ_apply',
        PlaquetteCurves.next, hjoin, hchord, edgeStep, if_pos hk', add_zero]

end FurtherNotions.BoundaryStrings
