import Canon.Lemmas.Links.ToricCode.SpacetimeBoundary
import Canon.Published.ToricCode.MinimumWeightDecoder

/-!
# Projection of space-time chains and homology

A chain of links of the space-time lattice is projected to the lattice by adding up its time slices.
The boundary of the projection is the projection of the boundary, so a minimum-weight correction
removes the defects that are recorded in the final round.

For the toric code a cycle of the space-time lattice bounds a surface, made of spacelike plaquettes
in the time slices and of timelike plaquettes between them, exactly when its projection is a sum of
boundaries of faces of the square lattice on the torus.

## Main results

* `Published.ToricCode.linkBoundary_timeProjection`: the boundary of a projection.
* `Published.ToricCode.linkBoundary_of_isMinimumWeightCorrection`: corrections remove the defects.
* `Published.ToricCode.timeProjection_mem_boundaries_iff`: cycles that bound a surface.
-/

open CombinatorialMapB

namespace Published.ToricCode

section OneLattice

variable {Q : SourceTargetQuiver} [Fintype Q.I₀] [Fintype Q.I₁] [DecidableEq Q.I₀] {T : ℕ}

/-- The boundary of the projection of a chain is the projection of its boundary. -/
theorem linkBoundary_timeProjection (c : (spacetimeLattice Q T).I₁ → ZMod 2) (x : Q.I₀) :
    linkBoundary Q (timeProjection c) x = ∑ t, linkBoundary (spacetimeLattice Q T) c (x, t) := by
  have hc : c = errorHistory (fun t e => c (.inl e, t)) fun t x => c (.inr x, t) := by
    funext ⟨l, t⟩
    cases l <;> rfl
  have hp : timeProjection c = ∑ t, fun e => c (.inl e, t) := by
    funext e
    simp [timeProjection]
  rw [Finset.sum_congr rfl fun t _ => (congrArg (linkBoundary (spacetimeLattice Q T) · (x, t))
    hc).trans (linkBoundary_errorHistory_apply _ _ x t), Finset.sum_add_distrib,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := T)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, hp, map_sum,
    Finset.sum_apply, Finset.sum_add_distrib, add_zero, zero_add]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The detection events of a check add up to its value in the final round. -/
theorem sum_detectionEvents {V : Type*} (r : (Fin T → V → ZMod 2) × (V → ZMod 2)) (x : V) :
    ∑ t, detectionEvents r (x, t) = r.2 x := by
  simp only [detectionEvents, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := T)]
  simp

/-- A minimum-weight correction has the defects of the final round as its boundary. -/
theorem linkBoundary_of_isMinimumWeightCorrection {a b : ℝ}
    {r : (Fin T → Q.I₀ → ZMod 2) × (Q.I₀ → ZMod 2)} {x : Q.I₁ → ZMod 2}
    (h : IsMinimumWeightCorrection a b r x) : linkBoundary Q x = r.2 := by
  obtain ⟨c, hc, rfl⟩ := h
  ext v
  rw [linkBoundary_timeProjection, hc.boundary_eq, sum_detectionEvents]

end OneLattice

section Homology

variable {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [DecidableEq Q.I₁] {n : ℕ}

/-- The boundary of the timelike plaquette over a link is a cycle. -/
theorem linkBoundary_timelike [Fintype Q.I₀] [Fintype Q.I₁] (e : Q.I₁) (t : Fin n) :
    linkBoundary (spacetimeLattice Q (n + 1)) (Pi.single (.inl e, t.castSucc) 1 +
      Pi.single (.inl e, t.succ) 1 + (Pi.single (.inr (Q.s e), t.castSucc) 1 +
        Pi.single (.inr (Q.t e), t.castSucc) 1)) = 0 := by
  have h : ∀ l, linkBoundary (spacetimeLattice Q (n + 1)) (Pi.single l 1) =
      Pi.single ((spacetimeLattice Q (n + 1)).s l) 1 +
        Pi.single ((spacetimeLattice Q (n + 1)).t l) 1 := by
    intro l
    rw [linkBoundary, Fintype.linearCombination_apply_single, one_smul]
  rw [map_add, map_add, map_add, h, h, h, h]
  simp only [Sum.elim_inl, Sum.elim_inr, id, Fin.succ_castSucc]
  have h2 : ∀ a b c d : Q.I₀ × Fin (n + 2) → ZMod 2, a + b + (c + d) + (a + c + (b + d)) = 0 := by
    intro a b c d
    ext x
    simp only [Pi.add_apply, Pi.zero_apply]
    linear_combination (a x + b x + c x + d x) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  exact h2 _ _ _ _

variable {W V : Submodule (ZMod 2) ((spacetimeLattice Q (n + 1)).I₁ → ZMod 2)}

/-- Up to the boundaries of timelike plaquettes and vertical links, a horizontal link can be moved
to the slice `0`. -/
theorem single_add_single_mem
    (hW : ∀ (e : Q.I₁) (t : Fin n), Pi.single (.inl e, t.castSucc) 1 +
      Pi.single (.inl e, t.succ) 1 + (Pi.single (.inr (Q.s e), t.castSucc) 1 +
        Pi.single (.inr (Q.t e), t.castSucc) 1) ∈ W)
    (hV : ∀ c, (∀ e t, c (.inl e, t) = 0) → c ∈ V) (e : Q.I₁) (t : Fin (n + 1)) :
    Pi.single (.inl e, t) 1 + Pi.single (.inl e, 0) 1 ∈ W ⊔ V := by
  induction t using Fin.induction with
  | zero =>
    convert zero_mem (W ⊔ V) using 1
    exact funext fun x => CharTwo.add_self_eq_zero _
  | succ t ih =>
    have h2 : Pi.single (.inr (Q.s e), t.castSucc) 1 + Pi.single (.inr (Q.t e), t.castSucc) 1 ∈
        W ⊔ V := Submodule.mem_sup_right (hV _ fun e' t' => by simp)
    convert add_mem (add_mem ih (Submodule.mem_sup_left (hW e t))) h2 using 1
    ext x
    simp only [Pi.add_apply]
    grind [CharTwo.add_self_eq_zero]

/-- Up to the boundaries of timelike plaquettes and vertical links, a chain can be moved to the
slice `0`, where it becomes its projection. -/
theorem add_errorHistory_mem [Fintype Q.I₁]
    (hW : ∀ (e : Q.I₁) (t : Fin n), Pi.single (.inl e, t.castSucc) 1 +
      Pi.single (.inl e, t.succ) 1 + (Pi.single (.inr (Q.s e), t.castSucc) 1 +
        Pi.single (.inr (Q.t e), t.castSucc) 1) ∈ W)
    (hV : ∀ c, (∀ e t, c (.inl e, t) = 0) → c ∈ V) (c : (spacetimeLattice Q (n + 1)).I₁ → ZMod 2) :
    c + errorHistory (Pi.single 0 (timeProjection c)) 0 ∈ W ⊔ V := by
  have h : c + errorHistory (Pi.single 0 (timeProjection c)) 0 =
      ∑ e, ∑ t, c (.inl e, t) • (Pi.single (.inl e, t) 1 + Pi.single (.inl e, 0) 1) +
        errorHistory 0 fun t x => c (.inr x, t) := by
    ext ⟨l, t⟩
    cases l with
    | inl e =>
      by_cases ht : t = 0 <;>
        simp [errorHistory, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib, ite_and, ht,
          timeProjection]
    | inr x => simp [errorHistory]
  rw [h]
  exact add_mem (sum_mem fun e _ => sum_mem fun t _ => Submodule.smul_mem _ _
    (single_add_single_mem hW hV e t)) (Submodule.mem_sup_right (hV _ fun _ _ => rfl))

omit [DecidableEq Q.I₁] in
/-- A chain of vertical links without boundary is zero. -/
theorem eq_zero_of_vertical [Fintype Q.I₀] [Fintype Q.I₁]
    {c : (spacetimeLattice Q (n + 1)).I₁ → ZMod 2} (hc : ∀ e t, c (.inl e, t) = 0)
    (h : linkBoundary (spacetimeLattice Q (n + 1)) c = 0) : c = 0 := by
  have hc' : c = errorHistory 0 fun t x => c (.inr x, t) := by
    funext ⟨l, t⟩
    cases l with
    | inl e => exact hc e t
    | inr x => rfl
  have h1 : ∀ x t, c (.inr x, t) = 0 := by
    intro x t
    have h2 : ∀ t : Fin (n + 1), linkBoundary (spacetimeLattice Q (n + 1))
        (errorHistory 0 fun t x => c (.inr x, t)) (x, t.castSucc) = 0 := fun t => by
      rw [← hc', h]
      rfl
    induction t using Fin.induction with
    | zero =>
      have h3 := h2 0
      rw [linkBoundary_errorHistory_apply, Fin.snoc_castSucc] at h3
      simpa using h3
    | succ t ih =>
      have h3 := h2 t.succ
      rw [linkBoundary_errorHistory_apply, Fin.snoc_castSucc, ← Fin.succ_castSucc, Fin.cons_succ,
        ih] at h3
      simpa using h3
  funext ⟨l, t⟩
  cases l with
  | inl e => exact hc e t
  | inr x => exact h1 x t

end Homology

section Torus

variable (L : ℕ) [NeZero L] {n : ℕ}

/-- Errors in the slice `0` whose chain bounds on the lattice are a sum of boundaries of spacelike
plaquettes. -/
theorem errorHistory_single_mem
    {W : Submodule (ZMod 2) ((spacetimeLattice (torusLattice L) (n + 1)).I₁ → ZMod 2)}
    (hW : ∀ f, errorHistory (Q := torusLattice L) (Pi.single 0 ((squareTorus L).dual.star f)) 0 ∈ W)
    {P : ZMod L × ZMod L × Fin 2 → ZMod 2} (hP : P ∈ (squareTorus L).boundaries) :
    errorHistory (Q := torusLattice L) (Pi.single 0 P) 0 ∈ W := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨f, rfl⟩ := hP
    exact hW f
  | zero =>
    convert zero_mem W using 1
    funext ⟨l, t⟩
    cases l <;> simp [errorHistory]
  | add P P' _ _ h h' =>
    convert add_mem h h' using 1
    funext ⟨l, t⟩
    cases l <;> by_cases ht : t = 0 <;> simp [errorHistory, ht]
  | smul k P _ h =>
    convert Submodule.smul_mem _ k h using 1
    funext ⟨l, t⟩
    cases l <;> by_cases ht : t = 0 <;> simp [errorHistory, ht]

/-- A cycle of the space-time lattice of the toric code is the boundary of a surface exactly when
its projection to the lattice is a sum of boundaries of faces. The surface is made of timelike
plaquettes, over a link between two successive times, and of spacelike plaquettes, faces within a
time slice. -/
theorem timeProjection_mem_boundaries_iff
    {c : (spacetimeLattice (torusLattice L) (n + 1)).I₁ → ZMod 2}
    (hc : linkBoundary (spacetimeLattice (torusLattice L) (n + 1)) c = 0) :
    timeProjection c ∈ (squareTorus L).boundaries ↔
      c ∈ Submodule.span (ZMod 2) ({d | ∃ (e : (torusLattice L).I₁) (t : Fin n),
          d = Pi.single (.inl e, t.castSucc) 1 + Pi.single (.inl e, t.succ) 1 +
            (Pi.single (.inr ((torusLattice L).s e), t.castSucc) 1 +
              Pi.single (.inr ((torusLattice L).t e), t.castSucc) 1)} ∪
        {d | ∃ f t, d = errorHistory (Pi.single t ((squareTorus L).dual.star f)) 0}) := by
  constructor
  · intro h
    let S : Set ((spacetimeLattice (torusLattice L) (n + 1)).I₁ → ZMod 2) :=
      {d | ∃ (e : (torusLattice L).I₁) (t : Fin n),
        d = Pi.single (.inl e, t.castSucc) 1 + Pi.single (.inl e, t.succ) 1 +
          (Pi.single (.inr ((torusLattice L).s e), t.castSucc) 1 +
            Pi.single (.inr ((torusLattice L).t e), t.castSucc) 1)}
    obtain ⟨w, hw, v, hv, h1⟩ := Submodule.mem_sup.1 (add_errorHistory_mem (Q := torusLattice L)
      (W := Submodule.span (ZMod 2) S)
      (V := LinearMap.ker (LinearMap.funLeft (ZMod 2) (ZMod 2)
        fun p : (ZMod L × ZMod L × Fin 2) × Fin (n + 1) => (.inl p.1, p.2)))
      (fun e t => Submodule.subset_span ⟨e, t, rfl⟩) (fun c hc => funext fun p => hc p.1 p.2) c)
    have hw0 : linkBoundary (spacetimeLattice (torusLattice L) (n + 1)) w = 0 := by
      have h2 : Submodule.span (ZMod 2) S ≤
          LinearMap.ker (linkBoundary (spacetimeLattice (torusLattice L) (n + 1))) := by
        rw [Submodule.span_le]
        rintro _ ⟨e, t, rfl⟩
        exact linkBoundary_timelike e t
      exact h2 hw
    have hP : linkBoundary (torusLattice L) (timeProjection c) = 0 := by
      ext x
      rw [linkBoundary_timeProjection (Q := torusLattice L), hc]
      simp
    have h2 : linkBoundary (spacetimeLattice (torusLattice L) (n + 1))
        (errorHistory (Pi.single 0 (timeProjection c)) 0) = 0 := by
      ext ⟨x, t⟩
      rw [linkBoundary_errorHistory_apply (Q := torusLattice L), ← sum_castSucc_eq, ← sum_succ_eq]
      have h3 : ∀ k, linkBoundary (torusLattice L)
          ((Pi.single 0 (timeProjection c) : Fin (n + 1) → _) k) = 0 := fun k => by
        by_cases hk : k = 0 <;> simp [hk, hP]
      simp [h3]
    have h3 : v = 0 := eq_zero_of_vertical (fun e t => congrFun hv (e, t)) (by
      have := congrArg (linkBoundary (spacetimeLattice (torusLattice L) (n + 1))) h1
      rwa [map_add, map_add, hw0, hc, h2, zero_add, add_zero] at this)
    rw [h3, add_zero] at h1
    have h4 : c = w + errorHistory (Pi.single 0 (timeProjection c)) 0 := by
      rw [h1, add_assoc]
      exact (add_eq_left.2 (funext fun x => CharTwo.add_self_eq_zero _)).symm
    rw [h4, Submodule.span_union]
    refine add_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right
      (errorHistory_single_mem L (fun f => ?_) h))
    exact Submodule.subset_span ⟨f, 0, rfl⟩
  · intro h
    clear hc
    induction h using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨e, t, rfl⟩ | ⟨f, t, rfl⟩ := hd
      · convert zero_mem (squareTorus L).boundaries using 1
        funext e'
        by_cases he : e' = e <;>
          simp [timeProjection, Pi.single_apply, Finset.sum_add_distrib, he,
            CharTwo.add_self_eq_zero]
      · have h1 : timeProjection (errorHistory (Q := torusLattice L)
            (Pi.single t ((squareTorus L).dual.star f)) 0) = (squareTorus L).dual.star f := by
          funext e'
          simp only [timeProjection, errorHistory, Sum.elim_inl]
          rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp), Pi.single_eq_same]
        rw [h1]
        exact Submodule.subset_span ⟨f, rfl⟩
    | zero =>
      convert zero_mem (squareTorus L).boundaries using 1
      exact funext fun e => Finset.sum_const_zero
    | add d d' _ _ h h' =>
      convert add_mem h h' using 1
      exact funext fun e => Finset.sum_add_distrib
    | smul k d _ h =>
      convert Submodule.smul_mem _ k h using 1
      exact funext fun e => (Finset.mul_sum _ _ _).symm

end Torus

end Published.ToricCode
