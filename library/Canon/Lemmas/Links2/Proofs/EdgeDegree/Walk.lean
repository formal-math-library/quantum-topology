import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpineRegions
import Canon.Lemmas.Links2.EdgeDegree

/-!
# Walks around the edges of a gluing in two versions

`TetrahedralGluing.edgeStep` walks around an edge of a gluing of tetrahedra as
`Published2.EdgeDegree.next` does, and remembers also which end of the edge is the first one. If
the gluing does not glue the edge to itself backwards, both walks return after the same number of
steps, the degree of the edge. Otherwise the first one needs a second round.

## Main results

* `Published2.Links.EdgeDegree.place_edgeStep`, `Published2.Links.EdgeDegree.eq_edgeStep_iff`: the
  steps of the two walks agree.
* `Published2.Links.EdgeDegree.cycleLength_eq`: the number of steps in terms of the degree.
* `Published2.Links.EdgeDegree.cycleLength_eq_degree`: the case without edges glued to themselves
  backwards.
-/

namespace Published2.Links.EdgeDegree

open Equiv Function Published2.EdgeDegree TetrahedralGluing

variable {τ : Type}

/-- The place of a state of the walk that remembers the ends: the two faces are the ones opposite
to the last two labels. -/
def place (s : τ × Perm (Fin 4)) : Corner τ :=
  ⟨(s.1, s.2 2, s.2 3), s.2.injective.ne (by decide)⟩

/-- Two states have one place exactly when they agree up to the order of the ends. -/
theorem place_eq_place_iff {s s' : τ × Perm (Fin 4)} :
    place s' = place s ↔ s' = s ∨ s' = edgeTurn s := by
  obtain ⟨t, π⟩ := s
  obtain ⟨t', π'⟩ := s'
  obtain ⟨σ, rfl⟩ : ∃ σ, π' = π * σ := ⟨π⁻¹ * π', by simp⟩
  have key : ∀ σ : Perm (Fin 4), σ 2 = 2 ∧ σ 3 = 3 ↔ σ = 1 ∨ σ = swap 0 1 := by decide
  simp [place, edgeTurn, key, ← and_or_left]

variable (G : TetrahedralGluing τ)

/-- **The steps around an edge agree.** -/
theorem place_edgeStep (s : τ × Perm (Fin 4)) : place (G.edgeStep s) = next G (place s) := by
  refine Subtype.ext ?_
  simp [place, edgeStep, edgeCross, edgeFlip, next]

/-- A step around an edge is the step from one place to the next, together with the end to which the
gluing carries the first end. -/
theorem eq_edgeStep_iff {s s' : τ × Perm (Fin 4)} :
    s' = G.edgeStep s ↔
      place s' = next G (place s) ∧ s'.2 0 = G.vertexMap (s.1, s.2 3) (s.2 0) := by
  have h0 : (G.edgeStep s).2 0 = G.vertexMap (s.1, s.2 3) (s.2 0) := by
    simp [edgeStep, edgeCross, edgeFlip, swap_apply_def]
  rw [← place_edgeStep, place_eq_place_iff, ← h0]
  refine ⟨fun h => ⟨.inl h, h ▸ rfl⟩, ?_⟩
  rintro ⟨rfl | rfl, h⟩
  · rfl
  · exact absurd ((G.edgeStep s).2.injective h) (by simp)

private theorem place_iterate (n : ℕ) (s : τ × Perm (Fin 4)) :
    place (G.edgeStep^[n] s) = (next G)^[n] (place s) :=
  Semiconj.iterate_right (place_edgeStep G) n s

/-- The edge at a place is the one between the first two labels. -/
theorem edge_place (s : τ × Perm (Fin 4)) : (place s).edge = (s.1, {s.2 0, s.2 1}) := by
  refine Prod.ext rfl (Finset.ext fun c => ?_)
  obtain ⟨i, rfl⟩ := s.2.surjective c
  simp only [Corner.edge, place, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
    s.2.injective.eq_iff]
  revert i
  decide

variable [Finite τ]

/-- Pairs of ends with one class are met by one walk. -/
private theorem exists_iterate_of_endPair_eq {s : τ × Perm (Fin 4)} {x : τ × Fin 4 × Fin 4}
    (h : G.endPair (s.1, s.2 0, s.2 1) = G.endPair x) :
    ∃ n, ((G.edgeStep^[n] s).1, (G.edgeStep^[n] s).2 0, (G.edgeStep^[n] s).2 1) = x := by
  let φ (y : τ × Fin 4 × Fin 4) : Prop :=
    ∃ n, ((G.edgeStep^[n] s).1, (G.edgeStep^[n] s).2 0, (G.edgeStep^[n] s).2 1) = y
  have hφ (y z : τ × Fin 4 × Fin 4) (hyz : G.PairGlued y z) (hy : φ y) : φ z := by
    obtain ⟨a, h0, h1, rfl⟩ := hyz
    obtain ⟨n, rfl⟩ := hy
    set u := G.edgeStep^[n] s with hu
    obtain ⟨i, rfl⟩ := u.2.surjective a
    have key : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → i = 3 ∨ i = 2 := by decide
    rcases key i (ne_of_apply_ne _ h0) (ne_of_apply_ne _ h1) with rfl | rfl
    · refine ⟨n + 1, ?_⟩
      rw [iterate_succ_apply', ← hu]
      simp [edgeStep, edgeCross, edgeFlip, swap_apply_def]
    · obtain ⟨N, hN, hNu⟩ := G.injective_edgeStep.mem_periodicPts u
      obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      refine ⟨N + n, ?_⟩
      rw [iterate_add_apply, ← hu]
      have h2 : G.edgeStep (G.edgeStep^[N] u) = u := (iterate_succ_apply' _ _ _).symm.trans hNu
      have h3 : edgeFlip (G.edgeCross u) = G.edgeStep^[N] u := by
        refine (congrArg (fun v => edgeFlip (G.edgeCross v)) h2).symm.trans ?_
        exact (congrArg edgeFlip (G.edgeCross_edgeCross _)).trans (edgeFlip_edgeFlip _)
      rw [← h3]
      simp [edgeCross, edgeFlip, swap_apply_def]
  have hsymm (y z : τ × Fin 4 × Fin 4) (hyz : G.PairGlued y z) : G.PairGlued z y := by
    obtain ⟨a, h0, h1, rfl⟩ := hyz
    refine ⟨G.vertexMap (y.1, a) a, (G.vertexMap (y.1, a)).injective.ne h0,
      (G.vertexMap (y.1, a)).injective.ne h1, ?_⟩
    have hp : ((G.partner (y.1, a)).1, G.vertexMap (y.1, a) a) = G.partner (y.1, a) :=
      Prod.ext rfl (G.vertexMap_self (y.1, a))
    simp [hp, G.partner_partner, G.vertexMap_partner]
  have h' := congrArg (Quot.lift φ fun y z hyz =>
    propext ⟨hφ y z hyz, hφ z y (hsymm y z hyz)⟩) h
  exact h'.mp ⟨0, rfl⟩

private theorem iterate_of_endPair_eq {s : τ × Perm (Fin 4)}
    (h : G.endPair (s.1, s.2 0, s.2 1) = G.endPair (s.1, s.2 1, s.2 0)) :
    ∃ n, G.edgeStep^[n] s = edgeTurn s := by
  obtain ⟨n, hn⟩ := exists_iterate_of_endPair_eq G h
  refine ⟨n, ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, (G.edgeStep^[n] s).2 = s.2 * σ := ⟨s.2⁻¹ * (G.edgeStep^[n] s).2, by simp⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hn
  have h2 : σ 0 = 1 ∧ σ 1 = 0 := by simpa [hσ] using h2
  have key : ∀ σ : Perm (Fin 4), σ 0 = 1 ∧ σ 1 = 0 → σ = swap 0 1 ∨ σ 2 = 3 ∧ σ 3 = 2 := by decide
  rcases key σ h2 with rfl | h3
  · exact Prod.ext h1 hσ
  · refine absurd ?_ (zpow_ne_flip (g := G) n (place s))
    rw [zpow_natCast, ← Perm.iterate_eq_pow]
    refine (place_iterate G n s).symm.trans (Subtype.ext ?_)
    simp [place, Corner.flip, h1, hσ, h3]

open Classical in
/-- **The number of steps around an edge** is the degree of the edge, or twice the degree if the
gluing glues the edge to itself backwards. -/
theorem cycleLength_eq (s : τ × Perm (Fin 4)) :
    G.cycleLength s =
      (if G.endPair (s.1, s.2 0, s.2 1) = G.endPair (s.1, s.2 1, s.2 0) then 2 else 1) *
        degree G (simplex G s.1 {s.2 0, s.2 1}) := by
  have hdeg : degree G (simplex G s.1 {s.2 0, s.2 1}) = minimalPeriod (next G) (place s) := by
    rw [← degree_eq_minimalPeriod, edge_place]
  rw [hdeg]
  set k := minimalPeriod (next G) (place s)
  have hdvd (n : ℕ) (h : place (G.edgeStep^[n] s) = place s) : k ∣ n :=
    IsPeriodicPt.minimalPeriod_dvd ((place_iterate G n s).symm.trans h)
  have hk' : k ∣ G.cycleLength s :=
    hdvd _ (congrArg place (iterate_minimalPeriod (f := G.edgeStep) (x := s)))
  have hp : place (G.edgeStep^[k] s) = place s :=
    (place_iterate G k s).trans iterate_minimalPeriod
  rcases place_eq_place_iff.1 hp with h | h
  · rw [if_neg, one_mul]
    · exact Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd h) hk'
    · intro h'
      obtain ⟨n, hn⟩ := iterate_of_endPair_eq G h'
      obtain ⟨m, rfl⟩ := hdvd n (hn ▸ place_eq_place_iff.2 (.inr rfl))
      exact edgeTurn_ne s (hn.symm.trans (IsPeriodicPt.mul_const h m))
  · rw [if_pos]
    · have h2 : G.cycleLength s ∣ k * 2 := by
        refine IsPeriodicPt.minimalPeriod_dvd ?_
        rw [IsPeriodicPt, IsFixedPt, mul_two, iterate_add_apply, h,
          (G.commute_edgeStep_edgeTurn.iterate_left k).eq, h]
        simp [edgeTurn, mul_assoc]
      obtain ⟨m, hm⟩ := hk'
      have hk0 : 0 < k := Nat.pos_of_mul_pos_right (hm ▸ G.cycleLength_pos s)
      rw [hm, mul_comm]
      rw [hm] at h2
      rcases (Nat.dvd_prime Nat.prime_two).1 (Nat.dvd_of_mul_dvd_mul_left hk0 h2) with rfl | rfl
      · refine absurd ?_ (edgeTurn_ne s)
        rw [← h, ← mul_one k, ← hm]
        exact iterate_minimalPeriod
      · rfl
    · have h' := G.endPair_iterate_edgeStep k s
      rw [h] at h'
      simpa [edgeTurn] using h'.symm

/-- If no edge is glued to itself backwards, the number of steps around an edge is its degree. -/
theorem cycleLength_eq_degree (hG : G.HasNoReversedEdge) (s : τ × Perm (Fin 4)) :
    G.cycleLength s = degree G (simplex G s.1 {s.2 0, s.2 1}) := by
  rw [cycleLength_eq, if_neg (hG s.1 _ _ (s.2.injective.ne (by decide))), one_mul]

end Published2.Links.EdgeDegree
