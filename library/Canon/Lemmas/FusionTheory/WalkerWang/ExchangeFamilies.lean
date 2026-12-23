import Canon.Lemmas.FusionTheory.WalkerWang.Bend
import Canon.Lemmas.FusionTheory.WalkerWang.BondGauges
import Canon.Lemmas.FusionTheory.WalkerWang.OppositeExchange

/-!
# The exchanges of two loops on their common edges

On a common edge two strings exchange by a pass whose sense is that of the sheet of the point
further to the right as seen along the edge. This is read off from the senses, sheets and indices
of the two points, and is the same seen from both ends of the edge.

## Main definitions

* `FusionTheory.exchangeSense`: the sense of the pass.
* `FusionTheory.equalExchange`, `FusionTheory.oppositeExchange`: the exchanges on the edges.

## Main results

* `FusionTheory.exchangeDart_equalExchange_entry`, `FusionTheory.exchangeDart_equalExchange_exit`,
  `FusionTheory.exchangeDart_oppositeExchange_entry`,
  `FusionTheory.exchangeDart_oppositeExchange_exit`: the exchanges at the ends of two visits.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

/-- The sense of the exchange of two points on an edge, from whether the first comes earlier,
whether the loops run along the branching, and the sheets of the two points: that of the sheet of
the point to the right. -/
def exchangeSense (lt along o o' : Bool) : Bool :=
  bif lt then (bif along then o' else o) else !(bif along then o else o')

/-- In different sheets the order of the points does not matter. -/
theorem exchangeSense_of_ne (lt lt' along : Bool) {o o' : Bool} (h : o ≠ o') :
    exchangeSense lt along o o' = exchangeSense lt' along o o' := by
  cases lt <;> cases lt' <;> cases along <;> cases o <;> cases o' <;>
    first | rfl | exact absurd rfl h

/-- Seen from the other end of an edge the order of the points is reversed. -/
theorem exchangeSense_rev {i i' m m' : ℕ} (along : Bool) {o o' : Bool} (hi : i < m) (hi' : i' < m')
    (h : o = o' → m = m' ∧ i ≠ i') :
    exchangeSense (decide (m - (i + 1) < m' - (i' + 1))) along o o' =
      exchangeSense (!decide (i < i')) along o o' := by
  by_cases ho : o = o'
  · obtain ⟨rfl, hne⟩ := h ho
    congr 1
    rw [← decide_not, decide_eq_decide]
    omega
  · exact exchangeSense_of_ne _ _ _ ho

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The conjugate of an exchange gauge is one. -/
theorem IsExchangeGauge.star {o : Bool} {s t : M}
    {Y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} (h : IsExchangeGauge o s t Y) :
    IsExchangeGauge o s t fun y z => Star.star (Y y z) where
  labels hne := h.labels (star_ne_zero.1 hne)
  orthonormal k j k₀ j₀ hk hj hm := by
    have h' := congrArg Star.star (h.orthonormal k j k₀ j₀ hk hj hm)
    simpa [star_sum, mul_comm, apply_ite Star.star] using h'

variable {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P}

omit [DecidableEq E] in
/-- Two loops that share a point are one loop. -/
theorem eq_of_mem_loop_of_mem_loop {p q : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx' : x ∈ L.loop q) : p = q := by
  obtain ⟨n, hn⟩ := L.mem_loop_iff.1 hx
  obtain ⟨m, hm⟩ := L.mem_loop_iff.1 hx'
  exact (L.cover x).unique ⟨n, Or.inl hn⟩ ⟨m, Or.inl hm⟩

omit [DecidableEq E] in
/-- Points on the middle of an edge with one dart, sheet and index are equal. -/
theorem eq_of_mid_point {x y : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hy : y.2.1 = false) (hd : x.1 = y.1) (ho : x.2.2.1 = y.2.2.1)
    (hi : (x.2.2.2 : ℕ) = y.2.2.2) : x = y := by
  obtain ⟨d, k, o, i⟩ := x
  obtain ⟨d', k', o', i'⟩ := y
  simp only at hx hy hd ho
  subst hx hy hd ho
  obtain rfl : i = i' := Fin.ext hi
  rfl

omit [DecidableEq E] in
/-- The index on the middle of an edge is less than the number of points there. -/
theorem index_lt_mid {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    (x.2.2.2 : ℕ) < L.mid (Γ.edge x.1) x.2.2.1 := by
  obtain ⟨d, k, o, i⟩ := x
  simp only at hx
  subst hx
  exact i.isLt

omit [DecidableEq E] in
/-- The point across has the reversed index. -/
theorem index_joinPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    ((joinPoint x).2.2.2 : ℕ) = L.mid (Γ.edge x.1) x.2.2.1 - (x.2.2.2 + 1) := by
  obtain ⟨d, k, o, i⟩ := x
  simp only at hx
  subst hx
  simp only [joinPoint, Fin.val_cast, Fin.val_rev, sidePoints, cond_false]

variable (Γ L) in
/-- The index of the point at which the loop of `p` enters across the edge `e`; zero if it does
not pass `e`. -/
noncomputable def loopIndex (p : P) (e : E) : ℕ :=
  open scoped Classical in
  if h : ∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = e then h.choose.2.2.2 else 0

/-- The index of an entry point. -/
theorem loopIndex_entry {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) : loopIndex Γ L p (Γ.edge x.1) = x.2.2.2 := by
  have h : ∃ y ∈ L.loop p, y.2.1 = false ∧ Γ.edge y.1 = Γ.edge x.1 := ⟨x, hx, hx0, rfl⟩
  rw [loopIndex, dif_pos h, L.eq_of_edge_eq h.choose_spec.1 hx h.choose_spec.2.1 hx0
    h.choose_spec.2.2]

/-- The index of a loop on the edge of an exit is the reversed index of the exit. -/
theorem loopIndex_exit {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) :
    loopIndex Γ L p (Γ.edge (L.exitPoint x).1) =
      L.mid (Γ.edge (L.exitPoint x).1) (L.exitPoint x).2.2.1 - ((L.exitPoint x).2.2.2 + 1) := by
  rw [← L.edge_nextEntry hx0, loopIndex_entry (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2,
    ← L.joinPoint_exitPoint hx0, index_joinPoint (L.exitPoint_side hx0),
    L.joinPoint_exitPoint hx0, L.edge_nextEntry hx0]

variable (B : T.Braiding)

variable (Γ b L) in
/-- The exchanges on the edges that two loops pass the same way, for strings `s` on `p` and `t`
on `q`. -/
noncomputable def equalExchange (p q : P) (s t : M) (e : E)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  star (edgeExchange B (exchangeSense (decide (loopIndex Γ L p e < loopIndex Γ L q e))
    (loopAlong Γ b L p e) (loopSheet Γ L p e) (loopSheet Γ L q e)) (loopAlong Γ b L p e) s t y z)

variable (Γ b L) in
/-- The exchanges on the edges that two loops pass in opposite ways, for strings `s` on `p` and
`u` on `q`, the latter read backwards. -/
noncomputable def oppositeExchange (p q : P) (s u : M) (e : E)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  star (edgeExchange B (exchangeSense
    (decide (loopIndex Γ L p e < L.mid e (loopSheet Γ L q e) - (loopIndex Γ L q e + 1)))
    (loopAlong Γ b L p e) (loopSheet Γ L p e) (loopSheet Γ L q e)) (loopAlong Γ b L p e) s u y z)

/-- The exchanges on edges passed the same way are exchange gauges. -/
theorem isExchangeGauge_equalExchange {p q : P} {s t : M} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) :
    IsExchangeGauge (entryAlong Γ b L x) s t (equalExchange Γ b L B p q s t (Γ.edge x.1)) := by
  rw [← loopAlong_entry hx hx0]
  exact (isExchangeGauge_edgeExchange B _ _ s t).star

/-- The exchanges on edges passed in opposite ways are exchange gauges. -/
theorem isExchangeGauge_oppositeExchange {p q : P} {s u : M} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) :
    IsExchangeGauge (entryAlong Γ b L x) s u (oppositeExchange Γ b L B p q s u (Γ.edge x.1)) := by
  rw [← loopAlong_entry hx hx0]
  exact (isExchangeGauge_edgeExchange B _ _ s u).star

variable {p q : P} {s t : M} {x x' : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
  (hx0 : x.2.1 = false) (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false)
  (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
include hx hx0 hx' hx'0

/-- The exchange where two visits begin at one dart. -/
theorem exchangeDart_equalExchange_entry (h : x.1 = x'.1) :
    exchangeDart Γ L p (equalExchange Γ b L B p q s t) x.1 y z =
      star (edgeExchange B (exchangeSense (decide ((x.2.2.2 : ℕ) < x'.2.2.2))
        (entryAlong Γ b L x) x.2.2.1 x'.2.2.1) (entryAlong Γ b L x) s t y z) := by
  have e : Γ.edge x.1 = Γ.edge x'.1 := congrArg Γ.edge h
  rw [exchangeDart_entry hx hx0, equalExchange, loopAlong_entry hx hx0, loopSheet_entry hx hx0,
    loopIndex_entry hx hx0, e, loopSheet_entry hx' hx'0, loopIndex_entry hx' hx'0]

/-- The exchange where two visits end at one dart. -/
theorem exchangeDart_equalExchange_exit (hpq : p ≠ q)
    (h : (L.exitPoint x).1 = (L.exitPoint x').1) :
    exchangeDart Γ L p (equalExchange Γ b L B p q s t) (L.exitPoint x).1 y z =
      edgeExchange B (exchangeSense
        (!decide (((L.exitPoint x).2.2.2 : ℕ) < (L.exitPoint x').2.2.2))
        (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (L.exitPoint x').2.2.1)
        (exitAlong Γ b L x) s t y z := by
  have e : Γ.edge (L.exitPoint x).1 = Γ.edge (L.exitPoint x').1 := congrArg Γ.edge h
  rw [exchangeDart, if_neg (not_entry_exit hx hx0), equalExchange, star_star,
    loopAlong_exit hx hx0, loopSheet_exit hx hx0, loopIndex_exit hx hx0, e,
    loopSheet_exit hx' hx'0, loopIndex_exit hx' hx'0, ← e]
  rw [exchangeSense_rev _ (index_lt_mid (L.exitPoint_side hx0))
    (e.symm ▸ index_lt_mid (L.exitPoint_side hx'0))]
  intro ho
  refine ⟨by rw [ho], fun hi => hpq ?_⟩
  have heq := eq_of_mid_point (L.exitPoint_side hx0) (L.exitPoint_side hx'0) h ho hi
  refine eq_of_mem_loop_of_mem_loop (L.nextEntry_mem_loop hx) ?_
  rw [← L.joinPoint_exitPoint hx0, heq, L.joinPoint_exitPoint hx'0]
  exact L.nextEntry_mem_loop hx'

/-- The exchange where a visit begins at the dart of the exit of another. -/
theorem exchangeDart_oppositeExchange_entry (h : x.1 = (L.exitPoint x').1) :
    exchangeDart Γ L p (oppositeExchange Γ b L B p q s t) x.1 y z =
      star (edgeExchange B (exchangeSense (decide ((x.2.2.2 : ℕ) < (L.exitPoint x').2.2.2))
        (entryAlong Γ b L x) x.2.2.1 (L.exitPoint x').2.2.1) (entryAlong Γ b L x) s t y z) := by
  have e : Γ.edge x.1 = Γ.edge (L.exitPoint x').1 := congrArg Γ.edge h
  have hi := index_lt_mid (L.exitPoint_side hx'0)
  rw [exchangeDart_entry hx hx0, oppositeExchange, loopAlong_entry hx hx0,
    loopSheet_entry hx hx0, loopIndex_entry hx hx0, e, loopSheet_exit hx' hx'0,
    loopIndex_exit hx' hx'0]
  rw [show L.mid (Γ.edge (L.exitPoint x').1) (L.exitPoint x').2.2.1 -
    (L.mid (Γ.edge (L.exitPoint x').1) (L.exitPoint x').2.2.1 - ((L.exitPoint x').2.2.2 + 1) + 1) =
      ((L.exitPoint x').2.2.2 : ℕ) by omega]

/-- The exchange where a visit ends at the dart of the entry of another. -/
theorem exchangeDart_oppositeExchange_exit (hpq : p ≠ q) (h : (L.exitPoint x).1 = x'.1) :
    exchangeDart Γ L p (oppositeExchange Γ b L B p q s t) (L.exitPoint x).1 y z =
      edgeExchange B (exchangeSense (!decide (((L.exitPoint x).2.2.2 : ℕ) < x'.2.2.2))
        (exitAlong Γ b L x) (L.exitPoint x).2.2.1 x'.2.2.1)
        (exitAlong Γ b L x) s t y z := by
  have e : Γ.edge (L.exitPoint x).1 = Γ.edge x'.1 := congrArg Γ.edge h
  rw [exchangeDart, if_neg (not_entry_exit hx hx0), oppositeExchange, star_star,
    loopAlong_exit hx hx0, loopSheet_exit hx hx0, loopIndex_exit hx hx0, e,
    loopSheet_entry hx' hx'0, loopIndex_entry hx' hx'0, ← e]
  rw [exchangeSense_rev _ (index_lt_mid (L.exitPoint_side hx0)) (e.symm ▸ index_lt_mid hx'0)]
  intro ho
  refine ⟨by rw [ho], fun hi => hpq ?_⟩
  have heq := eq_of_mid_point (L.exitPoint_side hx0) hx'0 h ho hi
  obtain ⟨n, hn⟩ := L.mem_loop_iff.1 (L.iterate_mem_loop hx (L.visitLength x - 1))
  obtain ⟨m, hm⟩ := L.mem_loop_iff.1 hx'
  refine (L.cover x').unique ⟨n, Or.inr ?_⟩ ⟨m, Or.inl hm⟩
  rw [← heq, PlaquetteSystem.exitPoint, L.chord_chord]
  exact hn

end FusionTheory
