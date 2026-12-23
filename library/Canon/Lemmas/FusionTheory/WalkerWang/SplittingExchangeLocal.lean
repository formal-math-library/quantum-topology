import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeFamilies
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeSlots
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingExchange
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingLocal

/-!
# Two loops at a splitting vertex

The chords of the visits of two loops at one vertex do not cross, a visit meets the middles of
legs at its two ends only, and an exchange of the walks of the two visits at the legs that they
share is the exchange of the visits.

## Main results

* `FusionTheory.mid_of_mem_visitPoints`, `FusionTheory.noCross_of_mem_chords`
* `FusionTheory.sum_visitMatrix_mul_eq_exchange`: two visits with equal shared darts.
* `FusionTheory.sum_visitMatrix_mul_star_eq_exchange`: the second visit read backwards.
* `FusionTheory.exchange_equal_of_splitting`, `FusionTheory.exchange_opposite_of_splitting`: the
  exchanges of two strings at a splitting vertex.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB

universe u

namespace FusionTheory

open SplittingVertex

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P} {r : D}
  {p q : P} {x x' : Γ.SidePoint L.mid L.corner}

omit [DecidableEq V] [DecidableEq E] in
/-- A visit meets the middle of an edge at its entry and at its exit only. -/
theorem mid_of_mem_visitPoints {y : Γ.SidePoint L.mid L.corner}
    (hy : y ∈ L.visitPoints x) :
    (y.2.1 = false → y = x) ∧ ((L.chord y).2.1 = false → L.chord y = L.exitPoint x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rfl
    · exact absurd (L.side_iterate_of_lt (x := x) h0 hi) (by simp [h])
  · rcases Nat.lt_or_ge (i + 1) (L.visitLength x) with hlt | hge
    · have h' := L.side_iterate_of_lt (x := x) i.succ_pos hlt
      rw [Function.iterate_succ_apply', PlaquetteSystem.next, joinPoint_side] at h'
      exact absurd h' (by simp [h])
    · rw [PlaquetteSystem.exitPoint, show L.visitLength x - 1 = i by omega]

omit [DecidableEq V] [DecidableEq E] in
/-- The chord at a point of a visit is one of the loop. -/
theorem mem_loop_of_mem_visitPoints (hx : x ∈ L.loop p) {y : Γ.SidePoint L.mid L.corner}
    (hy : y ∈ L.visitPoints x) : y ∈ L.loop p := by
  obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hy
  exact L.iterate_mem_loop hx i

omit [DecidableEq V] [DecidableEq E] in
/-- Chords of two loops at a splitting vertex do not cross. -/
theorem noCross_of_mem_chords (hΓ : Γ.IsTrivalent) (hpq : p ≠ q)
    (hx : x ∈ L.loop p) (hxv : Γ.vert x.1 = Γ.vert r)
    (hx' : x' ∈ L.loop q) (hxv' : Γ.vert x'.1 = Γ.vert r)
    {A Z A' Z' : Stop} {v : Visit A Z} {v' : Visit A' Z'}
    (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x).map
      fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z)))
    (hv' : v'.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x').map
      fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z)))
    {c d : Chord} (hc : c ∈ v.chords) (hd : d ∈ v'.chords) : c.NoCross d := by
  have hc' := List.mem_map_of_mem (f := fun c : Chord => (c.over, c.src, c.tgt)) hc
  have hd' := List.mem_map_of_mem (f := fun c : Chord => (c.over, c.src, c.tgt)) hd
  rw [hv] at hc'
  rw [hv'] at hd'
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 hc'
  obtain ⟨z, hz, ez⟩ := List.mem_map.1 hd'
  simp only [Prod.mk.injEq] at ey ez
  have hyv : Γ.vert y.1 = Γ.vert r := (L.vert_of_mem_visitPoints hy).trans hxv
  have hzv : Γ.vert z.1 = Γ.vert r := (L.vert_of_mem_visitPoints hz).trans hxv'
  have hyp := mem_loop_of_mem_visitPoints hx hy
  have hzq := mem_loop_of_mem_visitPoints hx' hz
  intro hcd
  rw [← ey.2.1, ← ey.2.2, ← ez.2.1, ← ez.2.2]
  have ho : z.2.2.1 = y.2.2.1 := by rw [ey.1, ez.1, hcd]
  have h1 : z ≠ y := fun e => hpq (eq_of_mem_loop_of_mem_loop hyp (e ▸ hzq))
  have h2 : z ≠ L.chord y := fun e => hpq <| by
    obtain ⟨n, hn⟩ := L.mem_loop_iff.1 hyp
    obtain ⟨m, hm⟩ := L.mem_loop_iff.1 hzq
    exact (L.cover z).unique ⟨n, Or.inr (by rw [e, L.chord_chord]; exact hn)⟩ ⟨m, Or.inl hm⟩
  have ne : ∀ {u w : Γ.SidePoint L.mid L.corner}, Γ.vert u.1 = Γ.vert r → Γ.vert w.1 = Γ.vert r →
      u.2.2.1 = w.2.2.1 → u ≠ w → (stopOf Γ r u).rank ≠ (stopOf Γ r w).rank :=
    fun hu hw e hne h => hne (eq_of_stopOf_eq hΓ L hu hw e (Stop.rank_injective h))
  have hy' : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hyv
  have hz' : Γ.vert (L.chord z).1 = Γ.vert r := (L.chord_vert z).trans hzv
  have sy : (L.chord y).2.2.1 = y.2.2.1 := L.chord_sheet y
  have sz : (L.chord z).2.2.1 = y.2.2.1 := (L.chord_sheet z).trans ho
  refine ⟨⟨ne hyv hzv ho.symm h1.symm,
    ne hyv hz' sz.symm fun e => h2 (by rw [e, L.chord_chord]),
    ne hy' hzv (sy.trans ho.symm) h2.symm,
    ne hy' hz' (sy.trans sz.symm) fun e => h1 (L.chord.injective e).symm⟩, ?_⟩
  exact stopOf_rank_noncrossing hΓ L hyv hzv ho h1 h2

omit [DecidableEq V] [DecidableEq E] in
/-- A visit meets the middle of its first leg in the sheet of its entry, that of its last in the
sheet of its exit, and no other. -/
theorem endSheets_of_visitPoints {i i' : ℕ}
    {v : Visit ⟨legOf Γ r x.1, false, i⟩ ⟨legOf Γ r (L.exitPoint x).1, false, i'⟩}
    (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x).map
      fun z => (z.2.2.1, stopOf Γ r z, stopOf Γ r (L.chord z))) :
    v.EndSheets x.2.2.1 (L.exitPoint x).2.2.1 := by
  intro c hc
  have hc' := List.mem_map_of_mem (f := fun c : Chord => (c.over, c.src, c.tgt)) hc
  rw [hv] at hc'
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 hc'
  simp only [Prod.mk.injEq] at ey
  obtain ⟨eo, es, et⟩ := ey
  obtain ⟨h1, h2⟩ := mid_of_mem_visitPoints hy
  constructor <;> intro h
  · rw [← es] at h ⊢
    obtain rfl := h1 h
    exact ⟨rfl, eo.symm⟩
  · rw [← et] at h ⊢
    have he := h2 h
    rw [he]
    exact ⟨rfl, by rw [← eo, ← he, L.chord_sheet]⟩

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (hxv : Γ.vert x.1 = Γ.vert r)
  (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false) (hxv' : Γ.vert x'.1 = Γ.vert r) (hpq : p ≠ q)
include hΓ hr hin hx hx0 hxv hx' hx'0 hxv' hpq

/-- **Two visits with equal shared darts at a splitting vertex exchange** when their walks do. -/
theorem sum_visitMatrix_mul_eq_exchange {s t : M} (h₁ : (L.exitPoint x').1 ≠ x.1)
    (h₂ : (L.exitPoint x).1 ≠ x'.1)
    (H : ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x' (y', k') (y, k) =
        ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
          (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
            T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
          (exchangeEnd T (legOf Γ r x.1 = legOf Γ r x'.1) (fun u w => star (edgeExchange B
              (exchangeSense (decide ((x.2.2.2 : ℕ) < x'.2.2.2))
                (decide (legOf Γ r x.1 = .root)) x.2.2.1 x'.2.2.1)
              (decide (legOf Γ r x.1 = .root)) s t u w)) j₁ k₁ j k *
            exchangeEnd T (legOf Γ r (L.exitPoint x).1 = legOf Γ r (L.exitPoint x').1)
              (edgeExchange B (exchangeSense
                  (!decide (((L.exitPoint x).2.2.2 : ℕ) < (L.exitPoint x').2.2.2))
                  (decide (legOf Γ r (L.exitPoint x).1 ≠ .root))
                  (L.exitPoint x).2.2.1 (L.exitPoint x').2.2.1)
                (decide (legOf Γ r (L.exitPoint x).1 ≠ .root)) s t) j₁' k₁' j' k'))
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q)
          (exchangeDart Γ L p (equalExchange Γ b L B p q s t)) x x'
          j₁' j₁ k₁' k₁ j' j k' k := by
  rw [H]
  refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
    Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => congrArg _ ?_
  rw [exchangeFactor_eq_mul hΓ _ hx hx0 hx' hx'0 (hxv'.trans hxv.symm) h₁ h₂]
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  unfold exchangeEnd
  congr 1
  · by_cases h : x.1 = x'.1
    · rw [if_pos h, if_pos (congrArg _ h), exchangeDart_equalExchange_entry B hx hx0 hx' hx'0 _ _ h,
        entryAlong_eq_decide_root hΓ hr hin hxv]
    · rw [if_neg h, if_neg fun e => h (legOf_inj hΓ hxv hxv' e)]
  · by_cases h : (L.exitPoint x).1 = (L.exitPoint x').1
    · rw [if_pos h, if_pos (congrArg _ h),
        exchangeDart_equalExchange_exit B hx hx0 hx' hx'0 _ _ hpq h,
        exitAlong_eq_decide_root hΓ hr hin hx0 hxv]
    · rw [if_neg h, if_neg fun e => h (legOf_inj hΓ hz hz' e)]

/-- **A visit and one read backwards exchange at a splitting vertex** when their walks do. -/
theorem sum_visitMatrix_mul_star_eq_exchange {s t : M}
    (hmix : (L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1)
    (H : ∀ y'' y j' j r' r₀ : Σ a b c, T.V a b c,
      ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          star (T.visitMatrix B Γ b L t x' (y, r') (y', r₀)) =
        ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
          (∑ y', star (T.visitMatrix B Γ b L t x' (y', r₁') (y'', r₁)) *
            T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
          (exchangeEnd T (legOf Γ r x.1 = legOf Γ r (L.exitPoint x').1) (fun u w => star
              (edgeExchange B (exchangeSense (decide ((x.2.2.2 : ℕ) < (L.exitPoint x').2.2.2))
                (decide (legOf Γ r x.1 = .root)) x.2.2.1 (L.exitPoint x').2.2.1)
              (decide (legOf Γ r x.1 = .root)) s t u w)) j₁ r₁' j r' *
            exchangeEnd T (legOf Γ r (L.exitPoint x).1 = legOf Γ r x'.1)
              (edgeExchange B (exchangeSense
                  (!decide (((L.exitPoint x).2.2.2 : ℕ) < x'.2.2.2))
                  (decide (legOf Γ r (L.exitPoint x).1 ≠ .root))
                  (L.exitPoint x).2.2.1 x'.2.2.1)
                (decide (legOf Γ r (L.exitPoint x).1 ≠ .root)) s t) j₁' r₁ j' r₀))
    (y'' y j' j r' r₀ : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        star (T.visitMatrix B Γ b L t x' (y, r') (y', r₀)) =
      ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
        (∑ y', star (T.visitMatrix B Γ b L t x' (y', r₁') (y'', r₁)) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q)
          (exchangeDart Γ L p (oppositeExchange Γ b L B p q s t)) x x'
          j₁' j₁ r₁' r₁ j' j r' r₀ := by
  rw [H]
  refine Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun r₁ _ =>
    Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => congrArg _ ?_
  have hd := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  have hd' := L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0
  rw [exchangeFactor_eq_mul_of_opposite hΓ _ hx hx0 hx' hx'0 (hxv'.trans hxv.symm)
    (fun e => hmix.elim (fun h => hd' (e.trans h.symm)) fun h => hd (e.symm.trans h.symm))
    (fun e => hmix.elim (fun h => hd (h.symm.trans e.symm)) fun h => hd' (h.symm.trans e))]
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  unfold exchangeEnd
  congr 1
  · by_cases h : x.1 = (L.exitPoint x').1
    · rw [if_pos h, if_pos (congrArg _ h),
        exchangeDart_oppositeExchange_entry B hx hx0 hx' hx'0 _ _ h,
        entryAlong_eq_decide_root hΓ hr hin hxv]
    · rw [if_neg h, if_neg fun e => h (legOf_inj hΓ hxv hz' e)]
  · by_cases h : (L.exitPoint x).1 = x'.1
    · rw [if_pos h, if_pos (congrArg _ h),
        exchangeDart_oppositeExchange_exit B hx hx0 hx' hx'0 _ _ hpq h,
        exitAlong_eq_decide_root hΓ hr hin hx0 hxv]
    · rw [if_neg h, if_neg fun e => h (legOf_inj hΓ hz hxv' e)]

/-- **Two strings exchange at a splitting vertex where two loops run the same way.** -/
theorem exchange_equal_of_splitting {s t : M} (h₁ : (L.exitPoint x').1 ≠ x.1)
    (h₂ : (L.exitPoint x).1 ≠ x'.1) (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q)
          (exchangeDart Γ L p (equalExchange Γ b L B p q s t)) x x'
          j₁' j₁ k₁' k₁ j' j k' k := by
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  obtain ⟨v, hv, hK⟩ := exists_visit_visitMatrix_eq (T := T) (B := B) hΓ hr hin hx hx0 hxv
  obtain ⟨v', hv', hK'⟩ := exists_visit_visitMatrix_eq (T := T) (B := B) hΓ hr hin hx' hx'0 hxv'
  refine sum_visitMatrix_mul_eq_exchange hΓ hr hin hx hx0 hxv hx' hx'0 hxv' hpq h₁ h₂
    (fun y'' y j' j k' k => ?_) y'' y j' j k' k
  simp only [hK, hK', exchangeEnd]
  refine (sum_matrix_mul_matrix_eq_exchange B v v' (endSheets_of_visitPoints hv)
    (endSheets_of_visitPoints hv')
    (fun c hc d hd => noCross_of_mem_chords hΓ hpq hx hxv hx' hxv' hv hv' hc hd)
    (fun e => h₁ (legOf_inj hΓ hz' hxv e)) (fun e => h₂ (legOf_inj hΓ hz hxv' e))
    y'' y j' j k' k).trans ?_
  simp only [and_comm]

/-- **Two strings exchange at a splitting vertex where two loops run in opposite ways**, the
second read backwards. -/
theorem exchange_opposite_of_splitting {s t : M}
    (hmix : (L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1)
    (y'' y j' j r' r₀ : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        star (T.visitMatrix B Γ b L t x' (y, r') (y', r₀)) =
      ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
        (∑ y', star (T.visitMatrix B Γ b L t x' (y', r₁') (y'', r₁)) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q)
          (exchangeDart Γ L p (oppositeExchange Γ b L B p q s t)) x x'
          j₁' j₁ r₁' r₁ j' j r' r₀ := by
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  have hd := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  have hd' := L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0
  obtain ⟨v, hv, hK⟩ := exists_visit_visitMatrix_eq (T := T) (B := B) hΓ hr hin hx hx0 hxv
  obtain ⟨v', hv', hK'⟩ := exists_visit_visitMatrix_eq (T := T) (B := B) hΓ hr hin hx' hx'0 hxv'
  refine sum_visitMatrix_mul_star_eq_exchange hΓ hr hin hx hx0 hxv hx' hx'0 hxv' hpq hmix
    (fun y'' y j' j r' r₀ => ?_) y'' y j' j r' r₀
  simp only [hK, hK', exchangeEnd]
  refine (sum_matrix_mul_star_matrix_eq_exchange B v v' (endSheets_of_visitPoints hv)
    (endSheets_of_visitPoints hv')
    (fun c hc d hd => noCross_of_mem_chords hΓ hpq hx hxv hx' hxv' hv hv' hc hd)
    (fun e => hmix.elim (fun h => hd' ((legOf_inj hΓ hxv' hxv e).trans h.symm))
      fun h => hd ((legOf_inj hΓ hxv' hxv e).symm.trans h.symm))
    (fun e => hmix.elim (fun h => hd (h.symm.trans (legOf_inj hΓ hz hz' e).symm))
      fun h => hd' (h.symm.trans (legOf_inj hΓ hz hz' e)))
    y'' y j' j r' r₀).trans ?_
  simp only [and_comm]

end FusionTheory
