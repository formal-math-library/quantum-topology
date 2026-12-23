/-
Two strings of different loops exchange at every fusion vertex of a plaquette system.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionExchange
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingExchange
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingExchangeLocal

/-!
# Two loops at a fusion vertex

The mirrors of the chords of two loops at a fusion vertex do not interleave, so the two dual
strings exchange at the mirrored splitting vertex and the strings exchange at the fusion vertex.

## Main results

* `FusionTheory.sum_visitMatrix_mul_eq_exchange_of_fusion`: two visits with equal shared darts.
* `FusionTheory.sum_visitMatrix_mul_star_eq_exchange_of_fusion`: the second read backwards.
-/

open CombinatorialMapB

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

open SplittingVertex (Visit Chord Stop)

/-- Whether chords interleave does not depend on the orientation of the first. -/
theorem SplittingVertex.Chord.NoCross.reverse_left {c d : Chord} (h : c.NoCross d) :
    c.reverse.NoCross d := fun ho => by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, hn⟩ := h ho
  refine ⟨⟨h₃, h₄, h₁, h₂⟩, ?_⟩
  have flip : ∀ {e : Stop}, c.src.rank ≠ e.rank → c.tgt.rank ≠ e.rank →
      ((c.tgt.rank < e.rank ↔ e.rank < c.src.rank) ↔
        (c.src.rank < e.rank ↔ e.rank < c.tgt.rank)) := fun {e} ha hb => by
    rcases lt_or_gt_of_ne ha with f | f <;> rcases lt_or_gt_of_ne hb with g | g <;>
      simp [f, g, f.not_gt, g.not_gt]
  exact iff_congr (flip h₁ h₃) (flip h₂ h₄) |>.2 hn

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P} {r : D} {p p' : P} {x x' : Γ.SidePoint L.mid L.corner}

omit [DecidableEq V] [DecidableEq E] in
/-- The mirror of a visit meets middles at its two ends only, in the sheets of these. -/
theorem FusionVertex.endSheets_mirror (hx0 : x.2.1 = false) {i i' : ℕ}
    {v : Visit ⟨leg Γ r (L.exitPoint x).1, false, i⟩ ⟨leg Γ r x.1, false, i'⟩}
    (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = ((L.visitPoints x).map
      fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse) :
    v.EndSheets (L.exitPoint x).2.2.1 x.2.2.1 := by
  intro c hc
  have h := List.mem_map_of_mem (f := fun c : Chord => (c.over, c.src, c.tgt)) hc
  rw [hv, List.mem_reverse] at h
  obtain ⟨y, hy, he⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨ho, hs, ht⟩ := he
  obtain ⟨m₁, m₂⟩ := mid_of_mem_visitPoints hy
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [← hs] at h0 ⊢
    have hc0 : (L.chord y).2.1 = false := by simpa [mirrorStop] using h0
    rw [← ho, ← L.chord_sheet y, m₂ hc0]
    simp [mirrorStop, L.exitPoint_side hx0]
  · rw [← ht] at h0 ⊢
    have hc0 : y.2.1 = false := by simpa [mirrorStop] using h0
    rw [← ho, m₁ hc0]
    simp [mirrorStop, hx0]

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hout : b.1 (Γ.edge r) = r)
  (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (hxv : Γ.vert x.1 = Γ.vert r)
  (hx' : x' ∈ L.loop p') (hx'0 : x'.2.1 = false) (hxv' : Γ.vert x'.1 = Γ.vert r) (hpq : p ≠ p')

include hΓ hr hx hxv hx' hxv' hpq in
omit [DecidableEq V] [DecidableEq E] in
/-- The mirrored chords of two loops do not interleave. -/
theorem FusionVertex.noCross_mirror_of_loops {A Z A' Z' : Stop} {v : Visit A Z} {v' : Visit A' Z'}
    (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = ((L.visitPoints x).map
      fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse)
    (hv' : v'.chords.map (fun c => (c.over, c.src, c.tgt)) = ((L.visitPoints x').map
      fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse)
    {c d : Chord} (hc : c ∈ v.chords) (hd : d ∈ v'.chords) : c.NoCross d := by
  have hc' := List.mem_map_of_mem (f := fun c : Chord => (c.over, c.src, c.tgt)) hc
  have hd' := List.mem_map_of_mem (f := fun c : Chord => (c.over, c.src, c.tgt)) hd
  rw [hv, List.mem_reverse] at hc'
  rw [hv', List.mem_reverse] at hd'
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 hc'
  obtain ⟨z, hz, ez⟩ := List.mem_map.1 hd'
  have hyp := mem_loop_of_mem_visitPoints hx hy
  have hzq := mem_loop_of_mem_visitPoints hx' hz
  refine noCross_mirror hΓ hr ((L.vert_of_mem_visitPoints hy).trans hxv)
    ((L.vert_of_mem_visitPoints hz).trans hxv')
    (fun e => hpq (eq_of_mem_loop_of_mem_loop hyp (e ▸ hzq))) (fun e => hpq ?_)
    ey.symm ez.symm
  obtain ⟨n, hn⟩ := L.mem_loop_iff.1 hyp
  obtain ⟨m, hm⟩ := L.mem_loop_iff.1 hzq
  exact (L.cover z).unique ⟨n, Or.inr (by rw [e, L.chord_chord]; exact hn)⟩ ⟨m, Or.inl hm⟩

include hΓ hr hout hx hx0 hxv hx' hx'0 hxv' hpq

/-- **Two visits with equal shared darts at a fusion vertex exchange.** -/
theorem sum_visitMatrix_mul_eq_exchange_of_fusion {s t : M} (h₁ : (L.exitPoint x').1 ≠ x.1)
    (h₂ : (L.exitPoint x).1 ≠ x'.1) (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L p')
          (exchangeDart Γ L p (equalExchange Γ b L B p p' s t)) x x'
          j₁' j₁ k₁' k₁ j' j k' k := by
  obtain ⟨v, hv, hK⟩ := FusionVertex.exists_visit_visitMatrix_eq (T := T) B hΓ hr hout hx hx0 hxv
  obtain ⟨v', hv', hK'⟩ :=
    FusionVertex.exists_visit_visitMatrix_eq (T := T) B hΓ hr hout hx' hx'0 hxv'
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  refine FusionVertex.sum_visitMatrix_mul_eq_exchange B hΓ hr hout hx hx0 hxv hx' hx'0 hxv' hpq hK
    hK' h₁ h₂ (fun Y'' Y K₁' K₁ J₁' J₁ => ?_) y'' y j' j k' k
  refine (SplittingVertex.sum_matrix_mul_matrix_eq_exchange B v' v
    (FusionVertex.endSheets_mirror hx'0 hv') (FusionVertex.endSheets_mirror hx0 hv)
    (fun c hc d hd =>
      FusionVertex.noCross_mirror_of_loops hΓ hr hx' hxv' hx hxv (Ne.symm hpq) hv' hv hc hd)
    (fun e => h₁ ((FusionVertex.leg_eq_leg_iff hΓ hxv hz').1 e).symm)
    (fun e => h₂ ((FusionVertex.leg_eq_leg_iff hΓ hxv' hz).1 e).symm)
    Y'' Y K₁' K₁ J₁' J₁).trans ?_
  simp only [exchangeEnd, exchangeSense, and_comm]

/-- **A visit and one read backwards exchange at a fusion vertex.** -/
theorem sum_visitMatrix_mul_star_eq_exchange_of_fusion {s u : M}
    (hmix : (L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1)
    (y'' y j' j r' r₀ : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        star (T.visitMatrix B Γ b L u x' (y, r') (y', r₀)) =
      ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
        (∑ y', star (T.visitMatrix B Γ b L u x' (y', r₁') (y'', r₁)) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L p')
          (exchangeDart Γ L p (oppositeExchange Γ b L B p p' s u)) x x'
          j₁' j₁ r₁' r₁ j' j r' r₀ := by
  obtain ⟨v, hv, hK⟩ := FusionVertex.exists_visit_visitMatrix_eq (T := T) B hΓ hr hout hx hx0 hxv
  obtain ⟨v', hv', hK'⟩ :=
    FusionVertex.exists_visit_visitMatrix_eq (T := T) B hΓ hr hout hx' hx'0 hxv'
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  have hd := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  have hd' := L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0
  obtain ⟨c, hc, hW⟩ := v'.exists_matrix_reverse B (T.dual u)
  refine FusionVertex.sum_visitMatrix_mul_star_eq_exchange B hΓ hr hout hx hx0 hxv hx' hx'0 hxv'
    hpq hK hK' hmix (fun Y'' Y K₁' K₁ J₁' J₁ => ?_) y'' y j' j r' r₀
  have h := SplittingVertex.sum_matrix_mul_matrix_eq_exchange B (s := T.dual u) (t := T.dual s)
    v'.reverse v (FusionVertex.endSheets_mirror hx'0 hv').reverse
    (FusionVertex.endSheets_mirror hx0 hv)
    (fun d hd₁ e he => by
      rw [SplittingVertex.Visit.chords_reverse, List.mem_reverse, List.mem_map] at hd₁
      obtain ⟨d, hd₀, rfl⟩ := hd₁
      exact (FusionVertex.noCross_mirror_of_loops hΓ hr hx' hxv' hx hxv (Ne.symm hpq) hv' hv hd₀ he
        ).reverse_left)
    (fun e => by
      have e' := (FusionVertex.leg_eq_leg_iff hΓ hxv hxv').1 e
      exact hmix.elim (fun h => hd' (e'.symm.trans h.symm)) fun h => hd (e'.trans h.symm))
    (fun e => by
      have e' := (FusionVertex.leg_eq_leg_iff hΓ hz' hz).1 e
      exact hmix.elim (fun h => hd (h.symm.trans e')) fun h => hd' (h.symm.trans e'.symm))
    Y'' Y K₁' K₁ J₁' J₁
  simp only [hW, mul_assoc c, mul_left_comm _ c, ← Finset.mul_sum] at h
  refine (mul_left_cancel₀ hc h).trans ?_
  simp only [exchangeEnd, exchangeSense, Matrix.conjTranspose_apply,
    and_comm]

end FusionTheory
