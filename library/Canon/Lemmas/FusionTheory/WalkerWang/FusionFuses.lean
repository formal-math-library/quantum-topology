/-
Two strings on one visit fuse at every fusion vertex of a plaquette system.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionFusing
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingFuses

/-!
# Fusion at a fusion vertex

The mirror of a visit at a fusion vertex is a visit at a splitting vertex whose chords do not
cross. The ends of two dual strings fuse there, so the strings fuse at the fusion vertex.

## Main results

* `FusionTheory.FusionVertex.pairwise_noCross_mirror`: mirrored chords of a visit do not cross.
* `FusionTheory.sum_visitMatrix_mul_eq_of_fusion`: two strings on one visit fuse.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB

universe u

namespace FusionTheory

open SplittingVertex (Visit Chord Stop Double)

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P} {r : D}

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
  {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
  (hxv : Γ.vert x.1 = Γ.vert r)

include hΓ hr hx0 hxv in
omit [DecidableEq V] [DecidableEq E] in
/-- The mirrored chords of a visit do not cross. -/
theorem FusionVertex.pairwise_noCross_mirror {a z : Stop} {v : Visit a z}
    (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = ((L.visitPoints x).map
      fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse) :
    v.chords.Pairwise Chord.NoCross := by
  let g : Γ.SidePoint L.mid L.corner → Bool × Stop × Stop :=
    fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)
  have h : ((L.visitPoints x).map g).reverse.Pairwise fun u u' => ∀ c d : Chord,
      (c.over, c.src, c.tgt) = u → (d.over, d.src, d.tgt) = u' → c.NoCross d := by
    rw [List.pairwise_reverse, List.pairwise_map, PlaquetteSystem.visitPoints,
      List.pairwise_iff_getElem]
    intro i j hi hj hij c d hc hd
    rw [List.getElem_iterate] at hc hd
    rw [List.length_iterate] at hi hj
    have hne : L.next^[i] x ≠ L.next^[j] x := fun e => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      rw [Function.iterate_add_apply] at e
      have hk := L.side_iterate_of_lt (x := x) (i := k) (by omega) (by omega)
      rw [← (L.next_injective.iterate i) e, hx0] at hk
      simp at hk
    refine noCross_mirror hΓ hr ((L.vert_iterate_of_lt hj).trans hxv)
      ((L.vert_iterate_of_lt hi).trans hxv) hne (fun e => ?_) hc hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    refine L.iterate_next_ne_chord k (L.next^[i] x) ?_
    rw [← Function.iterate_add_apply, add_comm, e, L.chord_chord]
  rw [show ((L.visitPoints x).map g).reverse = _ from hv.symm, List.pairwise_map] at h
  exact h.imp fun {c d} hcd => hcd c d rfl rfl

include hΓ hr ho hx hx0 hxv in
omit [DecidableEq V] [DecidableEq E] in
/-- **Two strings on one visit at a fusion vertex fuse.** -/
theorem sum_visitMatrix_mul_eq_of_fusion (s t : M) (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x (y', k') (y, k) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (bondGauge B s t (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (j', k') (i, l')) *
          bondGauge B s t (entryAlong Γ b L x) x.2.2.1 (j, k) (i, l) *
          T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) := by
  obtain ⟨v, hv, hK⟩ :=
    FusionVertex.exists_visit_visitMatrix_eq (T := T) B hΓ hr ho hx hx0 hxv
  obtain ⟨ea, ez⟩ := FusionVertex.along_eq hΓ hr ho hx0 hxv
  have hne : FusionVertex.leg Γ r x.1 ≠ FusionVertex.leg Γ r (L.exitPoint x).1 := fun e =>
    L.dart_ne_exitPoint_dart hx hx hx0 hx0 <| by
      rw [← FusionVertex.dart_leg hΓ hxv, e,
        FusionVertex.dart_leg hΓ ((L.vert_exitPoint hx0).trans hxv)]
  have hmem : ∀ c ∈ v.chords, ∃ i, i < L.visitLength x ∧ c.over = (L.next^[i] x).2.2.1 ∧
      c.src = FusionVertex.mirrorStop Γ r (L.chord (L.next^[i] x)) ∧
      c.tgt = FusionVertex.mirrorStop Γ r (L.next^[i] x) := by
    intro c hc
    have h : (c.over, c.src, c.tgt) ∈ v.chords.map (fun c => (c.over, c.src, c.tgt)) :=
      List.mem_map_of_mem hc
    rw [hv, List.mem_reverse, PlaquetteSystem.visitPoints] at h
    obtain ⟨y, hy, he⟩ := List.mem_map.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hy
    simp only [Prod.mk.injEq] at he
    exact ⟨i, hi, he.1.symm, he.2.1.symm, he.2.2.symm⟩
  have hsrc : ∀ i, i < L.visitLength x → (L.next^[i] x).2.1 = false → i = 0 := fun i hi hs => by
    by_contra h0
    rw [L.side_iterate_of_lt (Nat.pos_of_ne_zero h0) hi] at hs
    simp at hs
  have htgt : ∀ i, i < L.visitLength x → (L.chord (L.next^[i] x)).2.1 = false →
      L.chord (L.next^[i] x) = L.exitPoint x := fun i hi hs => by
    rcases Nat.lt_or_ge (i + 1) (L.visitLength x) with h' | h'
    · have h := L.side_iterate_of_lt (x := x) i.succ_pos h'
      rw [Function.iterate_succ_apply', PlaquetteSystem.next, joinPoint_side, hs] at h
      simp at h
    · rw [PlaquetteSystem.exitPoint, show L.visitLength x - 1 = i by omega]
  have hxs : FusionVertex.mirrorStop Γ r x = ⟨FusionVertex.leg Γ r x.1, false, x.2.2.2.rev⟩ := by
    simp [FusionVertex.mirrorStop, hx0]
  have hzs : FusionVertex.mirrorStop Γ r (L.exitPoint x) =
      ⟨FusionVertex.leg Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2.rev⟩ := by
    simp [FusionVertex.mirrorStop, L.exitPoint_side hx0]
  refine FusionVertex.sum_visitMatrix_mul_eq_fused B hK (fun Y'' Y J' J K' K => ?_)
    y'' y j' j k' k
  rw [ea, ez]
  refine SplittingVertex.sum_matrix_mul_matrix_eq_fused B hne v.midWalk _ _
    (fun jk il h => SplittingVertex.labels_bondGauge_start B _ _ h)
    (fun jk il h => SplittingVertex.labels_bondGauge_end B _ _ h)
    (fun F₀ D₁ D₂ => v.pairMatrix_midWalk B _ _ hne
      (FusionVertex.pairwise_noCross_mirror hΓ hr hx0 hxv hv) (fun c hc => ?_) (fun c hc he => ?_)
      (fun c hc he => ?_) F₀ D₁ D₂) Y'' Y J' J K' K
  all_goals obtain ⟨i, hi, hov, hs, ht⟩ := hmem c hc
  · refine ⟨?_, ?_⟩
    · cases hb : (L.chord (L.next^[i] x)).2.1
      · exact Or.inr (by rw [hs, htgt i hi hb, hzs])
      · exact Or.inl (by rw [hs]; simpa [FusionVertex.mirrorStop] using hb)
    · cases hb : (L.next^[i] x).2.1
      · exact Or.inr (by rw [ht, hsrc i hi hb, Function.iterate_zero_apply, hxs])
      · exact Or.inl (by rw [ht]; simpa [FusionVertex.mirrorStop] using hb)
  · have hb : (L.chord (L.next^[i] x)).2.1 = false := by
      have := congrArg Stop.corner (hs.symm.trans he)
      simpa [FusionVertex.mirrorStop] using this
    rw [hov, ← L.chord_sheet (L.next^[i] x), htgt i hi hb]
  · have hb : (L.next^[i] x).2.1 = false := by
      have := congrArg Stop.corner (ht.symm.trans he)
      simpa [FusionVertex.mirrorStop] using this
    rw [hov, hsrc i hi hb, Function.iterate_zero_apply]

end FusionTheory
