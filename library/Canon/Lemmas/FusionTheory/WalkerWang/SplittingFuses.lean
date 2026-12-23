/-
Two strings on one visit fuse at every splitting vertex of a plaquette system.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingCore
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingLocal

/-!
# Fusion at a splitting vertex

The chords of a visit in a plaquette system do not cross, and only its first and its last end are
middles of legs. So two strings on a visit at a splitting vertex fuse by the gauges of the two
edges.

## Main results

* `CombinatorialMapB.PlaquetteSystem.iterate_next_ne_chord`: a curve does not meet itself
  backwards.
* `FusionTheory.pairwise_noCross_visit`: the chords of a visit do not cross.
* `FusionTheory.sum_visitMatrix_mul_eq_of_splitting`: two strings on one visit fuse.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CategoryTheory CombinatorialMapB

universe u

namespace CombinatorialMapB

variable {D : Type u} {V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- No point is its own other side. -/
theorem joinPoint_ne {mid : E → Bool → ℕ} {corner : D → ℕ} :
    ∀ x : Γ.SidePoint mid corner, joinPoint x ≠ x
  | ⟨d, false, _, _⟩ => fun h => Γ.flip_ne d (congrArg Sigma.fst h)
  | ⟨_, true, top, _⟩ => fun h => by
    have h' := congrArg (fun y : Γ.SidePoint mid corner => y.2.2.1) h
    cases top <;> simp [joinPoint] at h'

namespace PlaquetteSystem

variable [DecidableEq D] {P : Type*} (L : Γ.PlaquetteSystem P)

/-- A curve does not meet the far end of a chord that it has run along. -/
theorem iterate_next_ne_chord : ∀ (n : ℕ) (z : Γ.SidePoint L.mid L.corner),
    L.next^[n] z ≠ L.chord z
  | 0, z => fun h => L.chord_ne z h.symm
  | 1, z => joinPoint_ne (L.chord z)
  | n + 2, z => fun h => iterate_next_ne_chord n (L.next z) <| by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', PlaquetteSystem.next] at h
    have h' := congrArg joinPoint h
    rw [joinPoint_joinPoint] at h'
    exact L.chord.injective (h'.trans (L.chord_chord _).symm)

end PlaquetteSystem

end CombinatorialMapB

namespace FusionTheory

open SplittingVertex

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- Two strings on one visit from the middle of a leg to that of another are, between the gauges
of the legs, the fused string. -/
theorem SplittingVertex.Visit.pairMatrix_midWalk (h h' : Bool) {s t : M} {a z : Leg} {i i' : ℕ}
    (v : Visit ⟨a, false, i⟩ ⟨z, false, i'⟩) (hza : z ≠ a)
    (hcross : v.chords.Pairwise Chord.NoCross)
    (hends : ∀ c ∈ v.chords, (c.src.corner = true ∨ c.src = ⟨a, false, i⟩) ∧
      (c.tgt.corner = true ∨ c.tgt = ⟨z, false, i'⟩))
    (hfirst : ∀ c ∈ v.chords, c.src = ⟨a, false, i⟩ → c.over = h)
    (hlast : ∀ c ∈ v.chords, c.tgt = ⟨z, false, i'⟩ → c.over = h')
    (F : Frame M) (D : Double T s t a a F) (D' : Double T t s z z F) :
    pairMatrix B hza v.midWalk v.midWalk D D' = ∑ l : Fused T t s a F, ∑ x',
      (if l.2.2.state = D.2.2.state then
        bondGauge B s t (decide (a = .root)) h (D.2.1.toSigma, D.2.2.junction)
          (⟨l.1, l.2.1⟩, l.2.2.junction) else 0) *
      v.midWalk.coeff B l.1 (F .root) (F .fst) (F .snd) l.2.2 x' *
      star (if x'.state = D'.2.2.state then
        bondGauge B s t (decide (z ≠ .root)) h' (D'.2.2.junction, D'.2.1.toSigma)
          (⟨l.1, l.2.1⟩, x'.junction) else 0) := by
  let _ := B.braidedCategory
  rcases a with _ | _ | _ <;> rcases z with _ | _ | _ <;> try exact absurd rfl hza
  all_goals
    refine pairMatrix_eq_sum_fused B hza v.midWalk (v.besideHom B s t _ F) ?_
      (v.besideHom B t s _ F) ?_ (fusingStart B h s t F _).hom (fusingEnd B h' s t F _).hom _
      (fun D₂ l₂ => if l₂.2.2.state = D₂.2.2.state then
        bondGauge B s t _ h' (D₂.2.2.junction, D₂.2.1.toSigma)
          (⟨l₂.1, l₂.2.1⟩, l₂.2.2.junction) else 0)
      (doubleVec_eq_sum_fusedVec_start B h)
      (fun D₂ l₂ => fusedVec_fusingEnd_comp_adjointHom B h' D₂ l₂) ?_ D D'
  all_goals first
    | (intro e j f
       exact (v.stand_comp_besideHom B _ j f).trans
        (congrArg (fun g => SplittingVertex.stand _ j (f ≫ g)) (congrArg Iso.hom (v.walk_hom B _ _ _).symm)))
    | (intro w al
       refine (v.insMap_comp_visits B h h' al F rfl rfl hza hcross hends hfirst hlast
        (regroupIso s t F hza) rfl (Category.comp_id _).symm _ _ ?_ ?_).trans
          (congrArg (fun g => _ • (g ≫ _)) (congrArg Iso.hom (v.walk_hom B _ _ _).symm))
       · first
          | exact fusingStart_comp_root B h al F i
          | (rw [moveSecond_standSlot_self B h s t F rfl (by simp), decide_eq_false (by simp),
              cond_false, one_smul]
             rfl)
       · first
          | exact comp_fusingEnd_root B h' s t F i'
          | exact comp_fusingEnd_fst B h' s t F i'
          | exact comp_fusingEnd_snd B h' s t F i')

variable {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P} {r : D}

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
  (hxv : Γ.vert x.1 = Γ.vert r)

include hΓ hx0 hxv in
omit [DecidableEq V] [DecidableEq E] in
/-- The chords of a visit do not cross. -/
theorem pairwise_noCross_visit {a z : Stop} {v : Visit a z}
    (hv : v.chords.map (fun c => (c.over, c.src, c.tgt)) = (L.visitPoints x).map
      fun y => (y.2.2.1, stopOf Γ r y, stopOf Γ r (L.chord y))) :
    v.chords.Pairwise Chord.NoCross := by
  let R : Bool × Stop × Stop → Bool × Stop × Stop → Prop := fun c d => c.1 = d.1 →
    (c.2.1.rank ≠ d.2.1.rank ∧ c.2.1.rank ≠ d.2.2.rank ∧ c.2.2.rank ≠ d.2.1.rank ∧
        c.2.2.rank ≠ d.2.2.rank) ∧
      ((c.2.1.rank < d.2.1.rank ↔ d.2.1.rank < c.2.2.rank) ↔
        (c.2.1.rank < d.2.2.rank ↔ d.2.2.rank < c.2.2.rank))
  have h : ((L.visitPoints x).map
      fun y => (y.2.2.1, stopOf Γ r y, stopOf Γ r (L.chord y))).Pairwise R := by
    rw [List.pairwise_map, PlaquetteSystem.visitPoints, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_iterate, List.getElem_iterate]
    rw [List.length_iterate] at hi hj
    intro ho
    change (L.next^[i] x).2.2.1 = (L.next^[j] x).2.2.1 at ho
    have hvi : Γ.vert (L.next^[i] x).1 = Γ.vert r := (L.vert_iterate_of_lt hi).trans hxv
    have hvj : Γ.vert (L.next^[j] x).1 = Γ.vert r := (L.vert_iterate_of_lt hj).trans hxv
    have hne : L.next^[j] x ≠ L.next^[i] x := by
      intro e
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      rw [Function.iterate_add_apply] at e
      have hk := L.side_iterate_of_lt (x := x) (i := k) (by omega) (by omega)
      rw [(L.next_injective.iterate i) e, hx0] at hk
      simp at hk
    have hne' : L.next^[j] x ≠ L.chord (L.next^[i] x) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      rw [add_comm, Function.iterate_add_apply]
      exact L.iterate_next_ne_chord k _
    have nr : ∀ {y y' : Γ.SidePoint L.mid L.corner}, Γ.vert y.1 = Γ.vert r →
        Γ.vert y'.1 = Γ.vert r → y.2.2.1 = y'.2.2.1 → y ≠ y' →
        (stopOf Γ r y).rank ≠ (stopOf Γ r y').rank :=
      fun hy hy' ho hne e => hne (eq_of_stopOf_eq hΓ L hy hy' ho (Stop.rank_injective e))
    have hci := (L.chord_vert (L.next^[i] x)).trans hvi
    have hcj := (L.chord_vert (L.next^[j] x)).trans hvj
    have hsi := L.chord_sheet (L.next^[i] x)
    have hsj := L.chord_sheet (L.next^[j] x)
    refine ⟨⟨nr hvi hvj ho hne.symm, nr hvi hcj (ho.trans hsj.symm) fun e => hne' ?_,
      nr hci hvj (hsi.trans ho) fun e => hne' e.symm,
      nr hci hcj (hsi.trans (ho.trans hsj.symm)) fun e => hne (L.chord.injective e).symm⟩,
      stopOf_rank_noncrossing hΓ L hvi hvj ho.symm hne hne'⟩
    rw [e, L.chord_chord]
  rw [← hv, List.pairwise_map] at h
  exact h

include hΓ hr hin hx hx0 hxv in
omit [DecidableEq V] [DecidableEq E] in
/-- **Two strings on one visit at a splitting vertex fuse.** -/
theorem sum_visitMatrix_mul_eq_of_splitting (s t : M) (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x (y', k') (y, k) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (bondGauge B s t (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (j', k') (i, l')) *
          bondGauge B s t (entryAlong Γ b L x) x.2.2.1 (j, k) (i, l) *
          T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) := by
  obtain ⟨v, hv, hK⟩ := exists_visit_visitMatrix_eq (T := T) (B := B) hΓ hr hin hx hx0 hxv
  have hmem : ∀ c ∈ v.chords, ∃ i, i < L.visitLength x ∧ c.over = (L.next^[i] x).2.2.1 ∧
      c.src = stopOf Γ r (L.next^[i] x) ∧ c.tgt = stopOf Γ r (L.chord (L.next^[i] x)) := by
    intro c hc
    have h : (c.over, c.src, c.tgt) ∈ v.chords.map (fun c => (c.over, c.src, c.tgt)) :=
      List.mem_map_of_mem hc
    rw [hv, PlaquetteSystem.visitPoints] at h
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
  have hxs : stopOf Γ r x = ⟨legOf Γ r x.1, false, x.2.2.2⟩ := by simp [stopOf, hx0]
  have hzs : stopOf Γ r (L.exitPoint x) =
      ⟨legOf Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2⟩ := by
    simp [stopOf, L.exitPoint_side hx0]
  refine sum_visitMatrix_mul_eq_fused hΓ hr hin hx hx0 hxv (isBondGauge_bondGauge B) v.midWalk hK
    (fun F₀ D₁ D₂ => v.pairMatrix_midWalk B _ _ _ (pairwise_noCross_visit hΓ hx0 hxv hv)
      (fun c hc => ?_) (fun c hc he => ?_) (fun c hc he => ?_) F₀ D₁ D₂) y'' y j' j k' k
  all_goals obtain ⟨i, hi, ho, hs, ht⟩ := hmem c hc
  · refine ⟨?_, ?_⟩
    · cases hb : (L.next^[i] x).2.1
      · exact Or.inr (by rw [hs, hsrc i hi hb, Function.iterate_zero_apply, hxs])
      · exact Or.inl (by rw [hs]; simpa [stopOf] using hb)
    · cases hb : (L.chord (L.next^[i] x)).2.1
      · exact Or.inr (by rw [ht, htgt i hi hb, hzs])
      · exact Or.inl (by rw [ht]; simpa [stopOf] using hb)
  · have hb : (L.next^[i] x).2.1 = false := by
      have := congrArg Stop.corner (hs.symm.trans he)
      simpa [stopOf] using this
    rw [ho, hsrc i hi hb, Function.iterate_zero_apply]
  · have hb : (L.chord (L.next^[i] x)).2.1 = false := by
      have := congrArg Stop.corner (ht.symm.trans he)
      simpa [stopOf] using this
    rw [ho, ← L.chord_sheet (L.next^[i] x), htgt i hi hb]

end FusionTheory
