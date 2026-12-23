/-
The relation STU for numbered Jacobi diagrams and for diagrams with lists of legs.
-/
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Links2.Proofs.Jacobi.Matching

/-!
# Merging and exchanging neighbouring points of the skeleton

The two operations of the relation STU are the same for the numbered Jacobi diagrams of the proofs
and for the official diagrams, with lists of legs.

## Main statements

* `Published2.Links.Jacobi.Matching.swapPoints`: exchanging two neighbouring points.
* `Published2.Links.Jacobi.Matching.mergePoints`: merging two neighbouring points.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

/-- A bijection of half-edges that respects a bijection of the trivalent vertices also comes from
one of the univalent vertices. -/
theorem exists_eq_halfEdgeEquiv {V W L M : Type*} (E : HalfEdge V L ≃ HalfEdge W M) (σ : V ≃ W)
    (h : ∀ v i, E (.inl (v, i)) = .inl (σ v, i)) : ∃ g : L ≃ M, ∀ a, E a = halfEdgeEquiv σ g a := by
  have hg : ∀ l, ∃ m, E (.inr l) = .inr m := fun l => by
    rcases e : E (.inr l) with ⟨w, i⟩ | m
    · rw [← σ.apply_symm_apply w, ← h] at e
      cases E.injective e
    · exact ⟨m, rfl⟩
  choose g hg using hg
  refine ⟨.ofBijective g ⟨fun l l' e => ?_, fun m => ?_⟩, ?_⟩
  · exact Sum.inr_injective (E.injective (by rw [hg, hg, e]))
  · obtain ⟨⟨v, i⟩ | l, e⟩ := E.surjective (.inr m)
    · rw [h] at e
      cases e
    · exact ⟨l, Sum.inr_injective ((hg l).symm.trans e)⟩
  · rintro (⟨v, i⟩ | l)
    · exact h v i
    · exact hg l

namespace Matching

variable {X : Skeleton} {C : Type} {T : TangleDiagram (X.Component ⊕ C)} {D : JacobiDiagram X C}

/-- A matching given by a bijection of the half-edges. -/
theorem nonempty_of_equiv (E : HalfEdge T.V T.L ≃ D.Ends) (σ : T.V ≃ Fin D.numVertices)
    (hσ : ∀ v i, E (.inl (v, i)) = .inl (σ v, i)) (hm : ∀ a, D.mate (E a) = E (T.graph.pair a))
    (hp : ∀ x, (T.legs (.inl x)).map (fun l => E (.inr l)) = List.ofFn fun p => pointEnd x p)
    (hc : ∀ c, ∀ l ∈ T.legs (.inr c), ∃ j, E (.inr l) = legEnd j ∧ D.colour j = c) :
    Nonempty (Matching T D) := by
  obtain ⟨g, hg⟩ := exists_eq_halfEdgeEquiv E σ hσ
  refine ⟨⟨σ, g, fun a => by rw [← hg, ← hg, hm], fun x => ?_, fun j => ?_⟩⟩
  · refine List.map_injective_iff.2 (Sum.inr_injective (α := Fin D.numVertices × Fin 3)) ?_
    rw [List.map_map, List.map_ofFn]
    exact (List.map_congr_left fun l _ => (hg _).symm).trans (hp x)
  · obtain ⟨x | c, h⟩ := T.legs_cover (g.symm (.inr j))
    · have := List.mem_map_of_mem (f := fun l => E (.inr l)) h
      rw [hp, hg] at this
      simp at this
    · obtain ⟨i, hi, rfl⟩ := hc c _ h
      rw [hg] at hi
      obtain rfl : j = i := by simpa using hi
      exact h

theorem leg_getElem (m : Matching T D) (x : X.Component) {i : ℕ}
    (h : i < (T.legs (.inl x)).length) :
    m.leg (T.legs (.inl x))[i] = .inl ⟨x, ⟨i, m.length_legs x ▸ h⟩⟩ := by
  have := List.getElem_of_eq (m.point x) (i := i) (by simpa using h)
  rwa [List.getElem_map, List.getElem_ofFn] at this

theorem map_inr_leg (m : Matching T D) (x : X.Component) :
    (T.legs (.inl x)).map (fun l => (.inr (m.leg l) : D.Ends)) =
      List.ofFn fun p => pointEnd x p := by
  refine (List.map_map (f := m.leg) (g := Sum.inr)).symm.trans ?_
  rw [m.point, List.map_ofFn]
  rfl

theorem exists_leg_eq_inr (m : Matching T D) {c : C} {l : T.L} (h : l ∈ T.legs (.inr c)) :
    ∃ j, m.leg l = .inr j ∧ D.colour j = c := by
  have h := m.mem_legs.1 h
  rcases hl : m.leg l with a | j
  · rw [hl] at h
    cases h
  · rw [hl] at h
    exact ⟨j, rfl, Sum.inr_injective h⟩

variable {x : X.Component} {l₁ l₂ : List T.L} {p q : T.L}

theorem lt_numPoints (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    l₁.length + 1 < D.numPoints x := by
  rw [← m.length_legs, hl]
  simp

theorem leg_fst (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    m.leg p = .inl ⟨x, ⟨l₁.length, by have := m.lt_numPoints hl; omega⟩⟩ := by
  have h : l₁.length < (T.legs (.inl x)).length := by simp [hl]
  rw [← m.leg_getElem x h]
  simp [hl]

theorem leg_snd (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    m.leg q = .inl ⟨x, ⟨l₁.length + 1, m.lt_numPoints hl⟩⟩ := by
  have h : l₁.length + 1 < (T.legs (.inl x)).length := by simp [hl]
  rw [← m.leg_getElem x h]
  simp [hl]

/-- Exchanging two neighbouring univalent vertices in the list of a component of the skeleton is
exchanging two neighbouring points. -/
theorem swapPoints (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    Nonempty (Matching (T.permLegs (Equiv.swap p q))
      (D.swapPoints x l₁.length (m.lt_numPoints hl))) := by
  set g : Equiv.Perm D.Ends := Equiv.swap (.inr (m.leg p)) (.inr (m.leg q)) with hg
  have hD : D.swapPoints x l₁.length (m.lt_numPoints hl) = D.rewire g := by
    rw [hg, m.leg_fst hl, m.leg_snd hl]
    rfl
  have hf : Function.Injective fun l => (.inr (m.leg l) : D.Ends) :=
    Sum.inr_injective.comp m.leg.injective
  have hgl : ∀ l, g (.inr (m.leg l)) = .inr (m.leg (Equiv.swap p q l)) := fun l =>
    hf.swap_apply p q l
  have hgv : ∀ a, g (.inl a) = .inl a := fun a =>
    Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
  rw [hD]
  refine nonempty_of_equiv (D := D.rewire g) ((halfEdgeEquiv m.vertex m.leg).trans g) m.vertex
    (fun v i => ?_) (fun a => ?_) (fun y => ?_) fun c l h => ?_
  · exact hgv _
  · exact (rewire_mate D g _).trans (congrArg g (m.mate_apply a))
  · refine (List.map_map ..).trans (Eq.trans (List.map_congr_left fun l _ => ?_) (m.map_inr_leg y))
    exact (hgl _).trans (by rw [Equiv.swap_apply_self])
  · obtain ⟨l, h', rfl⟩ := List.mem_map.1 h
    obtain ⟨j, hj, hc⟩ := m.exists_leg_eq_inr h'
    exact ⟨j, (hgl _).trans (congrArg Sum.inr
      ((congrArg m.leg (Equiv.swap_apply_self p q l)).trans hj)), hc⟩

/-- The half-edges of a diagram in which two univalent vertices are merged. -/
theorem exists_equiv_fuse (m : Matching T D) (hpq : p ≠ q) {D' : JacobiDiagram X C}
    {f : D.Ends ⊕ Fin 2 → D'.Ends} (hf : Function.Bijective f)
    (hm : ∀ e, D'.mate (f e) = f (Sum.map D.mate Fin.rev e)) :
    ∃ E : HalfEdge (Option T.V) {l : T.L // l ≠ q} ≃ D'.Ends,
      (∀ a, D'.mate (E a) = E ((T.fuse p q hpq).graph.pair a)) ∧
      (∀ v i, E (.inl (some v, i)) = f (.inl (vertexEnd (m.vertex v) i))) ∧
      E (.inl (none, 0)) = f (.inr 0) ∧ E (.inl (none, 1)) = f (.inl (.inr (m.leg q))) ∧
      E (.inl (none, 2)) = f (.inl (.inr (m.leg p))) ∧ E (.inr ⟨p, hpq⟩) = f (.inr 1) ∧
      ∀ l hq, l ≠ p → E (.inr ⟨l, hq⟩) = f (.inl (.inr (m.leg l))) := by
  let H := halfEdgeEquiv m.vertex m.leg
  obtain ⟨E, hE⟩ : ∃ E : HalfEdge (Option T.V) {l : T.L // l ≠ q} ≃ D'.Ends, ∀ a,
      E (Diagram.fuseEquiv p q hpq a) = f (Sum.map H id a) :=
    ⟨(Diagram.fuseEquiv p q hpq).symm.trans ((H.sumCongr (Equiv.refl _)).trans
      (.ofBijective f hf)), fun a => by
        rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl⟩
  refine ⟨E, fun a => ?_, fun v i => hE (.inl (.inl (v, i))), ?_, ?_, ?_, ?_, fun l hq hp => ?_⟩
  · obtain ⟨a, rfl⟩ := (Diagram.fuseEquiv p q hpq).surjective a
    have e : (T.fuse p q hpq).graph.pair (Diagram.fuseEquiv p q hpq a) =
        Diagram.fuseEquiv p q hpq (Equiv.sumCongr T.graph.pair (Equiv.swap 0 1) a) := by
      unfold fuse
      dsimp only
      rw [Diagram.ofPerm_pair_apply]
    refine (congrArg _ (hE a)).trans ((hm _).trans
      (Eq.trans (congrArg _ ?_) ((hE _).symm.trans (congrArg E e.symm))))
    rcases a with a | a
    · exact congrArg Sum.inl (m.mate_apply a)
    · exact congrArg Sum.inr (by fin_cases a <;> rfl)
  · rw [← Diagram.fuseEquiv_inr_zero p q hpq, hE]
    rfl
  · rw [← Diagram.fuseEquiv_inl_inr_right p q hpq, hE]
    rfl
  · rw [← Diagram.fuseEquiv_inl_inr_left p q hpq, hE]
    rfl
  · rw [← Diagram.fuseEquiv_inr_one p q hpq, hE]
    rfl
  · rw [← Diagram.fuseEquiv_inl_inr_of_ne p q hpq hq hp, hE]
    rfl

/-- The list of a site that has neither of the two merged univalent vertices. -/
theorem map_filterMap_ne {α : Type*} {f : {l : T.L // l ≠ q} → α} {g : T.L → α}
    (h : ∀ l hq, l ≠ p → f ⟨l, hq⟩ = g l) {L : List T.L} (hp : p ∉ L) (hq : q ∉ L) :
    (L.filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : T.L // l ≠ q}) else none).map f =
      L.map g := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.mem_cons, not_or] at hp hq
    rw [List.filterMap_cons, dif_pos (Ne.symm hq.1), List.map_cons, List.map_cons,
      ih hp.2 hq.2, h l (Ne.symm hq.1) (Ne.symm hp.1)]

/-- Merging two neighbouring univalent vertices in the list of a component of the skeleton is
merging two neighbouring points. -/
theorem mergePoints (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) (hpq : p ≠ q) :
    Nonempty (Matching (T.fuse p q hpq) (D.mergePoints x l₁.length (m.lt_numPoints hl))) := by
  have hi := m.lt_numPoints hl
  let D' := D.mergePoints x l₁.length hi
  let f : D.Ends ⊕ Fin 2 → D'.Ends := D.mergeEnd x l₁.length hi
  obtain ⟨E, hE, hv, h₀, h₁, h₂, hp, hl'⟩ := m.exists_equiv_fuse (D' := D') hpq (f := f)
    (D.mergeEnd_bijective x l₁.length hi) (D.mate_mergePoints x l₁.length hi)
  have hpt : ∀ y, ((T.legs (.inl y)).filterMap fun l =>
      if h : l ≠ q then some (⟨l, h⟩ : {l : T.L // l ≠ q}) else none).map (fun l => E (.inr l)) =
        List.ofFn fun j => (pointEnd y j : D'.Ends) := fun y => by
    have hk : D'.numPoints y = if y = x then D.numPoints y - 1 else D.numPoints y := rfl
    by_cases hy : y = x
    · subst hy
      have hnd := T.legs_nodup (.inl y)
      rw [hl, List.nodup_append, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨-, ⟨⟨-, hp₂⟩, hq₂, -⟩, hd⟩ := hnd
      have hp₁ : p ∉ l₁ := fun h => hd p h p (by simp) rfl
      have hq₁ : q ∉ l₁ := fun h => hd q h q (by simp) rfl
      rw [hl, List.filterMap_append, List.filterMap_cons, dif_pos hpq, List.filterMap_cons,
        dif_neg (by simp), List.map_append, List.map_cons, map_filterMap_ne hl' hp₁ hq₁,
        map_filterMap_ne hl' hp₂ hq₂, hp]
      have hlen := congrArg List.length hl
      rw [m.length_legs] at hlen
      refine List.ext_getElem (by simp [hk, hlen, add_assoc]) fun i h h' => endVal_injective ?_
      rw [List.getElem_ofFn]
      rcases lt_trichotomy i l₁.length with hi' | rfl | hi'
      · have e := m.leg_getElem y (i := i) (by rw [hl]; simp; omega)
        simp only [hl, List.getElem_append_left hi'] at e
        rw [List.getElem_append_left (by simpa using hi'), List.getElem_map, e]
        simp [f, mergeEnd, hi'.ne, (Nat.lt_succ_of_lt hi').ne, (Nat.lt_succ_of_lt hi').not_gt]
        rfl
      · rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero]
        rfl
      · obtain ⟨j, rfl⟩ : ∃ j, i = l₁.length + (j + 1) := ⟨i - l₁.length - 1, by omega⟩
        have e := m.leg_getElem y (i := l₁.length + (j + 2)) (by simp [hl] at h ⊢; omega)
        simp only [hl] at e
        rw [List.getElem_append_right (by omega)] at e
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_cons_succ,
          List.getElem_map] at e ⊢
        rw [e]
        simp [f, mergeEnd]
        rfl
    · have hs : ∀ l ∈ T.legs (.inl x), l ∉ T.legs (.inl y) := fun l h h' =>
        T.legs_disjoint _ _ (by simpa using hy) h' h
      rw [map_filterMap_ne hl' (hs p (by simp [hl])) (hs q (by simp [hl]))]
      refine List.ext_getElem (by simp [m.length_legs, hy, hk]) fun i h h' => endVal_injective ?_
      simp only [List.getElem_map, List.getElem_ofFn, m.leg_getElem]
      simp [f, mergeEnd, hy]
      rfl
  refine nonempty_of_equiv (T := T.fuse p q hpq) (D := D') E ((Equiv.optionCongr m.vertex).trans
    finSuccEquivLast.symm) (fun v i => ?_) hE hpt fun c l h => ?_
  · rcases v with _ | v
    · rw [m.leg_snd hl] at h₁
      rw [m.leg_fst hl] at h₂
      fin_cases i
      exacts [h₀, h₁.trans ((dif_neg (by simp)).trans (dif_pos ⟨rfl, rfl⟩)),
        h₂.trans (dif_pos ⟨rfl, rfl⟩)]
    · exact (hv v i).trans (congrArg (fun w => Sum.inl (w, i))
        (finSuccEquivLast_symm_some (m.vertex v)).symm)
  · obtain ⟨l', h', e⟩ := List.mem_filterMap.1 h
    have hq : l' ≠ q := fun hq => by simp [hq] at e
    rw [dif_pos hq] at e
    cases e
    obtain ⟨j, hj, rfl⟩ := m.exists_leg_eq_inr h'
    have hp : l' ≠ p := fun hp => by
      rw [hp, m.leg_fst hl] at hj
      cases hj
    exact ⟨j, (hl' l' hq hp).trans (by rw [hj]; rfl), rfl⟩

end Matching

end Published2.Links.Jacobi
