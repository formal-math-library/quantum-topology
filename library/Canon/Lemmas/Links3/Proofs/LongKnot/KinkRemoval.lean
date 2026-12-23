import Canon.Lemmas.Links3.Proofs.LongKnot.CutDiagram
import Canon.Lemmas.Links3.VirtualTangle.Virtualize
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.KinkWindow

/-!
# Removing a kink from a cut knot diagram

A kink next to an end of a cut knot diagram can be taken out.  This is the removal of a kink from
the long knot diagram.

## Main results

* `Published3.Links.CutDiagram.isKinkRemoval`: the removal of a kink in the two records.
* `Published3.Links.CutDiagram.exists_isKinkRemoval`: every such kink can be taken out.
-/

namespace Published3.Links.CutDiagram

open VirtualTangleDiagram Sum

/-- Going straight through the crossing `c` of a cut diagram and along the next edge. -/
def pass (K : Canon.CutDiagram) (c : Fin K.numCrossings) :
    (Fin K.numCrossings × Fin 4) ⊕ Fin 2 → (Fin K.numCrossings × Fin 4) ⊕ Fin 2
  | inl y => if y.1 = c then K.edge (inl (y.1, y.2 + 2)) else inl y
  | inr q => inr q

variable {K K' : Canon.CutDiagram} {c : Fin K.numCrossings} {s : Fin 4}
  {e : Fin K'.numCrossings → Fin K.numCrossings}

/-- The arcs of the long knot diagram of a cut diagram. -/
theorem pair_pointEquiv (x) :
    (toLongKnot K).arcs.pair (pointEquiv K.numCrossings x) = pointEquiv K.numCrossings (K.edge x) :=
  congrArg (fun x => pointEquiv _ (K.edge x)) ((pointEquiv _).symm_apply_apply x)

/-- Going straight through a crossing in the two records. -/
theorem passThrough_pointEquiv (x) : (toLongKnot K).passThrough c (pointEquiv K.numCrossings x) =
    pointEquiv K.numCrossings (pass K c x) := by
  rcases x with ⟨i, p⟩ | q
  · by_cases hi : i = c
    · exact (if_pos hi).trans ((pair_pointEquiv (inl (i, p + 2))).trans
        (congrArg (pointEquiv _) (if_pos hi).symm))
    · exact (if_neg hi).trans (congrArg (pointEquiv K.numCrossings)
        (if_neg hi : pass K c (inl (i, p)) = inl (i, p)).symm)
  · rfl

/-- When a kink is taken out, the new edges run straight through the crossing of the kink. -/
theorem exists_iterate_pass (h : K.IsKinkRemoval K' c s e) (z) :
    ∃ n, (pass K c)^[n] (K.edge (Sum.map (Prod.map e id) id z)) =
      Sum.map (Prod.map e id) id (K'.edge z) := by
  have hpass (p : Fin 4) : pass K c (inl (c, p)) = K.edge (inl (c, p + 2)) := if_pos rfl
  have hs : ∀ s : Fin 4, s + 1 + 2 = s + 3 ∧ s + 2 + 2 = s ∧ s + 3 + 2 = s + 1 := by decide
  have hloop : K.edge (inl (c, s + 1)) = inl (c, s) := by rw [← h.loop, K.edge_edge]
  have hend : K.edge (inl (c, s + 2)) = inr 1 := by rw [← h.end_one, K.edge_edge]
  have h1 : ∃ n, (pass K c)^[n] (K.edge (Sum.map (Prod.map e id) id z)) =
      Sum.elim (fun y => inl (e y.1, y.2)) ![inr 0, inl (c, s + 3)] (K'.edge z) := by
    rw [← h.edge_lift]
    match z with
    | inl y => exact ⟨0, rfl⟩
    | inr 0 => exact ⟨0, rfl⟩
    | inr 1 =>
      refine ⟨2, ?_⟩
      simp [h.end_one, hpass, hs, h.loop]
  obtain ⟨n, hn⟩ := h1
  revert hn
  match K'.edge z with
  | inl y => exact fun hn => ⟨n, hn⟩
  | inr 0 => exact fun hn => ⟨n, hn⟩
  | inr 1 =>
    refine fun hn => ⟨2 + n, ?_⟩
    rw [Function.iterate_add_apply, hn]
    simp [hpass, hs, hloop, hend]

/-- **The removal of a kink** next to the second end of a cut diagram is the removal of a kink from
the long knot diagram. -/
theorem isKinkRemoval (h : K.IsKinkRemoval K' c s e) :
    (toLongKnot K).IsKinkRemoval ⟨c, s⟩ (toLongKnot K').toVirtualTangleDiagram := by
  have hloop : K.edge (inl (c, s + 1)) = inl (c, s) := by rw [← h.loop, K.edge_edge]
  refine ⟨(pair_pointEquiv (inl (c, s + 1))).trans (congrArg (pointEquiv _) hloop),
    isIso_virtualize h.injective h.mem_range ?_ (fun x => ?_) fun _ => rfl⟩
  · exact ((skeleton_loops_eq_zero_iff _).1
      ((congrArg _ (skeleton_virtualize (D := toTangle K) (c := c))).trans
        (toLongKnot K).skeleton_loops)).1.symm
  obtain ⟨z, rfl⟩ := (pointEquiv _).surjective x
  obtain ⟨n, hn⟩ := exists_iterate_pass h z
  have h1 := Function.Semiconj.iterate_right (f := pointEquiv K.numCrossings)
    (fun x => (passThrough_pointEquiv (c := c) x).symm) n
  have h2 (z) : mapEnd e (pointEquiv K'.numCrossings z) =
      pointEquiv K.numCrossings (Sum.map (Prod.map e id) id z) := by
    rcases z with y | q <;> rfl
  exact ⟨n, (congrArg _ ((congrArg _ (h2 z)).trans (pair_pointEquiv _))).trans
    ((h1 _).symm.trans ((congrArg _ hn).trans ((h2 _).symm.trans
      (congrArg _ (pair_pointEquiv z).symm))))⟩

/-- A map that respects two pairs of maps respects the equivalences that these generate. -/
theorem generatedSetoid_map {α β : Type*} {f g : α → α} {f' g' : β → β} {T : α → β}
    (hf : ∀ x, Canon.generatedSetoid f' g' (T x) (T (f x)))
    (hg : ∀ x, Canon.generatedSetoid f' g' (T x) (T (g x))) {x y : α}
    (h : Canon.generatedSetoid f g x y) : Canon.generatedSetoid f' g' (T x) (T y) := by
  induction h with
  | rel x y h => exact h.elim (fun h => h ▸ hf x) fun h => h ▸ hg x
  | refl x => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

/-- **Every kink next to the second end can be taken out** of a cut diagram.  So the official
removals of such a kink are the records of the diagram that the proofs obtain. -/
theorem exists_isKinkRemoval (hl : K.edge (inl (c, s)) = inl (c, s + 1))
    (h1 : K.edge (inr 1) = inl (c, s + 2)) :
    ∃ (K' : Canon.CutDiagram) (e : Fin K'.numCrossings → Fin K.numCrossings),
      K.IsKinkRemoval K' c s e := by
  have hs : ∀ s r : Fin 4, r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3 := by decide
  have hs' : ∀ s : Fin 4, s + 3 ≠ s ∧ s + 3 ≠ s + 1 ∧ s + 3 ≠ s + 2 := by decide
  have hl' : K.edge (inl (c, s + 1)) = inl (c, s) := by rw [← hl, K.edge_edge]
  have h1' : K.edge (inl (c, s + 2)) = inr 1 := by rw [← h1, K.edge_edge]
  let m := Fintype.card {x // x ≠ c}
  let e : Fin m → Fin K.numCrossings := fun i => ((Fintype.equivFin _).symm i).1
  have he : Function.Injective e := Subtype.val_injective.comp (Equiv.injective _)
  have hec (i) : e i ≠ c := ((Fintype.equivFin {x // x ≠ c}).symm i).2
  have hr (x) (hx : x ≠ c) : ∃ i, e i = x :=
    ⟨Fintype.equivFin _ ⟨x, hx⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩
  -- the places of the new slots and ends in the old diagram
  let L : (Fin m × Fin 4) ⊕ Fin 2 → (Fin K.numCrossings × Fin 4) ⊕ Fin 2 :=
    Sum.elim (fun y => inl (e y.1, y.2)) ![inr 0, inl (c, s + 3)]
  let A : Set ((Fin K.numCrossings × Fin 4) ⊕ Fin 2) :=
    {inr 1, inl (c, s), inl (c, s + 1), inl (c, s + 2)}
  have hL : Function.Injective L := by
    rintro (⟨i, r⟩ | q) (⟨i', r'⟩ | q') h
    · obtain ⟨h, rfl⟩ := Prod.ext_iff.1 (inl_injective h)
      obtain rfl := he h
      rfl
    · fin_cases q'
      · exact nomatch h
      · exact absurd (congrArg Prod.fst (inl_injective h)) (hec i)
    · fin_cases q
      · exact nomatch h
      · exact absurd (congrArg Prod.fst (inl_injective h)).symm (hec i')
    · fin_cases q <;> fin_cases q' <;> first | rfl | exact nomatch h
  have hrange (x) : (∃ z, L z = x) ↔ x ∉ A := by
    constructor
    · rintro ⟨⟨i, r⟩ | q, rfl⟩
      · simp [L, A, hec]
      · fin_cases q <;> simp [L, A, hs']
    · rcases x with ⟨x, r⟩ | q
      · intro h
        by_cases hx : x = c
        · subst hx
          refine ⟨inr 1, ?_⟩
          rcases hs s r with rfl | rfl | rfl | rfl
          · simp [A] at h
          · simp [A] at h
          · simp [A] at h
          · rfl
        · obtain ⟨i, rfl⟩ := hr x hx
          exact ⟨inl (i, r), rfl⟩
      · fin_cases q
        · exact fun _ => ⟨inr 0, rfl⟩
        · simp [A]
  have hA (x) : K.edge x ∈ A ↔ x ∈ A := by
    have h (x) (hx : x ∈ A) : K.edge x ∈ A := by
      rcases hx with rfl | rfl | rfl | rfl <;> simp [A, h1, hl, hl', h1']
    exact ⟨fun hx => K.edge_edge x ▸ h _ hx, h x⟩
  have hf (z) : ∃ w, L w = K.edge (L z) :=
    (hrange _).2 fun h => (hrange _).1 ⟨z, rfl⟩ ((hA _).1 h)
  choose f hf using hf
  have hff (z) : f (f z) = z := hL (by rw [hf, hf, K.edge_edge])
  refine ⟨⟨m, Function.Involutive.toPerm f hff, hff, fun z hz => K.edge_ne (L z) ?_, fun z => ?_⟩,
    e, ⟨hl, h1, he, fun x => ⟨?_, hr x⟩, fun z => (hf z).symm⟩⟩
  · exact (hf z).symm.trans (congrArg L hz)
  · -- the new place of a slot or end; the kink shrinks to the second end
    classical
    let T (x) : (Fin m × Fin 4) ⊕ Fin 2 := if h : ∃ z, L z = x then h.choose else inr 1
    have hTL (z) : T (L z) = z :=
      (dif_pos ⟨z, rfl⟩).trans (hL (⟨z, rfl⟩ : ∃ w, L w = L z).choose_spec)
    have hTA (x) (hx : x ∈ A) : T x = inr 1 := dif_neg fun h => (hrange x).1 h hx
    have hTc (r) : T (inl (c, r)) = inr 1 := by
      rcases hs s r with rfl | rfl | rfl | rfl
      · exact hTA _ (by simp [A])
      · exact hTA _ (by simp [A])
      · exact hTA _ (by simp [A])
      · exact hTL (inr 1)
    have hT (x y) := generatedSetoid_map (x := x) (y := y) (f := K.edge)
      (g := Sum.map (fun y : Fin K.numCrossings × Fin 4 => (y.1, y.2 + 2)) id)
      (f' := Function.Involutive.toPerm f hff)
      (g' := Sum.map (fun y : Fin m × Fin 4 => (y.1, y.2 + 2)) id) (T := T)
      (fun x => ?_) fun x => ?_
    · refine (K.connected (L z)).imp (fun h => ?_) fun h => ?_
      · have h := hT _ _ h
        rwa [hTL z, show T (inr 0) = inr 0 from hTL (inr 0)] at h
      · have h := hT _ _ h
        rwa [hTL z, hTA (inr 1) (Or.inl rfl)] at h
    · by_cases hx : x ∈ A
      · rw [hTA x hx, hTA _ ((hA x).2 hx)]
      · obtain ⟨z, rfl⟩ := (hrange x).2 hx
        rw [← hf, hTL, hTL]
        exact .rel _ _ (.inl rfl)
    · rcases x with ⟨x, r⟩ | q
      · by_cases hx : x = c
        · subst hx
          rw [Sum.map_inl, hTc, hTc]
        · obtain ⟨i, rfl⟩ := hr x hx
          rw [Sum.map_inl, show T (inl (e i, r)) = inl (i, r) from hTL (inl (i, r)),
            show T (inl (e i, r + 2)) = inl (i, r + 2) from hTL (inl (i, r + 2))]
          exact .rel _ _ (.inr rfl)
      · exact .refl _
  · rintro ⟨i, rfl⟩
    exact hec i

end Published3.Links.CutDiagram
