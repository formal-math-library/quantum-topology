/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.CutSide
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.IsRowWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Numbers

/-!
# A triangle of a row cut in halves

The triangles of a region are numbered in rows, on both sides of strips.  An invariant weight of
these rows gives the same state sum if a triangle is cut in halves on both sides of a strip.

## Main results

* `FurtherTheorems.GraphHQFT.isRows_cutRow`: the new rows have no repetitions.
* `FurtherTheorems.GraphHQFT.Region.isOutgoing_cutRow`: the signs of their triangles.
* `FurtherTheorems.GraphHQFT.Region.sum_cutRow`: the state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT.StateSum DefectTQFT
  FieldTheoryResults.DeltaSurface
open FurtherTheory.GraphHQFT (Step IsRowWeight)

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Rows

variable {J H : Type*} {row : H → List (Bool × (Bool → J))} {h : H}
  {l l' : List (Bool × (Bool → J))} {c : Bool → J} {front : Bool} (hr : IsRows row)
  (e : row h = l ++ (front, c) :: l')

theorem keep_of_notMem {i : J} (hi : i ∉ range c) : keep c i = .inl ⟨i, hi⟩ := dif_pos hi

include hr e

/-- The other triangles of a row are not the one that is cut. -/
theorem IsRows.notMem_range {t : Bool × (Bool → J)} (ht : t ∈ l ∨ t ∈ l') (o : Bool) :
    t.2 o ∉ range c := by
  have hn := hr.nodup h
  rw [e, List.flatMap_append, List.flatMap_cons, List.nodup_append', List.nodup_append'] at hn
  obtain ⟨-, ⟨-, -, h₂⟩, h₁⟩ := hn
  have hc : ∀ o, c o ∈ [c true, c false] := by simp
  have ho : t.2 o ∈ [t.2 true, t.2 false] := by cases o <;> simp
  rintro ⟨o', ho'⟩
  rcases ht with ht | ht
  · exact h₁ (List.mem_flatMap.2 ⟨t, ht, ho⟩) (List.mem_append_left _ (ho' ▸ hc o'))
  · exact h₂ (ho' ▸ hc o') (List.mem_flatMap.2 ⟨t, ht, ho⟩)

theorem IsRows.notMem_range_of_ne {h' : H} (hh : h' ≠ h) {t : Bool × (Bool → J)}
    (ht : t ∈ row h') (o : Bool) : t.2 o ∉ range c := by
  rintro ⟨o', ho'⟩
  exact hr.ne hh t ht (front, c) (e ▸ by simp) o o' ho'.symm

/-- **The triangles of the new rows.** -/
theorem exists_of_mem_cutRow [DecidableEq H] {h' : H} {t}
    (ht : t ∈ cutRow c front row h l l' h') :
    (∃ s ∈ row h', ∃ hs : ∀ o, s.2 o ∉ range c, t = (s.1, fun o => .inl ⟨s.2 o, hs o⟩)) ∨
      h' = h ∧ ∃ b, t = (front, fun o => .inr (o, b)) := by
  have key : ∀ s : Bool × (Bool → J), s ∈ row h' → (∀ o, s.2 o ∉ range c) →
      t = (s.1, fun o => keep c (s.2 o)) → ∃ s ∈ row h', ∃ hs : ∀ o, s.2 o ∉ range c,
        t = (s.1, fun o => .inl ⟨s.2 o, hs o⟩) := fun s hs hs' ht =>
    ⟨s, hs, hs', ht.trans (Prod.ext rfl (funext fun o => keep_of_notMem (hs' o)))⟩
  by_cases hh : h' = h
  · subst hh
    rw [cutRow, update_self, List.mem_append, List.mem_cons, List.mem_cons, List.mem_map,
      List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | rfl | rfl | ⟨s, hs, rfl⟩
    · exact .inl (key s (e ▸ by simp [hs]) (hr.notMem_range e (.inl hs)) rfl)
    · exact .inr ⟨rfl, _, rfl⟩
    · exact .inr ⟨rfl, _, rfl⟩
    · exact .inl (key s (e ▸ by simp [hs]) (hr.notMem_range e (.inr hs)) rfl)
  · rw [cutRow, update_of_ne hh, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact .inl (key s hs (hr.notMem_range_of_ne e hh hs) rfl)

/-- The labels and states of the new rows. -/
theorem map_cutRow [DecidableEq H] {A : Type*} (L : J → Fin 3 → A) (S : J → ℕ)
    (L' : Bool × Bool → Fin 3 → A) (S' : Bool × Bool → ℕ) :
    let f (t : Bool × (Bool → J)) : Step A := ⟨t.1, fun o => L (t.2 o), fun o => S (t.2 o)⟩
    (fun h' => (cutRow c front row h l l' h').map fun t =>
      (⟨t.1, fun o => Sum.elim (fun i => L i.1) L' (t.2 o),
        fun o => Sum.elim (fun i => S i.1) S' (t.2 o)⟩ : Step A)) =
      update (fun h' => (row h').map f) h (l.map f ++
        ⟨front, fun o => L' (o, front), fun o => S' (o, front)⟩ ::
          ⟨front, fun o => L' (o, !front), fun o => S' (o, !front)⟩ :: l'.map f) := by
  intro f
  have key : ∀ r : List (Bool × (Bool → J)), (∀ t ∈ r, ∀ o, t.2 o ∉ range c) →
      (r.map fun t => (t.1, fun o => keep c (t.2 o))).map (fun t =>
        (⟨t.1, fun o => Sum.elim (fun i => L i.1) L' (t.2 o),
          fun o => Sum.elim (fun i => S i.1) S' (t.2 o)⟩ : Step A)) = r.map f := fun r hr' => by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [comp_apply, keep_of_notMem (hr' t ht _), Sum.elim_inl, f]
  refine eq_update_iff.2 ⟨?_, fun h' hh => ?_⟩
  · rw [cutRow, update_self, List.map_append, List.map_cons, List.map_cons,
      key l fun t ht => hr.notMem_range e (.inl ht), key l' fun t ht => hr.notMem_range e (.inr ht)]
    rfl
  · rw [cutRow, update_of_ne hh]
    exact key _ fun t ht => hr.notMem_range_of_ne e hh ht

/-- **Rows where a triangle is cut in halves** have no repetitions. -/
theorem isRows_cutRow [DecidableEq H] : IsRows (cutRow c front row h l l') := by
  have hk : ∀ {i j : J}, i ∉ range c → j ∉ range c → keep c i = keep c j → i = j :=
    fun hi hj h => by
      rw [keep_of_notMem hi, keep_of_notMem hj] at h
      exact congrArg Subtype.val (Sum.inl.inj h)
  have hf : ∀ r : List (Bool × (Bool → J)), (∀ t ∈ r, ∀ o, t.2 o ∉ range c) →
      (r.flatMap fun t => [t.2 true, t.2 false]).Nodup →
        ((r.map fun t => (t.1, fun o => keep c (t.2 o))).flatMap
          fun t => [t.2 true, t.2 false]).Nodup := fun r h h' => by
    have hm : ∀ i ∈ r.flatMap fun t => [t.2 true, t.2 false], i ∉ range c := fun i hi => by
      obtain ⟨t, ht, hi⟩ := List.mem_flatMap.1 hi
      rcases List.mem_pair.1 hi with rfl | rfl
      exacts [h t ht _, h t ht _]
    rw [List.flatMap_map]
    refine Eq.mp (congrArg List.Nodup ?_) (h'.map_on fun i hi j hj => hk (hm i hi) (hm j hj))
    exact List.map_flatMap ..
  refine ⟨fun h' => ?_, fun {h₁ h₂} hh t ht t' ht' o o' => ?_⟩
  · by_cases hh : h' = h
    · subst hh
      have hn := hr.nodup h'
      rw [e, List.flatMap_append, List.flatMap_cons] at hn
      have hn' := hf (l ++ l') (fun t ht => hr.notMem_range e (List.mem_append.1 ht)) (by
        rw [List.flatMap_append]
        exact hn.sublist ((List.Sublist.refl _).append (List.sublist_append_right _ _)))
      rw [List.map_append, List.flatMap_append] at hn'
      rw [cutRow, update_self, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
        ← List.append_assoc [_, _]]
      refine (List.perm_append_comm_assoc _ _ _).nodup_iff.2 (List.Nodup.append ?_ hn' ?_)
      · cases front <;> simp
      · intro i hi hi'
        rw [← List.flatMap_append, ← List.map_append, List.mem_flatMap] at hi'
        obtain ⟨_, h₁, hi'⟩ := hi'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h₁
        have ht' := hr.notMem_range e (List.mem_append.1 ht)
        simp only [keep_of_notMem (ht' _), List.mem_pair] at hi'
        rcases hi' with rfl | rfl <;> simp at hi
    · rw [cutRow, update_of_ne hh]
      exact hf _ (fun t ht => hr.notMem_range_of_ne e hh ht) (hr.nodup h')
  · rcases exists_of_mem_cutRow hr e ht with ⟨s, hs, hs', rfl⟩ | ⟨rfl, b, rfl⟩ <;>
      rcases exists_of_mem_cutRow hr e ht' with ⟨u, hu, hu', rfl⟩ | ⟨rfl, b', rfl⟩
    · exact fun h => hr.ne hh s hs u hu o o' (congrArg Subtype.val (Sum.inl.inj h))
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact (hh rfl).elim

end Rows

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {H : Type*} {K : (H → List (Step R.Label)) → k} [DecidableEq H]
  {row : H → List (Bool × (Bool → P.Index))} {h : H} {l l' : List (Bool × (Bool → P.Index))}
  {c : Bool → P.Index} {front : Bool}

/-- **The signs of the triangles**, where one of a row is cut in halves. -/
theorem isOutgoing_cutRow (hP : P.IsRegular) (hr : IsRows row) (e : row h = l ++ (front, c) :: l')
    (hc : P.IsPair c front)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph)
    (hb : ∀ h, ∀ t ∈ row h, ∀ o, P.IsOutgoing φ (t.2 o) !o) :
    ∀ h', ∀ t ∈ cutRow c front row h l l' h', ∀ o, (P.cut c front).IsOutgoing φ (t.2 o) !o := by
  intro h' t ht o
  rcases exists_of_mem_cutRow hr e ht with ⟨s, hs, hs', rfl⟩ | ⟨rfl, b, rfl⟩
  · exact isOutgoing_cut_inl hP hc hm (hb h' s hs o)
  · exact isOutgoing_cut hP hc hm (hb h' (front, c) (e ▸ by simp) o) b

/-- **A triangle cut in halves on both sides of a strip.** -/
theorem sum_cutRow [Nonempty R.Label] (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hK : IsRowWeight R K) (hr : IsRows row)
    (e : row h = l ++ (front, c) :: l') (hb : P.IsOutgoing φ (c true) false)
    (hc : P.IsPair c front) (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph)
    (hl : ∀ t ∈ l.getLast?, ∀ o, P.face (t.2 o) (sideMiddlePoint (bif t.1 then 2 else 0)) =
      P.face (c o) (sideMiddlePoint 1)) :
    (P.cut c front).sum φ R ((P.cut c front).rowWeight K (cutRow c front row h l l')) =
      P.sum φ R (P.rowWeight K row) := by
  obtain rfl : ‹DecidableEq H› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  choose δ hδ using hP.exists_isSideDegree φ
  obtain ⟨g₀, hg₀⟩ := (isRegular_cut hP hc hm).exists_isSideDegree φ (.inr (true, false))
    (cutSide front)
  have hg₁ : P.IsSideDegree φ (c true) (cutSide front)
      (δ (c true) (cutSide front) * g₀⁻¹ * g₀) := by
    rw [inv_mul_cancel_right]
    exact hδ _ _
  have key := sum_cut hP hγ hd hc hm hb hg₀ hg₁ (fun o => hδ (c o) _) fun L S => K fun h' =>
    (cutRow c front row h l l' h').map fun t =>
      ⟨t.1, fun o => L (t.2 o), fun o => S (t.2 o)⟩
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  clear key
  refine hP.isProper.sum_congr hδ fun χ s hχ _ => ?_
  have hχ' : ∀ i m, (P.sides χ i m).1 = δ i m := fun i m => R.mem_labelsOfDegree.1 (hχ i m)
  let f (t : Bool × (Bool → P.Index)) : Step R.Label :=
    ⟨t.1, fun o => P.sides χ (t.2 o), fun o => P.middles s (t.2 o)⟩
  have hrow : (fun h' => (row h').map f) = update (fun h' => (row h').map f) h
      (l.map f ++ ⟨front, fun o => P.sides χ (c o), fun o => P.middles s (c o)⟩ :: l'.map f) := by
    rw [eq_update_iff, e, List.map_append, List.map_cons]
    exact ⟨rfl, fun _ _ => rfl⟩
  have h₁ : P.sides χ (c true) (cutSide front) = P.sides χ (c false) (cutSide front) :=
    congrArg χ (hc.face_eq _ (by rw [sideMiddlePoint_apply, if_pos rfl]))
  have h₂ : (P.sides χ (c true) (cutSide front)).1 = δ (c true) (cutSide front) * g₀⁻¹ * g₀ := by
    rw [inv_mul_cancel_right, hχ']
  have h₃ : ∀ t ∈ (l.map f).getLast?, ∀ o, t.exit o = P.sides χ (c o) 1 := by
    intro t ht o
    rw [List.getLast?_map, Option.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact congrArg χ (hl t ht o)
  refine Eq.trans ?_ ((congrArg K hrow).trans (hK.cut _ h (l.map f) (l'.map f) front _ h₁ _ g₀ _ h₂
    h₃)).symm
  have h₄ : ∀ o : Bool, ((false == o) == front) = (o != front) := by
    cases front <;> decide
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr ?_ fun z₀ _ => Finset.sum_congr ?_ fun z₁ _ => congrArg (_ * ·)
      (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun o _ => ?_) (congrArg K (map_cutRow hr e _ _ _ _))))
  · rw [hχ', hχ']
    cases front <;> rfl
  · rw [hχ', hχ']
    cases front <;> rfl
  · rw [h₄]

end Region

end FurtherTheorems.GraphHQFT

end
