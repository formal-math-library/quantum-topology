import Canon.AlgebraicTopology.Quasicategory.Operad.Module

/-!
# Inert maps of `BM^⊗` are coCartesian

A map of `BM^⊗` over an inert map of pointed sets is coCartesian over pointed sets
(`SSet.BMInert.bm_isCoCartesian_of_inert`): each of its fibres is one letter, of the colour of
its image.
-/

open CategoryTheory

noncomputable section

namespace SSet.BMInert

/-- A list without repetition whose only possible element is `i` and which contains `i` is
`[i]`. -/
theorem eq_singleton_of_nodup {α : Type} {l : List α} (hl : l.Nodup) (i : α)
    (h : ∀ x, x ∈ l ↔ x = i) : l = [i] := by
  match l, hl with
  | [], _ => exact absurd ((h i).2 rfl) (by simp)
  | [a], _ => rw [(h a).1 (by simp)]
  | a :: b :: l, hl =>
    obtain rfl := (h a).1 (by simp)
    obtain rfl := (h b).1 (by simp)
    simp at hl

/-- Over an inert map of `Fin_∗`, every fibre of a morphism of `BM^⊗` is a single point, of the
same colour as its image. -/
theorem fibre_eq_singleton_of_inert {a b : BM} (f : a ⟶ b)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f)) (j : Fin b.n) :
    ∃ i, f.toAss.fibre j = [i] ∧ f.toAss.toFun i = some j ∧ b.lo j = a.lo i ∧ b.hi j = a.hi i := by
  obtain ⟨i₀, hi₀, hu⟩ := hf j
  change Option (Fin a.n) at i₀
  cases i₀ with
  | none =>
    exact absurd (f.toAss.toFinPointed.hom.map_point.symm.trans hi₀)
      (by simp only [reduceCtorEq, not_false_eq_true])
  | some i =>
    have hfib : f.toAss.fibre j = [i] :=
      eq_singleton_of_nodup (f.toAss.nodup j) i fun x =>
        ⟨fun hx => Option.some_injective _ (hu (some x) ((f.toAss.mem_fibre x j).1 hx)),
          fun hx => hx ▸ (f.toAss.mem_fibre i j).2 hi₀⟩
    have hc := f.chain j
    rw [hfib] at hc
    simp only [BM.chain, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil] at hc
    split_ifs at hc with h
    · exact ⟨i, hfib, hi₀, h, by simpa using hc.symm⟩
    · simp at hc


/-- Relabelled entries that survive a partial map keep their labels. -/
theorem map_filterMap_eq_map {α β γ : Type} (φ : α → Option β) (cb : β → γ) (ca : α → γ)
    (l : List α) (h : ∀ i ∈ l, ∃ j, φ i = some j ∧ cb j = ca i) :
    (l.filterMap φ).map cb = l.map ca := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j, hj, hc⟩ := h i (by simp)
    rw [List.filterMap_cons_some hj, List.map_cons, List.map_cons, hc,
      ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]

/-- A partial map with singleton fibres is undone by taking fibres. -/
theorem flatMap_filterMap_eq {α β : Type} (φ : α → Option β) (fib : β → List α)
    (l : List α) (h : ∀ i ∈ l, ∃ j, φ i = some j ∧ fib j = [i]) :
    (l.filterMap φ).flatMap fib = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j, hj, hc⟩ := h i (by simp)
    rw [List.filterMap_cons_some hj, List.flatMap_cons, hc,
      ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]
    rfl

/-- Taking singleton fibres is undone by the partial map. -/
theorem filterMap_flatMap_eq {α β : Type} (φ : α → Option β) (fib : β → List α)
    (l : List β) (h : ∀ j ∈ l, ∃ i, fib j = [i] ∧ φ i = some j) :
    (l.flatMap fib).filterMap φ = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨i, hi, hc⟩ := h j (by simp)
    rw [List.flatMap_cons, hi, List.singleton_append, List.filterMap_cons_some hc,
      ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]

/-- A morphism of `BM^⊗` over an inert map of `Fin_∗` is coCartesian over `Fin_∗`, in the sense
of ordinary category theory. -/
theorem bm_isCoCartesian_of_inert {a b : BM} (f : a ⟶ b)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f))
    ⦃z : BM⦄ (g : a ⟶ z)
    (w : (BM.toAss ⋙ Ass.toFinPointed).obj b ⟶ (BM.toAss ⋙ Ass.toFinPointed).obj z)
    (hw : (BM.toAss ⋙ Ass.toFinPointed).map f ≫ w = (BM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : b ⟶ z, (BM.toAss ⋙ Ass.toFinPointed).map h = w ∧ f ≫ h = g := by
  have hsing := fibre_eq_singleton_of_inert f hf
  have hgw (i : Fin a.n) : g.toAss.toFun i = w.hom.toFun (f.toAss.toFun i) :=
    (congrArg (fun φ : FinPointed.of a.n ⟶ FinPointed.of z.n => φ.hom.toFun (some i)) hw).symm
  have hinj (i i' : Fin a.n) (j : Fin b.n) (h : f.toAss.toFun i = some j)
      (h' : f.toAss.toFun i' = some j) : i = i' := by
    obtain ⟨i₀, -, hu⟩ := hf j
    exact Option.some_injective _ ((hu (some i) h).trans (hu (some i') h').symm)
  have hmem (k : Fin z.n) (i : Fin a.n) (hi : i ∈ g.toAss.fibre k) :
      ∃ j, f.toAss.toFun i = some j ∧ f.toAss.fibre j = [i] ∧ b.lo j = a.lo i ∧
        b.hi j = a.hi i ∧ w.hom.toFun (some j) = some k := by
    have h1 : w.hom.toFun (f.toAss.toFun i) = some k :=
      (hgw i).symm.trans ((g.toAss.mem_fibre i k).1 hi)
    cases hfi : f.toAss.toFun i with
    | none =>
      rw [hfi] at h1
      exact absurd (w.hom.map_point.symm.trans h1) (by simp only [reduceCtorEq, not_false_eq_true])
    | some j =>
      obtain ⟨i', h2, h3, h4, h5⟩ := hsing j
      obtain rfl := hinj i i' j hfi h3
      exact ⟨j, rfl, h2, h4, h5, by rwa [hfi] at h1⟩
  refine ⟨⟨⟨w, fun k => (g.toAss.fibre k).filterMap f.toAss.toFun, fun k =>
      (g.toAss.nodup k).filterMap fun i i' j h h' =>
        hinj i i' j (Option.mem_def.1 h) (Option.mem_def.1 h'), fun j k => ?_⟩, fun k => ?_⟩,
    ⟨rfl, ?_⟩, ?_⟩
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, hij⟩
      obtain ⟨j', h1, -, -, -, h5⟩ := hmem k i hi
      obtain rfl := Option.some_injective _ (hij.symm.trans h1)
      exact h5
    · intro h
      obtain ⟨i, -, h3, -, -⟩ := hsing j
      refine ⟨i, (g.toAss.mem_fibre i k).2 ((hgw i).trans ?_), h3⟩
      rw [h3]
      exact h
  · have hg := g.chain k
    rwa [← map_filterMap_eq_map f.toAss.toFun (fun j => (b.lo j, b.hi j))
      (fun i => (a.lo i, a.hi i)) (g.toAss.fibre k) fun i hi => by
        obtain ⟨j, h1, -, h4, h5, -⟩ := hmem k i hi
        exact ⟨j, h1, by rw [h4, h5]⟩] at hg
  · refine BM.Hom.ext (Ass.Hom.ext hw (funext fun k => ?_))
    exact flatMap_filterMap_eq f.toAss.toFun f.toAss.fibre (g.toAss.fibre k) fun i hi => by
      obtain ⟨j, h1, h2, -⟩ := hmem k i hi
      exact ⟨j, h1, h2⟩
  · rintro h ⟨hh, hfh⟩
    refine BM.Hom.ext (Ass.Hom.ext hh (funext fun k => ?_))
    have hk : g.toAss.fibre k = (h.toAss.fibre k).flatMap f.toAss.fibre := by
      rw [← hfh]
      rfl
    change h.toAss.fibre k = (g.toAss.fibre k).filterMap f.toAss.toFun
    rw [hk]
    exact (filterMap_flatMap_eq f.toAss.toFun f.toAss.fibre (h.toAss.fibre k) fun j _ => by
      obtain ⟨i, h2, h3, -⟩ := hsing j
      exact ⟨i, h2, h3⟩).symm

end SSet.BMInert

end
