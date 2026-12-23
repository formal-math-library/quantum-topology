/-
Colourings with the erased facets kept as empty sets, and paths written with them.
-/
import Canon.Lemmas.FoamCategories.SymModel.FoamWeight

/-!
# Paths with erased facets

Edges with the label zero are erased.  Here they are kept as facets coloured by the empty set, so
that a vertex with an erased edge is written like any other; `visible` forgets them, and
`pathOf` reads a list of such colourings as a path by dropping the steps that erasure removes.

* `FoamCat.SymModel.visible`, `FoamCat.SymModel.pathOf`: the two maps.
* `FoamCat.SymModel.exists_visible_eq`: every colouring of erased labels comes from one.
* `FoamCat.SymModel.isPath_mergeWord`, `FoamCat.SymModel.isPath_splitWord`: the paths of a
  vertex whose edges may be erased.
* `FoamCat.SymModel.stateOp_whisk_pathOf`: a foam inside a larger web.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ}

/-- A colouring without its empty facets. -/
def visible (c : List (Finset (Fin n))) : List (Finset (Fin n)) := c.filter (· ≠ ∅)

/-- The empty facets are dropped on each part. -/
@[simp]
theorem visible_append (c d : List (Finset (Fin n))) : visible (c ++ d) = visible c ++ visible d :=
  List.filter_append ..

/-- The first facet is kept unless it is empty. -/
@[simp]
theorem visible_cons (A : Finset (Fin n)) (c : List (Finset (Fin n))) :
    visible (A :: c) = if A = ∅ then visible c else A :: visible c := by
  by_cases h : A = ∅ <;> simp [visible, h]

/-- No facet, no visible facet. -/
@[simp]
theorem visible_nil : visible ([] : List (Finset (Fin n))) = [] := rfl

/-- Forgetting the empty facets is erasing the zero labels. -/
theorem map_card_visible (c : List (Finset (Fin n))) :
    (visible c).map Finset.card = eraseZeros (c.map Finset.card) := by
  induction c with
  | nil => rfl
  | cons A c ih =>
    by_cases h : A = ∅
    · subst h
      simpa [eraseZeros] using ih
    · rw [visible_cons, if_neg h, List.map_cons, ih]
      simp [eraseZeros, h]

/-- Every colouring of the erased labels is the visible part of one of the labels. -/
theorem exists_visible_eq {l : List ℕ} {d : List (Finset (Fin n))}
    (h : Colours (eraseZeros l) d) : ∃ c, Colours l c ∧ visible c = d := by
  induction l generalizing d with
  | nil => exact ⟨[], rfl, (List.map_eq_nil_iff.1 h).symm⟩
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      obtain ⟨c, hc, rfl⟩ := ih (d := d) (by simpa [eraseZeros] using h)
      exact ⟨∅ :: c, by simpa [Colours] using hc, by simp⟩
    · cases d with
      | nil => simp [Colours, eraseZeros, ha] at h
      | cons A d =>
        simp only [Colours, eraseZeros, List.map_cons, ne_eq, ha, not_false_eq_true, decide_true,
          List.filter_cons_of_pos, List.cons.injEq] at h
        obtain ⟨c, hc, rfl⟩ := ih (d := d) h.2
        refine ⟨A :: c, by simpa [Colours, h.1] using hc, ?_⟩
        rw [visible_cons, if_neg fun e => ha (by rw [← h.1, e, Finset.card_empty])]

/-- The visible colourings along a list, without immediate repetitions. -/
def pathOf : List (List (Finset (Fin n))) → List (List (Finset (Fin n)))
  | [] => []
  | [c] => [visible c]
  | c :: d :: r => if visible c = visible d then pathOf (d :: r) else visible c :: pathOf (d :: r)

/-- A path written with erased facets begins with the visible part of its first colouring. -/
theorem exists_pathOf_cons (c : List (Finset (Fin n))) (r : List (List (Finset (Fin n)))) :
    ∃ t, pathOf (c :: r) = visible c :: t := by
  induction r generalizing c with
  | nil => exact ⟨[], rfl⟩
  | cons d r ih =>
    obtain ⟨t, ht⟩ := ih d
    rw [pathOf]
    split_ifs with h
    · exact ⟨t, by rw [ht, h]⟩
    · exact ⟨_, rfl⟩

/-- A list of two parts with a colouring between them. -/
theorem pathOf_append_cons (U : List (List (Finset (Fin n)))) (a : List (Finset (Fin n)))
    (V : List (List (Finset (Fin n)))) :
    pathOf (U ++ a :: V) = (pathOf (U ++ [a])).dropLast ++ pathOf (a :: V) := by
  induction U with
  | nil => rfl
  | cons c U ih =>
    cases U with
    | nil =>
      obtain ⟨t, ht⟩ := exists_pathOf_cons a V
      by_cases h : visible c = visible a <;> simp [pathOf, h, ht]
    | cons d U =>
      simp only [List.cons_append] at ih ⊢
      rw [pathOf, pathOf, ih]
      split_ifs with h
      · rfl
      · obtain ⟨t, ht⟩ := exists_pathOf_cons d (U ++ [a])
        rw [ht, List.dropLast_cons_cons]
        rfl

/-- The last entry of a path written with erased facets. -/
theorem exists_pathOf_concat (U : List (List (Finset (Fin n)))) (a : List (Finset (Fin n))) :
    ∃ t, pathOf (U ++ [a]) = t ++ [visible a] := by
  refine ⟨(pathOf (U ++ [a])).dropLast, ?_⟩
  conv_lhs => rw [pathOf_append_cons U a []]
  rfl

/-- A path with a middle part between two junctions. -/
theorem pathOf_append_middle {U V T : List (List (Finset (Fin n)))} {a b : List (Finset (Fin n))}
    (ha : T.head? = some a) (hb : T.getLast? = some b) :
    pathOf (U ++ T ++ V) =
      (pathOf (U ++ [a])).dropLast ++ pathOf T ++ (pathOf (b :: V)).tail := by
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = a :: T₁ := by
    cases T with
    | nil => simp at ha
    | cons c T₁ => exact ⟨T₁, by simpa using ha⟩
  obtain ⟨T₀, hT₀⟩ := List.getLast?_eq_some_iff.1 hb
  rw [List.append_assoc, List.cons_append, pathOf_append_cons U a, List.append_assoc,
    ← List.cons_append, hT₀, List.append_assoc, List.singleton_append,
    pathOf_append_cons T₀ b V]
  obtain ⟨t, ht⟩ := exists_pathOf_cons b V
  obtain ⟨t', ht'⟩ := exists_pathOf_concat T₀ b
  simp [ht, ht']

variable (L : List ℕ) {CL CR : List (Finset (Fin n))}

/-- The position of a vertex whose left context is coloured. -/
theorem length_eraseZeros_eq (hL : CL.map Finset.card = L) :
    (eraseZeros L).length = (visible CL).length := by
  rw [← hL, ← map_card_visible, List.length_map]

/-- The paths of a merge whose edges may be erased. -/
theorem isPath_mergeWord (hL : CL.map Finset.card = L) (A B : Finset (Fin n))
    (c' : List (Finset (Fin n))) (s : List (List (Finset (Fin n)))) :
    IsPath (succStep webSucc) (mergeWord L A.card B.card) (visible (CL ++ [A, B] ++ CR)) c' s ↔
      Disjoint A B ∧ c' = visible (CL ++ [A ∪ B] ++ CR) ∧
        s = pathOf [CL ++ [A ∪ B] ++ CR, CL ++ [A, B] ++ CR] := by
  by_cases h : A = ∅ ∨ B = ∅
  · rw [mergeWord, if_pos (by simpa [Finset.card_eq_zero] using h)]
    have e : visible (CL ++ [A ∪ B] ++ CR) = visible (CL ++ [A, B] ++ CR) := by
      rcases h with rfl | rfl
      · simp
      · by_cases hA : A = ∅ <;> simp [hA]
    rw [IsPath, pathOf, if_pos e, e, pathOf]
    have hd : Disjoint A B := by rcases h with rfl | rfl <;> simp
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨hd, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ => ⟨h₁, h₂⟩⟩
  · rw [not_or] at h
    rw [mergeWord, if_neg (by simp [Finset.card_eq_zero, h.1, h.2]), length_eraseZeros_eq L hL]
    have hAB : A ∪ B ≠ ∅ := fun e => h.1 (Finset.union_eq_empty.1 e).1
    have e₂ : visible (CL ++ [A, B] ++ CR) = visible CL ++ [A, B] ++ visible CR := by
      simp [h.1, h.2]
    have e₁ : visible (CL ++ [A ∪ B] ++ CR) = visible CL ++ [A ∪ B] ++ visible CR := by
      simp [hAB]
    have hne : visible (CL ++ [A ∪ B] ++ CR) ≠ visible (CL ++ [A, B] ++ CR) := fun e => by
      have := congrArg List.length e
      rw [e₁, e₂] at this
      simp at this
    rw [pathOf, if_neg hne, pathOf]
    simp only [IsPath, succStep, webSucc]
    constructor
    · rintro ⟨d, s', ⟨rfl, rfl⟩, hd, rfl⟩
      obtain ⟨pre, A', B', post, hp, hdisj, -, e, rfl⟩ := mem_mergeSucc.1 hd
      rw [e₂] at e
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      obtain ⟨rfl, e'⟩ := List.append_inj e hp.symm
      simp only [List.cons.injEq] at e'
      obtain ⟨rfl, rfl, rfl⟩ := e'
      exact ⟨hdisj, e₁.symm, by rw [e₁]⟩
    · rintro ⟨hd, rfl, rfl⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, mem_mergeSucc.2 ⟨_, A, B, _, rfl, hd,
        ⟨Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h.1),
          Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h.2)⟩, e₂, e₁⟩, rfl⟩

/-- The paths of a split whose edges may be erased. -/
theorem isPath_splitWord (hL : CL.map Finset.card = L) {S : Finset (Fin n)} {a b : ℕ}
    (hS : S.card = a + b) (c' : List (Finset (Fin n))) (s : List (List (Finset (Fin n)))) :
    IsPath (succStep webSucc) (splitWord L a b) (visible (CL ++ [S] ++ CR)) c' s ↔
      ∃ A ∈ S.powersetCard a, c' = visible (CL ++ [A, S \ A] ++ CR) ∧
        s = pathOf [CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR] := by
  by_cases h : a = 0 ∨ b = 0
  · rw [splitWord, if_pos h]
    have hu : ∀ A ∈ S.powersetCard a,
        visible (CL ++ [A, S \ A] ++ CR) = visible (CL ++ [S] ++ CR) := by
      intro A hA
      obtain ⟨hAS, hA⟩ := Finset.mem_powersetCard.1 hA
      rcases h with h | h
      · obtain rfl := Finset.card_eq_zero.1 (hA.trans h)
        simp
      · obtain rfl := Finset.eq_of_subset_of_card_le hAS (by omega)
        simp
    obtain ⟨A₀, hA₀⟩ := Finset.powersetCard_nonempty (s := S).2 (by omega : a ≤ S.card)
    rw [IsPath]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨A₀, hA₀, (hu _ hA₀).symm, by rw [pathOf, if_pos (hu _ hA₀), pathOf]⟩
    · rintro ⟨A, hA, rfl, rfl⟩
      exact ⟨hu _ hA, by rw [pathOf, if_pos (hu _ hA), pathOf]⟩
  · push Not at h
    rw [splitWord, if_neg (by simp [h.1, h.2]), length_eraseZeros_eq L hL]
    have hS' : S ≠ ∅ := fun e => by subst e; simp at hS; omega
    have e₂ : visible (CL ++ [S] ++ CR) = visible CL ++ [S] ++ visible CR := by simp [hS']
    have e₁ : ∀ A ∈ S.powersetCard a, visible (CL ++ [A, S \ A] ++ CR) =
        visible CL ++ [A, S \ A] ++ visible CR := by
      intro A hA
      obtain ⟨hAS, hA⟩ := Finset.mem_powersetCard.1 hA
      have h₁ : A ≠ ∅ := fun e => h.1 (by rw [← hA, e, Finset.card_empty])
      have h₂ : S \ A ≠ ∅ := fun e => by
        have := Finset.card_sdiff_of_subset hAS
        rw [e, Finset.card_empty] at this
        omega
      simp [h₁, h₂]
    have hpath : ∀ A ∈ S.powersetCard a,
        pathOf [CL ++ [A, S \ A] ++ CR, CL ++ [S] ++ CR] =
          [visible CL ++ [A, S \ A] ++ visible CR, visible CL ++ [S] ++ visible CR] := by
      intro A hA
      rw [pathOf, if_neg fun e => by
        have := congrArg List.length e
        rw [e₁ A hA, e₂] at this
        simp at this, pathOf, e₁ A hA, e₂]
    simp only [IsPath, succStep, webSucc]
    constructor
    · rintro ⟨d, s', ⟨rfl, rfl⟩, hd, rfl⟩
      obtain ⟨pre, A, B, post, hp, hdisj, -, hA, -, e, rfl⟩ := mem_splitSucc.1 hd
      rw [e₂] at e
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      obtain ⟨rfl, e'⟩ := List.append_inj e hp.symm
      simp only [List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      have hmem : A ∈ (A ∪ B).powersetCard a :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hA⟩
      have hB : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hdisj
      refine ⟨A, hmem, ?_, ?_⟩
      · rw [e₁ A hmem, hB]
      · rw [hpath A hmem, hB, e₂]
    · rintro ⟨A, hA, rfl, rfl⟩
      obtain ⟨hAS, hA'⟩ := Finset.mem_powersetCard.1 hA
      refine ⟨_, _, ⟨rfl, rfl⟩, mem_splitSucc.2 ⟨_, A, S \ A, _, rfl, Finset.disjoint_sdiff,
        Nat.pos_of_ne_zero h.1, hA', ?_, ?_, e₁ A hA⟩, by rw [hpath A hA, e₁ A hA, e₂]⟩
      · rw [Finset.card_sdiff_of_subset hAS]
        omega
      · rw [e₂, Finset.union_sdiff_of_subset hAS]

/-- Paths of two webs meeting in a colouring give a path of their composite. -/
theorem isPath_pathOf_append {u v : List WebStep} {U V : List (List (Finset (Fin n)))}
    {a c c' : List (Finset (Fin n))}
    (hu : IsPath (succStep webSucc) u (visible a) c' (pathOf (U ++ [a])))
    (hv : IsPath (succStep webSucc) v c (visible a) (pathOf (a :: V))) :
    IsPath (succStep webSucc) (u ++ v) c c' (pathOf (U ++ a :: V)) := by
  rw [isPath_append, pathOf_append_cons]
  obtain ⟨t, ht⟩ := exists_pathOf_concat U a
  exact ⟨visible a, t, pathOf (a :: V), ht ▸ hu, hv, by rw [ht, List.dropLast_concat]⟩

variable {G : Type*} {k : Type*} [CommRing k]
  (loc : G → List (List (Finset (Fin n))) → (List (List (Finset (Fin n))) →₀ k))

/-- A foam inside a larger web acts on the middle part of a path. -/
theorem stateOp_whisk_pathOf {u v : List WebStep} {U V : List (List (Finset (Fin n)))}
    {a b : List (Finset (Fin n))} {T : List (List (Finset (Fin n)))}
    (hu : (pathOf (U ++ [a])).length = u.length + 1)
    (hv : (pathOf (b :: V)).length = v.length + 1) (ha : T.head? = some a)
    (hb : T.getLast? = some b) (m : PreCell k WebStep G) :
    stateOp loc (whisk k u v m) (Finsupp.single (pathOf (U ++ T ++ V)) 1) =
      embed k (pathOf (U ++ [a])).dropLast (pathOf (b :: V)).tail
        (stateOp loc m (Finsupp.single (pathOf T) 1)) := by
  have h := LinearMap.congr_fun (stateOp_whisk_comp_embed loc u v
    (pre := (pathOf (U ++ [a])).dropLast) (post := (pathOf (b :: V)).tail)
    (by rw [List.length_dropLast, hu, Nat.add_sub_cancel])
    (by rw [List.length_tail, hv, Nat.add_sub_cancel]) m) (Finsupp.single (pathOf T) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at h
  rw [pathOf_append_middle ha hb, h]

/-- Writing the context around a path written with erased facets. -/
theorem embed_pathOf {U V : List (List (Finset (Fin n)))} {a b : List (Finset (Fin n))}
    {T : List (List (Finset (Fin n)))} (ha : T.head? = some a) (hb : T.getLast? = some b) :
    embed k (pathOf (U ++ [a])).dropLast (pathOf (b :: V)).tail (Finsupp.single (pathOf T) 1) =
      Finsupp.single (pathOf (U ++ T ++ V)) 1 := by
  rw [embed_single, pathOf_append_middle ha hb]

end FoamCat.SymModel
