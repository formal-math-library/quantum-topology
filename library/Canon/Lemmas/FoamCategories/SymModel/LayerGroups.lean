/-
The vertices of a layer on colourings.
-/
import Canon.Lemmas.FoamCategories.Comparison.ColouringKernel
import Canon.Lemmas.FoamCategories.Comparison.WebFactorization
import Canon.Lemmas.FoamCategories.SymModel.WebLattice

/-!
# Layers as vertices

A colouring passes a layer exactly when, group by group, the sets leaving a vertex are disjoint
and have the union of those entering it.  Such layers keep disjointness, and a path is a list of
regions each of which passes to the next.

* `FoamCat.SymModel.SameUnion`: the condition on one group.
* `FoamCat.SymModel.mem_webSucc_iff_groups`: the layers.
* `FoamCat.SymModel.exists_disjointOk`: disjoint colourings exist when the labels fit.
* `FoamCat.SymModel.isPath_iff_getD`: paths region by region.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The sets of `A` are disjoint and have the union of those of `B`. -/
def SameUnion (A B : List (Finset α)) : Prop :=
  A.Pairwise Disjoint ∧ listUnion A = listUnion B

/-- Single sets with the same union are equal. -/
theorem sameUnion_singleton_iff {A B : Finset α} : SameUnion [A] [B] ↔ A = B := by
  simp [SameUnion, listUnion]

/-- Corresponding singletons with the same union are equal lists. -/
theorem eq_of_forall₂_singletons : ∀ {c d : List (Finset α)},
    List.Forall₂ SameUnion (singletons c) (singletons d) → c = d
  | [], [], _ => rfl
  | A :: c, B :: d, h => by
    simp only [singletons, List.map_cons, List.forall₂_cons, sameUnion_singleton_iff] at h
    exact congrArg₂ List.cons h.1 (eq_of_forall₂_singletons h.2)
  | [], _ :: _, h => by simp [singletons] at h
  | _ :: _, [], h => by simp [singletons] at h

/-- Singletons have their own union. -/
theorem forall₂_singletons_self : ∀ c : List (Finset α),
    List.Forall₂ SameUnion (singletons c) (singletons c)
  | [] => .nil
  | _ :: c => .cons (sameUnion_singleton_iff.2 rfl) (forall₂_singletons_self c)

/-- The groups around a pair after a first element. -/
theorem pairAt_succ_cons {β : Type*} (p : ℕ) (a : β) (l : List β) :
    pairAt (p + 1) (a :: l) = [a] :: pairAt p l := by
  simp [pairAt, singletons]

/-- The groups around a pair at its place. -/
theorem pairAt_append {β : Type*} {pre post : List β} (a b : β) :
    pairAt pre.length (pre ++ [a, b] ++ post) =
      singletons pre ++ [a, b] :: singletons post := by
  induction pre with
  | nil => simp [pairAt, singletons]
  | cons x pre ih =>
    simp only [List.length_cons, List.cons_append, pairAt_succ_cons, ih]
    simp [singletons]

/-- A colouring that passes a merge joins the pair. -/
theorem mem_mergeSucc_of_groups : ∀ {p : ℕ} {c c' : List (Finset (Fin n))},
    c.Pairwise Disjoint → WebStep.mergeLabels n p (c.map Finset.card) = some (c'.map Finset.card) →
      List.Forall₂ SameUnion (singletons c') (pairAt p c) → c' ∈ mergeSucc p c
  | 0, A :: B :: r, C :: r', hd, hs, hg => by
    simp only [List.map_cons, WebStep.mergeLabels] at hs
    split_ifs at hs with hpos
    simp only [pairAt, singletons, List.map_cons, List.take_zero, List.map_nil, List.nil_append,
      List.drop_zero, List.take_succ_cons, List.drop_succ_cons, List.forall₂_cons] at hg
    obtain rfl : C = A ∪ B := by simpa [listUnion] using hg.1.2
    obtain rfl : r' = r := eq_of_forall₂_singletons hg.2
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd
    simp [mergeSucc, hd.1.1, hpos.1, hpos.2.1]
  | p + 1, A :: r, C :: r', hd, hs, hg => by
    simp only [List.map_cons, WebStep.mergeLabels, Option.map_eq_some_iff] at hs
    obtain ⟨L, hL, e⟩ := hs
    simp only [List.cons.injEq] at e
    rw [pairAt_succ_cons] at hg
    simp only [singletons, List.map_cons, List.forall₂_cons, sameUnion_singleton_iff] at hg
    obtain ⟨rfl, hg⟩ := hg
    simp only [mergeSucc, Finset.mem_image]
    exact ⟨r', mem_mergeSucc_of_groups (List.pairwise_cons.1 hd).2 (e.2 ▸ hL) hg, rfl⟩
  | 0, [], c', _, hs, _ => by simp [WebStep.mergeLabels] at hs
  | 0, [A], c', _, hs, _ => by simp [WebStep.mergeLabels] at hs
  | 0, A :: B :: r, [], _, hs, _ => by
    simp only [List.map_cons, WebStep.mergeLabels] at hs
    split_ifs at hs
    simp at hs
  | _ + 1, [], c', _, hs, _ => by simp [WebStep.mergeLabels] at hs
  | p + 1, A :: r, [], _, hs, _ => by simp [WebStep.mergeLabels] at hs

/-- A colouring that passes a split divides the set at its place. -/
theorem mem_splitSucc_of_groups : ∀ {p a : ℕ} {c c' : List (Finset (Fin n))},
    WebStep.splitLabels a p (c.map Finset.card) = some (c'.map Finset.card) →
      List.Forall₂ SameUnion (pairAt p c') (singletons c) → c' ∈ splitSucc p a c
  | 0, a, S :: r, A :: B :: r', hs, hg => by
    simp only [List.map_cons, WebStep.splitLabels] at hs
    split_ifs at hs with hpos
    simp only [Option.some.injEq, List.cons.injEq] at hs
    simp only [pairAt, singletons, List.map_cons, List.take_zero, List.map_nil, List.nil_append,
      List.drop_zero, List.take_succ_cons, List.drop_succ_cons, List.forall₂_cons] at hg
    obtain rfl : r' = r := eq_of_forall₂_singletons hg.2
    obtain rfl : A ∪ B = S := by simpa [listUnion] using hg.1.2
    have hd : Disjoint A B := by simpa using hg.1.1
    simp only [splitSucc, if_pos hpos, Finset.mem_image]
    exact ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hs.1.symm⟩, by
      rw [Finset.union_sdiff_cancel_left hd]⟩
  | p + 1, a, A :: r, C :: r', hs, hg => by
    simp only [List.map_cons, WebStep.splitLabels, Option.map_eq_some_iff] at hs
    obtain ⟨L, hL, e⟩ := hs
    simp only [List.cons.injEq] at e
    rw [pairAt_succ_cons] at hg
    simp only [singletons, List.map_cons, List.forall₂_cons, sameUnion_singleton_iff] at hg
    obtain ⟨rfl, hg⟩ := hg
    simp only [splitSucc, Finset.mem_image]
    exact ⟨r', mem_splitSucc_of_groups (e.2 ▸ hL) hg, rfl⟩
  | 0, a, [], c', hs, _ => by simp [WebStep.splitLabels] at hs
  | 0, a, S :: r, [], hs, _ => by
    simp only [List.map_cons, WebStep.splitLabels] at hs
    split_ifs at hs
    simp at hs
  | 0, a, S :: r, [A], hs, _ => by
    simp only [List.map_cons, WebStep.splitLabels] at hs
    split_ifs at hs
    simp at hs
  | _ + 1, a, [], c', hs, _ => by simp [WebStep.splitLabels] at hs
  | p + 1, a, A :: r, [], hs, _ => by simp [WebStep.splitLabels] at hs

/-- **A colouring passes a layer group by group.** -/
theorem mem_webSucc_iff_groups {s : WebStep} {c c' : List (Finset (Fin n))}
    (hd : c.Pairwise Disjoint)
    (hs : s.apply n (c.map Finset.card) = some (c'.map Finset.card)) :
    c' ∈ webSucc s c ↔ List.Forall₂ SameUnion (stepOuts s c') (stepIns s c) := by
  cases s with
  | merge p =>
    refine ⟨fun h => ?_, mem_mergeSucc_of_groups hd hs⟩
    obtain ⟨pre, A, B, post, rfl, hAB, -, rfl, rfl⟩ := mem_mergeSucc.1 h
    simp only [stepOuts, stepIns, pairAt_append]
    simp only [singletons, List.map_append, List.map_cons, List.append_assoc,
      List.singleton_append]
    exact List.rel_append (forall₂_singletons_self pre)
      (.cons ⟨by simp, by simp [listUnion]⟩ (forall₂_singletons_self post))
  | split p a =>
    refine ⟨fun h => ?_, mem_splitSucc_of_groups hs⟩
    obtain ⟨pre, A, B, post, rfl, hAB, -, -, -, rfl, rfl⟩ := mem_splitSucc.1 h
    simp only [stepOuts, stepIns, pairAt_append]
    simp only [singletons, List.map_append, List.map_cons, List.append_assoc,
      List.singleton_append]
    exact List.rel_append (forall₂_singletons_self pre)
      (.cons ⟨by simpa using hAB, by simp [listUnion]⟩ (forall₂_singletons_self post))

/-- The union of two lists. -/
theorem listUnion_append (A B : List (Finset α)) :
    listUnion (A ++ B) = listUnion A ∪ listUnion B := by
  ext i
  simp only [Finset.mem_union, mem_listUnion, List.mem_append, or_and_right, exists_or]

/-- Groups of the same unions have the same union. -/
theorem listUnion_flatten {X Y : List (List (Finset α))} (h : List.Forall₂ SameUnion X Y) :
    listUnion X.flatten = listUnion Y.flatten := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons, List.flatten_cons, listUnion_append, listUnion_append,
      h.2, ih]

/-- Groups of the same unions as disjoint sets are disjoint. -/
theorem pairwise_disjoint_flatten {X Y : List (List (Finset α))}
    (h : List.Forall₂ SameUnion X Y) (hY : Y.flatten.Pairwise Disjoint) :
    X.flatten.Pairwise Disjoint := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons A B X Y hAB h ih =>
    rw [List.flatten_cons, List.pairwise_append] at hY ⊢
    refine ⟨hAB.1, ih hY.2.1, fun a ha a' ha' => Finset.disjoint_left.2 fun i hi hi' => ?_⟩
    obtain ⟨b, hb, hib⟩ := mem_listUnion.1 (hAB.2 ▸ mem_listUnion.2 ⟨a, ha, hi⟩)
    obtain ⟨b', hb', hib'⟩ :=
      mem_listUnion.1 (listUnion_flatten h ▸ mem_listUnion.2 ⟨a', ha', hi'⟩)
    exact Finset.disjoint_left.1 (hY.2.2 b hb b' hb') hib hib'

omit [DecidableEq α] in
/-- Labels that fit the pigments have disjoint colourings. -/
theorem exists_disjointOk : ∀ {l : List ℕ}, l.sum ≤ n →
    ∃ c : List (Finset (Fin n)), disjointOk (some l) c ∧ (listUnion c).card = l.sum
  | [], _ => ⟨[], ⟨⟨_, rfl, rfl⟩, .nil⟩, rfl⟩
  | a :: l, h => by
    rw [List.sum_cons] at h
    obtain ⟨c, ⟨⟨_, e, hc⟩, hd⟩, hu⟩ := exists_disjointOk (l := l) (by omega)
    cases e
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := (listUnion c)ᶜ) (n := a)
      (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    have hdis : ∀ B ∈ c, Disjoint A B := fun B hB => Finset.disjoint_left.2 fun i hi hi' =>
      Finset.mem_compl.1 (hA hi) (mem_listUnion.2 ⟨B, hB, hi'⟩)
    refine ⟨A :: c, ⟨⟨_, rfl, ?_⟩, List.pairwise_cons.2 ⟨hdis, hd⟩⟩, ?_⟩
    · simp [Colours, hAc, show c.map Finset.card = l from hc]
    · rw [card_listUnion (List.pairwise_cons.2 ⟨hdis, hd⟩)]
      simp [hAc, show c.map Finset.card = l from hc]

omit [DecidableEq α] in
/-- **A path is a list of regions that pass to one another.** -/
theorem isPath_iff_getD {L Λ : Type*} {step : L → Λ → Λ → Prop} (e : Λ) {w : List L} {c c' : Λ}
    {s : List Λ} : IsPath step w c c' s ↔ s.length = w.length + 1 ∧ s.getD w.length e = c ∧
      s.getD 0 e = c' ∧ ∀ i : Fin w.length, step w[i] (s.getD (i + 1) e) (s.getD i e) := by
  induction w generalizing c' s with
  | nil =>
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨hs, h₀, h₁, -⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hs
      simp only [List.length_nil, List.getD_cons_zero] at h₀ h₁
      exact ⟨h₁.symm.trans h₀, by rw [h₀]⟩
  | cons l w ih =>
    constructor
    · rintro ⟨d, s', h, hl, rfl⟩
      obtain ⟨hlen, hc, hd, hst⟩ := ih.1 h
      refine ⟨by simp [hlen], by simpa using hc, by simp, Fin.cases ?_ fun i => ?_⟩
      · show step l (s'.getD 0 e) c'
        rw [hd]
        exact hl
      · simpa using hst i
    · rintro ⟨hlen, hc, h₀, hst⟩
      cases s with
      | nil => simp at hlen
      | cons a s' =>
        simp only [List.getD_cons_zero] at h₀
        subst h₀
        refine ⟨s'.getD 0 e, s', ih.2 ⟨by simpa using hlen, by simpa using hc, rfl, fun i => ?_⟩,
          by simpa using hst 0, rfl⟩
        simpa using hst i.succ

end FoamCat.SymModel
