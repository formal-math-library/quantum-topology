import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.Stack
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum

/-!
# Moving free legs of a Jacobi diagram from one colour to another

For a Jacobi diagram `D` on a skeleton, two sites `x` and `y` and a set `T` of legs, the diagram
`D.recolour x y T` has the same graph, and the legs of `D` at `x` that belong to `T` have been
moved to the site `y`, where they are listed after the legs of `y`. This file proves that the
operation commutes with the renaming of the legs and with the merging of two legs, with the
identification of diagrams at free colours, and with stacking.
-/

namespace Jacobi

/-- The list `l` of the legs at a site once the legs of the set `T` have been moved from a first
site, with list `m`, to a second one: the entries of `l`, without those of `T` when the site is
the first one (`b`), followed by the entries of `m` in `T` when the site is the second one
(`c`). -/
def movedLegs {α : Type*} [DecidableEq α] (b c : Prop) [Decidable b] [Decidable c]
    (T : Finset α) (l m : List α) : List α :=
  l.filter (fun a => ¬ (b ∧ a ∈ T)) ++ if c then m.filter (fun a => a ∈ T) else []

section movedLegs

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (b c : Prop) [Decidable b] [Decidable c]

/-- Membership in the list of legs after a move. -/
theorem mem_movedLegs (T : Finset α) (l m : List α) (a : α) :
    a ∈ movedLegs b c T l m ↔ (a ∈ l ∧ ¬ (b ∧ a ∈ T)) ∨ (c ∧ a ∈ m ∧ a ∈ T) := by
  unfold movedLegs
  by_cases h : c <;> simp [h] <;> tauto

/-- A site that is neither the first nor the second one keeps its list. -/
theorem movedLegs_of_not (hb : ¬ b) (hc : ¬ c) (T : Finset α) (l m : List α) :
    movedLegs b c T l m = l := by
  unfold movedLegs
  simp [hb, hc]

/-- Moving no leg changes no list. -/
theorem movedLegs_empty (l m : List α) : movedLegs b c ∅ l m = l := by
  unfold movedLegs
  simp

/-- An injective renaming of the legs commutes with the move. -/
theorem movedLegs_map (g : α ↪ β) (T : Finset α) (l m : List α) :
    movedLegs b c (T.map g) (l.map g) (m.map g) = (movedLegs b c T l m).map g := by
  unfold movedLegs
  rw [List.map_append, List.filter_map, List.filter_map]
  congr 1
  · congr 2
    funext a
    simp
  · split_ifs
    · congr 2
      funext a
      simp
    · rfl

/-- Reordering the two lists reorders the list after the move. -/
theorem movedLegs_perm (T : Finset α) {l l' m m' : List α} (hl : l.Perm l') (hm : m.Perm m') :
    (movedLegs b c T l m).Perm (movedLegs b c T l' m') := by
  unfold movedLegs
  refine (hl.filter _).append ?_
  split_ifs
  · exact hm.filter _
  · exact List.Perm.refl _

/-- Dropping a leg `q` from the lists commutes with the move. -/
theorem movedLegs_filterMap (q : α) (T : Finset {a : α // a ≠ q}) (l m : List α) :
    movedLegs b c T
        (l.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none)
        (m.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none)
      = (movedLegs b c (T.map (Function.Embedding.subtype _)) l m).filterMap
          fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none := by
  have key : ∀ (P : {a : α // a ≠ q} → Bool) (P' : α → Bool)
      (_ : ∀ a : {a : α // a ≠ q}, P a = P' a.1) (l : List α),
      List.filter P (l.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q})
        else none) = (List.filter P' l).filterMap
          fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none := by
    intro P P' hP l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a ≠ q
      · rw [List.filterMap_cons_some (by rw [dif_pos ha]), List.filter_cons, List.filter_cons,
          hP ⟨a, ha⟩]
        by_cases hPa : P' a = true
        · rw [if_pos hPa, if_pos hPa, List.filterMap_cons_some (by rw [dif_pos ha]), ih]
        · rw [if_neg hPa, if_neg hPa, ih]
      · rw [List.filterMap_cons_none (by rw [dif_neg ha]), List.filter_cons, ih]
        by_cases hPa : P' a = true
        · rw [if_pos hPa, List.filterMap_cons_none (by rw [dif_neg ha])]
        · rw [if_neg hPa]
  unfold movedLegs
  rw [List.filterMap_append]
  congr 1
  · exact key _ _ (fun a => by simp [a.2]) _
  · split_ifs
    · exact key _ _ (fun a => by simp [a.2]) _
    · rfl

/-- The move in a disjoint union of two families of legs, as a list built from the two moves. -/
theorem movedLegs_sum (T₁ : Finset α) (T₂ : Finset β) (l₁ m₁ : List α) (l₂ m₂ : List β) :
    movedLegs b c (T₁.disjSum T₂) (l₁.map Sum.inl ++ l₂.map Sum.inr)
        (m₁.map Sum.inl ++ m₂.map Sum.inr)
      = ((l₁.filter fun a => ¬ (b ∧ a ∈ T₁)).map Sum.inl ++
          (l₂.filter fun a => ¬ (b ∧ a ∈ T₂)).map Sum.inr) ++
        ((if c then m₁.filter (fun a => a ∈ T₁) else []).map Sum.inl ++
          (if c then m₂.filter (fun a => a ∈ T₂) else []).map Sum.inr) := by
  unfold movedLegs
  rw [List.filter_append, List.filter_map, List.filter_map]
  congr 1
  · congr 2
    · congr 1
      funext a
      simp
    · congr 1
      funext a
      simp
  · split_ifs
    · rw [List.filter_append, List.filter_map, List.filter_map]
      congr 2
      · congr 1
        funext a
        simp
      · congr 1
        funext a
        simp
    · rfl

/-- The move in a disjoint union of two families of legs is, up to the order, the list made of
the two moves. -/
theorem movedLegs_sum_perm (T₁ : Finset α) (T₂ : Finset β) (l₁ m₁ : List α) (l₂ m₂ : List β) :
    (movedLegs b c (T₁.disjSum T₂) (l₁.map Sum.inl ++ l₂.map Sum.inr)
        (m₁.map Sum.inl ++ m₂.map Sum.inr)).Perm
      ((movedLegs b c T₁ l₁ m₁).map Sum.inl ++ (movedLegs b c T₂ l₂ m₂).map Sum.inr) := by
  rw [movedLegs_sum]
  unfold movedLegs
  rw [List.map_append, List.map_append]
  generalize List.map Sum.inl (List.filter (fun a => decide ¬ (b ∧ a ∈ T₁)) l₁) = A
  generalize List.map Sum.inr (List.filter (fun a => decide ¬ (b ∧ a ∈ T₂)) l₂) = B
  generalize List.map (Sum.inl : α → α ⊕ β)
    (if c then List.filter (fun a => decide (a ∈ T₁)) m₁ else []) = C
  generalize List.map (Sum.inr : β → α ⊕ β)
    (if c then List.filter (fun a => decide (a ∈ T₂)) m₂ else []) = E
  rw [List.append_assoc, List.append_assoc]
  refine List.Perm.append_left A ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right E List.perm_append_comm

/-- Away from the second site, the move in a disjoint union of two families of legs is the list
made of the two moves. -/
theorem movedLegs_sum_of_not (hc : ¬ c) (T₁ : Finset α) (T₂ : Finset β) (l₁ m₁ : List α)
    (l₂ m₂ : List β) :
    movedLegs b c (T₁.disjSum T₂) (l₁.map Sum.inl ++ l₂.map Sum.inr)
        (m₁.map Sum.inl ++ m₂.map Sum.inr)
      = (movedLegs b c T₁ l₁ m₁).map Sum.inl ++ (movedLegs b c T₂ l₂ m₂).map Sum.inr := by
  rw [movedLegs_sum]
  unfold movedLegs
  simp [hc]

end movedLegs

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The legs at the site `s` once the legs at `x` that belong to `T` have been moved to `y`: the
legs of `s`, without those that leave when `s = x`, followed, when `s = y`, by those that
arrive. -/
def recolourLegs (D : TangleDiagram S) (x y : S) (T : Finset D.L) (s : S) : List D.L :=
  movedLegs (s = x) (s = y) T (D.legs s) (D.legs x)

/-- A leg lies at the site `s` after the move when it was there and has not left, or when it has
arrived. -/
theorem mem_recolourLegs (D : TangleDiagram S) (x y : S) (T : Finset D.L) (s : S) (a : D.L) :
    a ∈ D.recolourLegs x y T s ↔
      (a ∈ D.legs s ∧ ¬ (s = x ∧ a ∈ T)) ∨ (s = y ∧ a ∈ D.legs x ∧ a ∈ T) :=
  mem_movedLegs _ _ _ _ _ _

/-- A site other than `x` and `y` keeps its list of legs. -/
theorem recolourLegs_of_ne (D : TangleDiagram S) {x y : S} (T : Finset D.L) {s : S}
    (hx : s ≠ x) (hy : s ≠ y) : D.recolourLegs x y T s = D.legs s :=
  movedLegs_of_not _ _ hx hy _ _ _

/-- The diagram in which the legs at the site `x` that belong to the set `T` have been moved to
the site `y`, after the legs already there; the graph and the other sites are unchanged. -/
def recolour (D : TangleDiagram S) (x y : S) (T : Finset D.L) : TangleDiagram S :=
  { D with
    legs := D.recolourLegs x y T
    legs_nodup := fun s => by
      unfold recolourLegs movedLegs
      refine List.Nodup.append ((D.legs_nodup s).filter _) ?_ ?_
      · split_ifs
        · exact (D.legs_nodup x).filter _
        · exact List.nodup_nil
      · intro a ha hb
        split_ifs at hb with hs
        · have ha' := List.mem_filter.mp ha
          have hb' := List.mem_filter.mp hb
          by_cases hsx : s = x
          · simp only [decide_eq_true_eq] at ha' hb'
            exact ha'.2 ⟨hsx, hb'.2⟩
          · exact D.legs_disjoint s x hsx ha'.1 hb'.1
        · exact List.not_mem_nil hb
    legs_disjoint := fun s t hst a ha hb => by
      rcases (D.mem_recolourLegs x y T s a).mp ha with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
        rcases (D.mem_recolourLegs x y T t a).mp hb with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
      · exact D.legs_disjoint s t hst h1 h4
      · by_cases hsx : s = x
        · exact h2 ⟨hsx, h6⟩
        · exact D.legs_disjoint s x hsx h1 h5
      · by_cases htx : t = x
        · exact h5 ⟨htx, h3⟩
        · exact D.legs_disjoint t x htx h4 h2
      · exact hst (h1.trans h4.symm)
    legs_cover := fun a => by
      obtain ⟨s, hs⟩ := D.legs_cover a
      by_cases h : s = x ∧ a ∈ T
      · exact ⟨y, (D.mem_recolourLegs x y T y a).mpr (Or.inr ⟨rfl, h.1 ▸ hs, h.2⟩)⟩
      · exact ⟨s, (D.mem_recolourLegs x y T s a).mpr (Or.inl ⟨hs, h⟩)⟩ }

/-- Moving no leg changes nothing. -/
theorem recolour_empty (D : TangleDiagram S) (x y : S) : D.recolour x y ∅ = D := by
  cases D
  exact mk_legs_congr _ (funext fun s => movedLegs_empty _ _ _ _) ..

/-- Renaming the legs commutes with moving legs, the set of moved legs being renamed as well. -/
theorem recolour_permLegs (D : TangleDiagram S) (x y : S) (T : Finset D.L)
    (σ : Equiv.Perm D.L) :
    (D.permLegs σ).recolour x y (T.map σ.toEmbedding) = (D.recolour x y T).permLegs σ :=
  mk_legs_congr _ (funext fun s =>
    movedLegs_map (s = x) (s = y) σ.toEmbedding T (D.legs s) (D.legs x)) ..

/-- Merging two legs commutes with moving legs: a set of legs of the merged diagram is moved
as the same set of legs of the original diagram. -/
theorem recolour_fuse (D : TangleDiagram S) (x y : S) (p q : D.L) (hpq : p ≠ q)
    (T : Finset {l : D.L // l ≠ q}) :
    (D.fuse p q hpq).recolour x y T =
      (D.recolour x y (T.map (Function.Embedding.subtype _))).fuse p q hpq :=
  mk_legs_congr _ (funext fun s =>
    movedLegs_filterMap (s = x) (s = y) q T (D.legs s) (D.legs x)) ..

variable {κ : S → SiteKind}

omit [DecidableEq S] in
/-- Two diagrams on the same vertices and legs with equal graphs, whose lists of legs place the
legs in the same way at every site, are identified. -/
theorem Iso.of_sameLegs {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {G G' : Diagram V L} {legs legs' : S → List L} (hG : G' = G)
    (hlegs : ∀ s, (κ s).SameLegs (legs' s) (legs s)) (h1 h2 h3 h4 h1' h2' h3' h4') :
    Iso κ ⟨V, L, G, legs, h1, h2, h3, h4⟩ ⟨V, L, G', legs', h1', h2', h3', h4'⟩ := by
  subst hG
  refine Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun z => ?_) (fun s => ?_)
  · rw [halfEdgeEquiv_refl]
    rfl
  · have h := hlegs s
    simpa using h

/-- An identification of two diagrams, at kinds for which `x` and `y` are free colours, gives
identifications of the diagrams in which corresponding sets of legs are moved from `x`
to `y`. -/
theorem Iso.exists_recolour {D E : TangleDiagram S} (h : Iso κ D E) {x y : S}
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk) :
    ∃ g : D.L ≃ E.L, (E.legs x).Perm ((D.legs x).map g) ∧
      ∀ T : Finset D.L, Iso κ (D.recolour x y T) (E.recolour x y (T.map g.toEmbedding)) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hperm : ∀ s, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk →
      (E.legs s).Perm ((D.legs s).map g) := by
    intro s hs
    have := hlegs s
    rcases hs with hs | hs <;> rw [hs] at this <;> exact this
  refine ⟨g, hperm x hx, fun T => ⟨f, g, hgraph, fun s => ?_⟩⟩
  change (κ s).SameLegs
    (movedLegs (s = x) (s = y) (T.map g.toEmbedding) (E.legs s) (E.legs x))
    ((movedLegs (s = x) (s = y) T (D.legs s) (D.legs x)).map g.toEmbedding)
  rw [← movedLegs_map]
  by_cases hs : s = x ∨ s = y
  · have hs' : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk := by
      rcases hs with rfl | rfl
      · exact hx
      · exact hy
    have hp := movedLegs_perm (s = x) (s = y) (T.map g.toEmbedding) (hperm s hs') (hperm x hx)
    rcases hs' with hs' | hs' <;> rw [hs'] <;> exact hp
  · rw [not_or] at hs
    rw [movedLegs_of_not _ _ hs.1 hs.2, movedLegs_of_not _ _ hs.1 hs.2]
    exact hlegs s

/-- Stacking two diagrams in which sets of legs have been moved from `x` to the free colour `y`
gives the stacked diagram in which the union of the two sets has been moved. -/
theorem iso_recolour_stack (D E : TangleDiagram S) (x y : S)
    (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk) (T₁ : Finset D.L)
    (T₂ : Finset E.L) :
    Iso κ ((D.recolour x y T₁).stack (E.recolour x y T₂))
      ((D.stack E).recolour x y (T₁.disjSum T₂)) := by
  refine Iso.of_sameLegs rfl (fun s => ?_) ..
  change (κ s).SameLegs
    (movedLegs (s = x) (s = y) (T₁.disjSum T₂) ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr)
      ((D.legs x).map Sum.inl ++ (E.legs x).map Sum.inr))
    ((movedLegs (s = x) (s = y) T₁ (D.legs s) (D.legs x)).map (Sum.inl : D.L → D.L ⊕ E.L) ++
      (movedLegs (s = x) (s = y) T₂ (E.legs s) (E.legs x)).map (Sum.inr : E.L → D.L ⊕ E.L))
  by_cases hsy : s = y
  · have hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk := hsy ▸ hy
    have hp := movedLegs_sum_perm (s = x) (s = y) T₁ T₂ (D.legs s) (D.legs x) (E.legs s)
      (E.legs x)
    rcases hs with hs | hs <;> rw [hs] <;> exact hp
  · rw [movedLegs_sum_of_not _ _ hsy]
    exact SiteKind.SameLegs.refl _ _

end TangleDiagram

end Jacobi
