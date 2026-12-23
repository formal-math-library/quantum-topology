import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.SetLegs
import Mathlib.Tactic.Abel

/-!
# Sliding a leg along the skeleton

Moving a leg across its neighbours on a component of the skeleton changes the class of a diagram
by the classes of the diagrams in which the leg is merged into the legs it has passed.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind}

/-- The bijection between the legs that remain when `q` is merged into `a` and those that remain
when `a` is merged into `q`: the merged leg corresponds to the merged leg. -/
def flipLegs {L : Type*} [DecidableEq L] (a q : L) (haq : a ≠ q) :
    {l : L // l ≠ q} ≃ {l : L // l ≠ a} where
  toFun x := if h : x.1 = a then ⟨q, haq.symm⟩ else ⟨x.1, h⟩
  invFun y := if h : y.1 = q then ⟨a, haq⟩ else ⟨y.1, h⟩
  left_inv x := by
    by_cases h : x.1 = a
    · simp only [h, dite_true]
      exact Subtype.ext h.symm
    · simp [h, x.2]
  right_inv y := by
    by_cases h : y.1 = q
    · simp only [h, dite_true]
      exact Subtype.ext h.symm
    · simp [h, y.2]

theorem flipLegs_self {L : Type*} [DecidableEq L] (a q : L) (haq : a ≠ q) :
    flipLegs a q haq ⟨a, haq⟩ = ⟨q, haq.symm⟩ := by
  simp [flipLegs]

theorem flipLegs_of_ne {L : Type*} [DecidableEq L] (a q : L) (haq : a ≠ q) {l : L} (hq : l ≠ q)
    (ha : l ≠ a) : flipLegs a q haq ⟨l, hq⟩ = ⟨l, ha⟩ := by
  simp [flipLegs, ha]

theorem filterMap_flipLegs_of_notMem {L : Type*} [DecidableEq L] (a q : L) (haq : a ≠ q)
    (l : List L) (ha : a ∉ l) (hq : q ∉ l) :
    l.filterMap (fun x => if h : x ≠ a then some (⟨x, h⟩ : {x : L // x ≠ a}) else none)
      = (l.filterMap fun x => if h : x ≠ q then some (⟨x, h⟩ : {x : L // x ≠ q}) else none).map
        (flipLegs a q haq) := by
  rw [List.map_filterMap]
  refine List.filterMap_congr fun x hx => ?_
  have h1 : x ≠ a := fun h => ha (h ▸ hx)
  have h2 : x ≠ q := fun h => hq (h ▸ hx)
  simp [h1, h2, flipLegs_of_ne a q haq h2 h1]

/-- Dropping `a` from a list in which `q` follows `a`, or dropping `q` and renaming `a` to `q`,
gives the same list. -/
theorem filterMap_flipLegs {L : Type*} [DecidableEq L] (a q : L) (haq : a ≠ q)
    (u w : List L) (hl : (u ++ a :: q :: w).Nodup) :
    (u ++ a :: q :: w).filterMap
        (fun x => if h : x ≠ a then some (⟨x, h⟩ : {x : L // x ≠ a}) else none)
      = ((u ++ a :: q :: w).filterMap
        fun x => if h : x ≠ q then some (⟨x, h⟩ : {x : L // x ≠ q}) else none).map
        (flipLegs a q haq) := by
  have hu : a ∉ u ∧ q ∉ u := by
    rw [List.nodup_append] at hl
    exact ⟨fun h => hl.2.2 a h a (by simp) rfl, fun h => hl.2.2 q h q (by simp) rfl⟩
  have hw : a ∉ w ∧ q ∉ w := by
    have h2 := (List.nodup_append.mp hl).2.1
    rw [List.nodup_cons, List.nodup_cons] at h2
    exact ⟨fun h => h2.1 (List.mem_cons_of_mem _ h), h2.2.1⟩
  rw [List.filterMap_append, List.filterMap_append, List.map_append,
    filterMap_flipLegs_of_notMem a q haq u hu.1 hu.2, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_cons, List.filterMap_cons,
    filterMap_flipLegs_of_notMem a q haq w hw.1 hw.2]
  simp [haq, haq.symm, flipLegs_self]

/-- The pairing of a diagram in which two half-edges at a vertex are exchanged. -/
theorem swapSlots_pair (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (x : HalfEdge D.V D.L) :
    (D.swapSlots v i j).graph.pair x
      = Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
        (D.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) x)) := by
  change (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair x = _
  rw [Diagram.map_pair, Equiv.symm_swap]

/-- Merging `q` into its left neighbour `a` on the skeleton, or `a` into `q`, gives diagrams that
differ by the orientation of the new vertex. -/
theorem iso_fuse_flip (X : TangleDiagram S) {a q : X.L} (haq : a ≠ q) (hqa : q ≠ a) {s : S}
    {u w : List X.L} (hl : X.legs s = u ++ a :: q :: w) :
    Iso κ (X.fuse a q haq) ((X.fuse q a hqa).swapSlots none 1 2) := by
  refine Iso.of_fuse X haq (Equiv.refl _) (flipLegs a q haq) (fun x => ?_) ?_ (fun t => ?_)
  · have key : ∀ x : HalfEdge X.V X.L,
        halfEdgeEquiv (Equiv.refl (Option X.V)) (flipLegs a q haq)
          (fuseEquiv a q haq (Sum.inl x))
        = Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
          (fuseEquiv q a hqa (Sum.inl x)) := by
      rintro (⟨v, i⟩ | l)
      · rw [fuseEquiv_inl_inl, fuseEquiv_inl_inl, Equiv.swap_apply_of_ne_of_ne] <;> simp
      · by_cases h1 : l = q
        · subst h1
          rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_left, Equiv.swap_apply_right]
          rfl
        · by_cases h2 : l = a
          · subst h2
            rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_right, Equiv.swap_apply_left]
            rfl
          · rw [fuseEquiv_inl_inr_of_ne a q haq h1 h2, fuseEquiv_inl_inr_of_ne q a hqa h2 h1,
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
            change Sum.inr (flipLegs a q haq ⟨l, h1⟩) = _
            rw [flipLegs_of_ne a q haq h1 h2]
    refine (congrArg _ (key x)).trans ?_
    refine Eq.trans ?_ (key (X.graph.pair x)).symm
    refine (swapSlots_pair (X.fuse q a hqa) none 1 2 _).trans ?_
    refine congrArg (Equiv.swap _ _) ?_
    refine Eq.trans (congrArg _ (Equiv.swap_apply_self _ _ _)) ?_
    exact fuse_pair_emb X hqa x
  · refine (swapSlots_pair (X.fuse q a hqa) none 1 2 _).trans ?_
    have e1 : Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
        (Sum.inl (none, 0) : HalfEdge (Option X.V) {l : X.L // l ≠ a}) = Sum.inl (none, 0) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    refine (congrArg (fun z => Equiv.swap (Sum.inl (none, 1)) (Sum.inl (none, 2))
      ((X.fuse q a hqa).graph.pair z)) e1).trans ?_
    refine (congrArg (Equiv.swap _ _) (fuse_pair_none_zero X hqa)).trans ?_
    refine Eq.trans ?_ (congrArg Sum.inr (flipLegs_self a q haq).symm)
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  · refine SiteKind.SameLegs.of_eq _ ?_
    by_cases hts : t = s
    · subst hts
      have hnd := X.legs_nodup t
      rw [hl] at hnd
      have h := filterMap_flipLegs a q haq u w hnd
      rw [← hl] at h
      exact h
    · have ha : a ∉ X.legs t := fun h =>
        X.legs_disjoint t s hts h (by rw [hl]; simp)
      have hq : q ∉ X.legs t := fun h =>
        X.legs_disjoint t s hts h (by rw [hl]; simp)
      exact filterMap_flipLegs_of_notMem a q haq (X.legs t) ha hq

variable {k : Type*} [CommRing k]

/-- Merging `q` into its left neighbour `a`, or `a` into `q`, gives opposite classes. -/
theorem of_fuse_flip (X : TangleDiagram S) {a q : X.L} (haq : a ≠ q) (hqa : q ≠ a) {s : S}
    {u w : List X.L} (hl : X.legs s = u ++ a :: q :: w) :
    TangleSpace.of k κ (X.fuse a q haq) = - TangleSpace.of k κ (X.fuse q a hqa) := by
  have h := TangleSpace.of_iso (k := k) (iso_fuse_flip (κ := κ) X haq hqa hl)
  rw [← h]
  exact TangleSpace.of_swapSlots (X.fuse q a hqa) none (by decide)

variable [DecidableEq S]

/-- The class of the diagram in which the leg `a` is merged into the leg `q` and the remaining
legs at `s` are listed as `m`; zero for `q = a`. -/
def slideTerm (k : Type*) [CommRing k] (κ : S → SiteKind) (F : TangleDiagram S) (s : S) (a : F.L)
    (m : List {l : F.L // l ≠ a}) (q : F.L) : TangleSpace k κ :=
  if h : q ≠ a then TangleSpace.of k κ (F.fuseSetLegs s q a h m) else 0

/-- Moving a leg `a` on the skeleton across its right neighbour `q`. -/
theorem of_setLegs_step (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {a q : F.L} {u w : List F.L}
    (h : (u ++ a :: q :: w).Perm (F.legs s)) :
    TangleSpace.of k κ (F.setLegs s (u ++ a :: q :: w))
      - TangleSpace.of k κ (F.setLegs s (u ++ q :: a :: w))
      = - slideTerm k κ F s a ((u ++ q :: w).filterMap (F.keepLeg a)) q := by
  have hnd : (u ++ a :: q :: w).Nodup := h.nodup_iff.mpr (F.legs_nodup s)
  have haq : a ≠ q := by
    have h2 := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons] at h2
    exact fun e => h2.1 (e ▸ List.mem_cons_self)
  have hl : (F.setLegs s (u ++ a :: q :: w)).legs s = u ++ a :: q :: w := setLegs_legs_self F h
  have h1 := TangleSpace.of_stu (k := k) (κ := κ) (F.setLegs s (u ++ a :: q :: w)) haq hs hl
  rw [setLegs_permLegs_swap F s h] at h1
  rw [← h1, of_fuse_flip (F.setLegs s (u ++ a :: q :: w)) haq haq.symm hl,
    setLegs_fuse F s h q a haq.symm, slideTerm, dif_pos haq.symm]
  congr 3
  rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, keepLeg_self]

/-- Moving a leg `a` on the skeleton across the legs `r` to its right changes the class by the
classes of the diagrams in which `a` is merged into a leg of `r`. -/
theorem of_setLegs_slide (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (a : F.L) (r l₂ : List F.L) :
    ∀ l₁ : List F.L, (l₁ ++ a :: (r ++ l₂)).Perm (F.legs s) →
    TangleSpace.of k κ (F.setLegs s (l₁ ++ a :: (r ++ l₂)))
      - TangleSpace.of k κ (F.setLegs s (l₁ ++ r ++ a :: l₂))
      = - (r.map (slideTerm k κ F s a ((l₁ ++ r ++ l₂).filterMap (F.keepLeg a)))).sum := by
  induction r with
  | nil =>
    intro l₁ _
    simp
  | cons q r ih =>
    intro l₁ h
    have h' : ((l₁ ++ [q]) ++ a :: (r ++ l₂)).Perm (F.legs s) := by
      refine List.Perm.trans ?_ h
      rw [List.append_assoc]
      exact List.Perm.append_left l₁ (List.Perm.swap a q _)
    have e1 := of_setLegs_step (k := k) (κ := κ) F hs (u := l₁) (w := r ++ l₂) (a := a) (q := q) h
    have e2 := ih (l₁ ++ [q]) h'
    have l1 : l₁ ++ [q] ++ a :: (r ++ l₂) = l₁ ++ q :: a :: (r ++ l₂) := by simp
    have l2 : l₁ ++ [q] ++ r ++ a :: l₂ = l₁ ++ (q :: r) ++ a :: l₂ := by simp
    have l3 : l₁ ++ [q] ++ r ++ l₂ = l₁ ++ (q :: r) ++ l₂ := by simp
    have l4 : l₁ ++ q :: (r ++ l₂) = l₁ ++ (q :: r) ++ l₂ := by simp
    rw [l1, l2, l3] at e2
    rw [l4] at e1
    rw [List.map_cons, List.sum_cons, neg_add, ← e1, ← e2]
    simp only [List.cons_append]
    abel

end TangleDiagram

end Jacobi
