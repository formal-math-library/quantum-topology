import Canon.Jacobi.UnionAt
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.Sum

/-!
# Products of Jacobi diagrams and the operations on diagrams

The product `Jacobi.TangleDiagram.unionAt` commutes, up to identification of diagrams, with the
exchange of half-edges, the merging of two legs, the renaming of legs and the identification of
diagrams, in each of its two arguments.
-/

namespace Jacobi

namespace TangleDiagram

open Diagram

theorem legs_sumCongr_right {A B : Type*} (c : Prop) [Decidable c] (σ : Equiv.Perm B)
    (P : List A) (l : List B) :
    (if c then P.map Sum.inl else []) ++ (l.map σ).map Sum.inr
      = ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
        (Equiv.sumCongr (Equiv.refl A) σ) := by
  split_ifs <;> simp [Function.comp_def]

theorem legs_sumCongr_left {A B : Type*} (c : Prop) [Decidable c] (σ : Equiv.Perm A)
    (P : List A) (l : List B) :
    (if c then (P.map σ).map Sum.inl else []) ++ l.map Sum.inr
      = ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
        (Equiv.sumCongr σ (Equiv.refl B)) := by
  split_ifs <;> simp [Function.comp_def]

/-- A new point added to the second of two sets. -/
def optionSumRight (A B : Type*) : Option (A ⊕ B) ≃ A ⊕ Option B where
  toFun
    | none => Sum.inr none
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr b) => Sum.inr (some b)
  invFun
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr none => none
    | Sum.inr (some b) => some (Sum.inr b)
  left_inv x := by rcases x with _ | a | b <;> rfl
  right_inv x := by rcases x with a | _ | b <;> rfl

/-- A new point added to the first of two sets. -/
def optionSumLeft (A B : Type*) : Option (A ⊕ B) ≃ Option A ⊕ B where
  toFun
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr b) => Sum.inr b
  invFun
    | Sum.inl none => none
    | Sum.inl (some a) => some (Sum.inl a)
    | Sum.inr b => some (Sum.inr b)
  left_inv x := by rcases x with _ | a | b <;> rfl
  right_inv x := by rcases x with (_ | a) | b <;> rfl

/-- A point removed from the second of two sets. -/
def subtypeSumRight (A : Type*) {B : Type*} (q : B) :
    {l : A ⊕ B // l ≠ Sum.inr q} ≃ A ⊕ {l : B // l ≠ q} where
  toFun
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, fun e => h (congrArg Sum.inr e)⟩
  invFun
    | Sum.inl a => ⟨Sum.inl a, Sum.inl_ne_inr⟩
    | Sum.inr b => ⟨Sum.inr b.1, fun e => b.2 (Sum.inr_injective e)⟩
  left_inv x := by rcases x with ⟨a | b, h⟩ <;> rfl
  right_inv x := by rcases x with a | ⟨b, h⟩ <;> rfl

/-- A point removed from the first of two sets. -/
def subtypeSumLeft {A : Type*} (B : Type*) (q : A) :
    {l : A ⊕ B // l ≠ Sum.inl q} ≃ {l : A // l ≠ q} ⊕ B where
  toFun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, fun e => h (congrArg Sum.inl e)⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  invFun
    | Sum.inl a => ⟨Sum.inl a.1, fun e => a.2 (Sum.inl_injective e)⟩
    | Sum.inr b => ⟨Sum.inr b, Sum.inr_ne_inl⟩
  left_inv x := by rcases x with ⟨a | b, h⟩ <;> rfl
  right_inv x := by rcases x with ⟨a, h⟩ | b <;> rfl

theorem legs_fuse_right {A B : Type*} [DecidableEq A] [DecidableEq B] (c : Prop) [Decidable c]
    (q : B) (P : List A) (l : List B) :
    (if c then P.map Sum.inl else []) ++
        (l.filterMap fun b => if h : b ≠ q then some (⟨b, h⟩ : {b // b ≠ q}) else none).map
          Sum.inr
      = (((if c then P.map Sum.inl else []) ++ l.map Sum.inr).filterMap fun x =>
          if h : x ≠ Sum.inr q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inr q}) else none).map
        (subtypeSumRight A q) := by
  have h1 : ∀ P : List A, ((P.map Sum.inl).filterMap fun x =>
      if h : x ≠ Sum.inr q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inr q}) else none).map
        (subtypeSumRight A q) = P.map Sum.inl := by
    intro P
    rw [List.filterMap_map, List.map_filterMap]
    induction P with
    | nil => rfl
    | cons a P ih => simp [subtypeSumRight]
  have h2 : ((l.map Sum.inr).filterMap fun x =>
      if h : x ≠ Sum.inr q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inr q}) else none).map
        (subtypeSumRight A q)
      = (l.filterMap fun b => if h : b ≠ q then some (⟨b, h⟩ : {b // b ≠ q}) else none).map
          Sum.inr := by
    rw [List.filterMap_map, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun b _ => ?_
    by_cases hb : b = q
    · simp [hb]
    · simp [hb, subtypeSumRight]
  rw [List.filterMap_append, List.map_append, h2]
  split_ifs
  · rw [h1]
  · rfl

theorem legs_fuse_left {A B : Type*} [DecidableEq A] [DecidableEq B] (c : Prop) [Decidable c]
    (q : A) (P : List A) (l : List B) :
    (if c then
        (P.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a // a ≠ q}) else none).map
          Sum.inl
      else []) ++ l.map Sum.inr
      = (((if c then P.map Sum.inl else []) ++ l.map Sum.inr).filterMap fun x =>
          if h : x ≠ Sum.inl q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inl q}) else none).map
        (subtypeSumLeft B q) := by
  have h1 : ((l.map Sum.inr).filterMap fun x =>
      if h : x ≠ Sum.inl q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inl q}) else none).map
        (subtypeSumLeft B q) = l.map Sum.inr := by
    rw [List.filterMap_map, List.map_filterMap]
    induction l with
    | nil => rfl
    | cons a l ih => simp [subtypeSumLeft]
  have h2 : ((P.map Sum.inl).filterMap fun x =>
      if h : x ≠ Sum.inl q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inl q}) else none).map
        (subtypeSumLeft B q)
      = (P.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a // a ≠ q}) else none).map
          Sum.inl := by
    rw [List.filterMap_map, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun b _ => ?_
    by_cases hb : b = q
    · simp [hb]
    · simp [hb, subtypeSumLeft]
  rw [List.filterMap_append, List.map_append, h1]
  split_ifs
  · rw [h2]
  · rfl

theorem sameLegs_unionAt_right {A B B' : Type*} (c : Prop) [Decidable c] (k : SiteKind)
    (g : B ≃ B') (P : List A) (l : List B) (l' : List B') (h : k.SameLegs l' (l.map g))
    (hc : c → k = SiteKind.circle → l' = l.map g) :
    k.SameLegs ((if c then P.map Sum.inl else []) ++ l'.map Sum.inr)
      (((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
        (Equiv.sumCongr (Equiv.refl A) g)) := by
  have e : ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
      (Equiv.sumCongr (Equiv.refl A) g)
      = (if c then P.map Sum.inl else []) ++ (l.map g).map Sum.inr := by
    split_ifs <;> simp [Function.comp_def]
  rw [e]
  by_cases hcc : c
  · by_cases hk : k = SiteKind.circle
    · rw [hc hcc hk]
      exact SiteKind.SameLegs.refl _ _
    · exact (h.map Sum.inr).append_left hk _
  · rw [if_neg hcc, List.nil_append, List.nil_append]
    exact h.map Sum.inr

theorem sameLegs_unionAt_left {A A' B : Type*} (c : Prop) [Decidable c] (k : SiteKind)
    (g : A ≃ A') (P : List A) (P' : List A') (l : List B)
    (h : c → k.SameLegs (P'.map Sum.inl ++ l.map Sum.inr)
      ((P.map g).map Sum.inl ++ l.map Sum.inr)) :
    k.SameLegs ((if c then P'.map Sum.inl else []) ++ l.map Sum.inr)
      (((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
        (Equiv.sumCongr g (Equiv.refl B))) := by
  have e : ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
      (Equiv.sumCongr g (Equiv.refl B))
      = (if c then (P.map g).map Sum.inl else []) ++ l.map Sum.inr := by
    split_ifs <;> simp [Function.comp_def]
  rw [e]
  by_cases hcc : c
  · rw [if_pos hcc, if_pos hcc]
    exact h hcc
  · rw [if_neg hcc, if_neg hcc]
    exact SiteKind.SameLegs.refl _ _

variable {S : Type} [DecidableEq S] {κ : S → SiteKind} (s : S) (D : TangleDiagram Unit)
  (E : TangleDiagram S)

/-- The pairing of a product on the half-edges of its first factor. -/
theorem unionAt_pair_inl (x : HalfEdge D.V D.L) :
    (unionAt s D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inl x))
      = sumEquiv D.V E.V D.L E.L (Sum.inl (D.graph.pair x)) :=
  sum_pair_inl D.graph E.graph x

/-- The pairing of a product on the half-edges of its second factor. -/
theorem unionAt_pair_inr (y : HalfEdge E.V E.L) :
    (unionAt s D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inr y))
      = sumEquiv D.V E.V D.L E.L (Sum.inr (E.graph.pair y)) :=
  sum_pair_inr D.graph E.graph y

/-- Exchanging two half-edges at a vertex of the second factor. -/
theorem iso_unionAt_swapSlots_right (v : E.V) (i j : Fin 3) :
    Iso κ ((unionAt s D E).swapSlots (Sum.inr v) i j) (unionAt s D (E.swapSlots v i j)) :=
  Iso.of_same (sum_conj_swap_right D.graph E.graph (Sum.inl (v, i)) (Sum.inl (v, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- Exchanging two half-edges at a vertex of the first factor. -/
theorem iso_unionAt_swapSlots_left (v : D.V) (i j : Fin 3) :
    Iso κ ((unionAt s D E).swapSlots (Sum.inl v) i j) (unionAt s (D.swapSlots v i j) E) :=
  Iso.of_same (sum_conj_swap_left D.graph E.graph (Sum.inl (v, i)) (Sum.inl (v, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- The IHX exchange at an edge of the second factor. -/
theorem iso_unionAt_ihxSwap_right {v w : E.V} (j : Fin 3)
    (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (hD' : (unionAt s D E).graph.pair (Sum.inl (Sum.inr v, 0)) = Sum.inl (Sum.inr w, 0)) :
    Iso κ ((unionAt s D E).ihxSwap (Sum.inr v) (Sum.inr w) j hD' hj)
      (unionAt s D (E.ihxSwap v w j hD hj)) :=
  Iso.of_same (sum_conj_swap_right D.graph E.graph (Sum.inl (v, 2)) (Sum.inl (w, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- The IHX exchange at an edge of the first factor. -/
theorem iso_unionAt_ihxSwap_left {v w : D.V} (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (hD' : (unionAt s D E).graph.pair (Sum.inl (Sum.inl v, 0)) = Sum.inl (Sum.inl w, 0)) :
    Iso κ ((unionAt s D E).ihxSwap (Sum.inl v) (Sum.inl w) j hD' hj)
      (unionAt s (D.ihxSwap v w j hD hj) E) :=
  Iso.of_same (sum_conj_swap_left D.graph E.graph (Sum.inl (v, 2)) (Sum.inl (w, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- An edge between slots `0` of two vertices of the second factor is such an edge of the
product. -/
theorem unionAt_pair_inr_zero {v w : E.V}
    (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (unionAt s D E).graph.pair (Sum.inl (Sum.inr v, 0)) = Sum.inl (Sum.inr w, 0) := by
  have h := unionAt_pair_inr s D E (Sum.inl (v, 0))
  rw [hD] at h
  exact h

/-- An edge between slots `0` of two vertices of the first factor is such an edge of the
product. -/
theorem unionAt_pair_inl_zero {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (unionAt s D E).graph.pair (Sum.inl (Sum.inl v, 0)) = Sum.inl (Sum.inl w, 0) := by
  have h := unionAt_pair_inl s D E (Sum.inl (v, 0))
  rw [hD] at h
  exact h

/-- Renaming the legs of the second factor. -/
theorem iso_unionAt_permLegs_right (σ : Equiv.Perm E.L) :
    Iso κ ((unionAt s D E).permLegs (Equiv.sumCongr (Equiv.refl D.L) σ))
      (unionAt s D (E.permLegs σ)) :=
  Iso.of_same rfl (fun t => legs_sumCongr_right (t = s) σ (D.legs ()) (E.legs t)) _ _ _ _ _ _ _ _

/-- Renaming the legs of the first factor. -/
theorem iso_unionAt_permLegs_left (σ : Equiv.Perm D.L) :
    Iso κ ((unionAt s D E).permLegs (Equiv.sumCongr σ (Equiv.refl E.L)))
      (unionAt s (D.permLegs σ) E) :=
  Iso.of_same rfl (fun t => legs_sumCongr_left (t = s) σ (D.legs ()) (E.legs t)) _ _ _ _ _ _ _ _

/-- Merging two legs of the second factor. -/
theorem iso_unionAt_fuse_right {p q : E.L} (hpq : p ≠ q)
    (hpq' : (Sum.inr p : D.L ⊕ E.L) ≠ Sum.inr q) :
    Iso κ ((unionAt s D E).fuse (Sum.inr p) (Sum.inr q) hpq') (unionAt s D (E.fuse p q hpq)) := by
  refine Iso.of_fuse (unionAt s D E) hpq' (optionSumRight D.V E.V) (subtypeSumRight D.L q)
    (fun x => ?_) ?_ (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective x
    have key : ∀ z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
        halfEdgeEquiv (optionSumRight D.V E.V) (subtypeSumRight D.L q)
          (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl (sumEquiv D.V E.V D.L E.L z)))
        = sumEquiv D.V (Option E.V) D.L {l : E.L // l ≠ q}
          (Sum.map id (fun w => fuseEquiv p q hpq (Sum.inl w)) z) := by
      rintro ((⟨d, i⟩ | l) | (⟨e, i⟩ | l))
      · rfl
      · rw [sumEquiv_inl_inr, fuseEquiv_inl_inr_of_ne _ _ _ Sum.inl_ne_inr Sum.inl_ne_inr]
        rfl
      · rfl
      · rw [sumEquiv_inr_inr]
        by_cases hq : l = q
        · subst hq
          rw [fuseEquiv_inl_inr_right]
          simp only [Sum.map_inr, fuseEquiv_inl_inr_right]
          rfl
        · by_cases hp : l = p
          · subst hp
            rw [fuseEquiv_inl_inr_left]
            simp only [Sum.map_inr, fuseEquiv_inl_inr_left]
            rfl
          · rw [fuseEquiv_inl_inr_of_ne _ _ _ (fun e => hq (Sum.inr_injective e))
              (fun e => hp (Sum.inr_injective e))]
            simp only [Sum.map_inr, fuseEquiv_inl_inr_of_ne p q hpq hq hp]
            rfl
    rcases x with y | w
    · refine (congrArg _ (key (Sum.inl y))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumRight D.V E.V)
        (subtypeSumRight D.L q) (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl z)))
        (unionAt_pair_inl s D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      exact unionAt_pair_inl s D (E.fuse p q hpq) y
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumRight D.V E.V)
        (subtypeSumRight D.L q) (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl z)))
        (unionAt_pair_inr s D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      refine (unionAt_pair_inr s D (E.fuse p q hpq) _).trans ?_
      exact congrArg (fun z => sumEquiv D.V (Option E.V) D.L {l : E.L // l ≠ q} (Sum.inr z))
        (fuse_pair_emb E hpq w)
  · have h := unionAt_pair_inr s D (E.fuse p q hpq) (Sum.inl (none, 0))
    rw [fuse_pair_none_zero] at h
    exact h
  · exact SiteKind.SameLegs.of_eq _ (legs_fuse_right (t = s) q (D.legs ()) (E.legs t))

/-- Merging two legs of the first factor. -/
theorem iso_unionAt_fuse_left {p q : D.L} (hpq : p ≠ q)
    (hpq' : (Sum.inl p : D.L ⊕ E.L) ≠ Sum.inl q) :
    Iso κ ((unionAt s D E).fuse (Sum.inl p) (Sum.inl q) hpq') (unionAt s (D.fuse p q hpq) E) := by
  refine Iso.of_fuse (unionAt s D E) hpq' (optionSumLeft D.V E.V) (subtypeSumLeft E.L q)
    (fun x => ?_) ?_ (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective x
    have key : ∀ z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
        halfEdgeEquiv (optionSumLeft D.V E.V) (subtypeSumLeft E.L q)
          (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl (sumEquiv D.V E.V D.L E.L z)))
        = sumEquiv (Option D.V) E.V {l : D.L // l ≠ q} E.L
          (Sum.map (fun w => fuseEquiv p q hpq (Sum.inl w)) id z) := by
      rintro ((⟨d, i⟩ | l) | (⟨e, i⟩ | l))
      · rfl
      · rw [sumEquiv_inl_inr]
        by_cases hq : l = q
        · subst hq
          rw [fuseEquiv_inl_inr_right]
          simp only [Sum.map_inl, fuseEquiv_inl_inr_right]
          rfl
        · by_cases hp : l = p
          · subst hp
            rw [fuseEquiv_inl_inr_left]
            simp only [Sum.map_inl, fuseEquiv_inl_inr_left]
            rfl
          · rw [fuseEquiv_inl_inr_of_ne _ _ _ (fun e => hq (Sum.inl_injective e))
              (fun e => hp (Sum.inl_injective e))]
            simp only [Sum.map_inl, fuseEquiv_inl_inr_of_ne p q hpq hq hp]
            rfl
      · rfl
      · rw [sumEquiv_inr_inr, fuseEquiv_inl_inr_of_ne _ _ _ Sum.inr_ne_inl Sum.inr_ne_inl]
        rfl
    rcases x with y | w
    · refine (congrArg _ (key (Sum.inl y))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumLeft D.V E.V)
        (subtypeSumLeft E.L q) (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl z)))
        (unionAt_pair_inl s D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      refine (unionAt_pair_inl s (D.fuse p q hpq) E _).trans ?_
      exact congrArg (fun z => sumEquiv (Option D.V) E.V {l : D.L // l ≠ q} E.L (Sum.inl z))
        (fuse_pair_emb D hpq y)
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumLeft D.V E.V)
        (subtypeSumLeft E.L q) (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl z)))
        (unionAt_pair_inr s D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      exact unionAt_pair_inr s (D.fuse p q hpq) E w
  · have h := unionAt_pair_inl s (D.fuse p q hpq) E (Sum.inl (none, 0))
    rw [fuse_pair_none_zero] at h
    exact h
  · exact SiteKind.SameLegs.of_eq _ (legs_fuse_left (t = s) q (D.legs ()) (E.legs t))

/-- Identified second factors give identified products, when at a circle `s` the lists of the
two factors agree exactly. -/
theorem iso_unionAt_right {E E' : TangleDiagram S} (f : E.V ≃ E'.V) (g : E.L ≃ E'.L)
    (hg : E'.graph = E.graph.map (halfEdgeEquiv f g))
    (hl : ∀ t, (κ t).SameLegs (E'.legs t) ((E.legs t).map g))
    (hs : κ s = SiteKind.circle → E'.legs s = (E.legs s).map g) :
    Iso κ (unionAt s D E) (unionAt s D E') := by
  refine Iso.of_pair (Equiv.sumCongr (Equiv.refl D.V) f) (Equiv.sumCongr (Equiv.refl D.L) g)
    (fun x => ?_) (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective x
    have key : ∀ z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
        halfEdgeEquiv (Equiv.sumCongr (Equiv.refl D.V) f) (Equiv.sumCongr (Equiv.refl D.L) g)
          (sumEquiv D.V E.V D.L E.L z)
        = sumEquiv D.V E'.V D.L E'.L (Sum.map id (halfEdgeEquiv f g) z) := by
      rintro ((⟨d, i⟩ | l) | (⟨e, i⟩ | l)) <;> rfl
    rcases x with y | w
    · refine (congrArg _ (key (Sum.inl y))).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumCongr (Equiv.refl D.V) f)
        (Equiv.sumCongr (Equiv.refl D.L) g)) (unionAt_pair_inl s D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      exact unionAt_pair_inl s D E' y
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumCongr (Equiv.refl D.V) f)
        (Equiv.sumCongr (Equiv.refl D.L) g)) (unionAt_pair_inr s D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      refine (unionAt_pair_inr s D E' _).trans ?_
      exact congrArg (fun z => sumEquiv D.V E'.V D.L E'.L (Sum.inr z)) (Iso.pair_eq hg w)
  · exact sameLegs_unionAt_right (t = s) (κ t) g (D.legs ()) (E.legs t) (E'.legs t) (hl t)
      (fun hts => hts ▸ hs)

/-- Identified first factors give identified products, when their lists of legs, followed by the
legs that the second factor has at `s`, place the legs in the same way. -/
theorem iso_unionAt_left {D D' : TangleDiagram Unit} (E : TangleDiagram S) (f : D.V ≃ D'.V)
    (g : D.L ≃ D'.L) (hg : D'.graph = D.graph.map (halfEdgeEquiv f g))
    (hl : (κ s).SameLegs ((D'.legs ()).map Sum.inl ++ (E.legs s).map Sum.inr)
      (((D.legs ()).map g).map Sum.inl ++ (E.legs s).map Sum.inr)) :
    Iso κ (unionAt s D E) (unionAt s D' E) := by
  refine Iso.of_pair (Equiv.sumCongr f (Equiv.refl E.V)) (Equiv.sumCongr g (Equiv.refl E.L))
    (fun x => ?_) (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective x
    have key : ∀ z : HalfEdge D.V D.L ⊕ HalfEdge E.V E.L,
        halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl E.V)) (Equiv.sumCongr g (Equiv.refl E.L))
          (sumEquiv D.V E.V D.L E.L z)
        = sumEquiv D'.V E.V D'.L E.L (Sum.map (halfEdgeEquiv f g) id z) := by
      rintro ((⟨d, i⟩ | l) | (⟨e, i⟩ | l)) <;> rfl
    rcases x with y | w
    · refine (congrArg _ (key (Sum.inl y))).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl E.V))
        (Equiv.sumCongr g (Equiv.refl E.L))) (unionAt_pair_inl s D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      refine (unionAt_pair_inl s D' E _).trans ?_
      exact congrArg (fun z => sumEquiv D'.V E.V D'.L E.L (Sum.inl z)) (Iso.pair_eq hg y)
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl E.V))
        (Equiv.sumCongr g (Equiv.refl E.L))) (unionAt_pair_inr s D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      exact unionAt_pair_inr s D' E w
  · exact sameLegs_unionAt_left (t = s) (κ t) g (D.legs ()) (D'.legs ()) (E.legs t)
      (fun hts => hts ▸ hl)

end TangleDiagram

end Jacobi
