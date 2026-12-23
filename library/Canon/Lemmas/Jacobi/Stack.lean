import Canon.Jacobi.StackDiagram
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# Stacking Jacobi diagrams respects the relations

The stacked diagram `Jacobi.TangleDiagram.stack D E` commutes, up to identification of diagrams,
with the exchange of half-edges, the merging of two legs, the renaming of legs and the
identification of diagrams in each of its two arguments, as long as no site is a circle. Hence its
class depends only on the classes of `D` and of `E`. Stacking is associative up to identification,
the empty diagram is a unit on both sides, and degrees add.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

theorem stack_legs_sumCongr_right {A B : Type*} (σ : Equiv.Perm B) (P : List A) (l : List B) :
    P.map Sum.inl ++ (l.map σ).map Sum.inr
      = (P.map Sum.inl ++ l.map Sum.inr).map (Equiv.sumCongr (Equiv.refl A) σ) := by
  simp [Function.comp_def]

theorem stack_legs_sumCongr_left {A B : Type*} (σ : Equiv.Perm A) (P : List A) (l : List B) :
    (P.map σ).map Sum.inl ++ l.map Sum.inr
      = (P.map Sum.inl ++ l.map Sum.inr).map (Equiv.sumCongr σ (Equiv.refl B)) := by
  simp [Function.comp_def]

theorem stack_legs_fuse_right {A B : Type*} [DecidableEq A] [DecidableEq B] (q : B) (P : List A)
    (l : List B) :
    P.map Sum.inl ++
        (l.filterMap fun b => if h : b ≠ q then some (⟨b, h⟩ : {b // b ≠ q}) else none).map
          Sum.inr
      = ((P.map Sum.inl ++ l.map Sum.inr).filterMap fun x =>
          if h : x ≠ Sum.inr q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inr q}) else none).map
        (subtypeSumRight A q) := by
  have h := legs_fuse_right True q P l
  rwa [if_pos trivial] at h

theorem stack_legs_fuse_left {A B : Type*} [DecidableEq A] [DecidableEq B] (q : A) (P : List A)
    (l : List B) :
    (P.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a // a ≠ q}) else none).map Sum.inl
        ++ l.map Sum.inr
      = ((P.map Sum.inl ++ l.map Sum.inr).filterMap fun x =>
          if h : x ≠ Sum.inl q then some (⟨x, h⟩ : {x : A ⊕ B // x ≠ Sum.inl q}) else none).map
        (subtypeSumLeft B q) := by
  have h := legs_fuse_left True q P l
  rwa [if_pos trivial, if_pos trivial] at h

theorem stack_legs_sumAssoc {A B C : Type*} (P : List A) (Q : List B) (l : List C) :
    P.map Sum.inl ++ (Q.map Sum.inl ++ l.map Sum.inr).map Sum.inr
      = ((P.map Sum.inl ++ Q.map Sum.inr).map Sum.inl ++ l.map Sum.inr).map
        (Equiv.sumAssoc A B C) := by
  simp [Function.comp_def]

theorem stack_legs_emptySum {B : Type*} (l : List B) :
    ((([] : List Empty).map Sum.inl) ++ l.map Sum.inr).map (Equiv.emptySum Empty B) = l := by
  simp [Function.comp_def]

theorem stack_legs_sumEmpty {B : Type*} (l : List B) :
    (l.map Sum.inl ++ (([] : List Empty).map Sum.inr)).map (Equiv.sumEmpty B Empty) = l := by
  simp [Function.comp_def]

theorem stack_legs_comm_of_nil {A B : Type*} (P : List A) (Q : List B) (h : P = [] ∨ Q = []) :
    Q.map (Sum.inl : B → B ⊕ A) ++ P.map Sum.inr = P.map Sum.inr ++ Q.map Sum.inl := by
  rcases h with rfl | rfl <;> simp

variable {S : Type} {κ : S → SiteKind} (D E : TangleDiagram S)

/-- The pairing of a stacked diagram on the half-edges of its first factor. -/
theorem stack_pair_inl (x : HalfEdge D.V D.L) :
    (stack D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inl x))
      = sumEquiv D.V E.V D.L E.L (Sum.inl (D.graph.pair x)) :=
  sum_pair_inl D.graph E.graph x

/-- The pairing of a stacked diagram on the half-edges of its second factor. -/
theorem stack_pair_inr (y : HalfEdge E.V E.L) :
    (stack D E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inr y))
      = sumEquiv D.V E.V D.L E.L (Sum.inr (E.graph.pair y)) :=
  sum_pair_inr D.graph E.graph y

/-- Exchanging two half-edges at a vertex of the second factor. -/
theorem iso_stack_swapSlots_right (v : E.V) (i j : Fin 3) :
    Iso κ ((stack D E).swapSlots (Sum.inr v) i j) (stack D (E.swapSlots v i j)) :=
  Iso.of_same (sum_conj_swap_right D.graph E.graph (Sum.inl (v, i)) (Sum.inl (v, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- Exchanging two half-edges at a vertex of the first factor. -/
theorem iso_stack_swapSlots_left (v : D.V) (i j : Fin 3) :
    Iso κ ((stack D E).swapSlots (Sum.inl v) i j) (stack (D.swapSlots v i j) E) :=
  Iso.of_same (sum_conj_swap_left D.graph E.graph (Sum.inl (v, i)) (Sum.inl (v, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- The IHX exchange at an edge of the second factor. -/
theorem iso_stack_ihxSwap_right {v w : E.V} (j : Fin 3)
    (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (hD' : (stack D E).graph.pair (Sum.inl (Sum.inr v, 0)) = Sum.inl (Sum.inr w, 0)) :
    Iso κ ((stack D E).ihxSwap (Sum.inr v) (Sum.inr w) j hD' hj)
      (stack D (E.ihxSwap v w j hD hj)) :=
  Iso.of_same (sum_conj_swap_right D.graph E.graph (Sum.inl (v, 2)) (Sum.inl (w, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- The IHX exchange at an edge of the first factor. -/
theorem iso_stack_ihxSwap_left {v w : D.V} (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (hD' : (stack D E).graph.pair (Sum.inl (Sum.inl v, 0)) = Sum.inl (Sum.inl w, 0)) :
    Iso κ ((stack D E).ihxSwap (Sum.inl v) (Sum.inl w) j hD' hj)
      (stack (D.ihxSwap v w j hD hj) E) :=
  Iso.of_same (sum_conj_swap_left D.graph E.graph (Sum.inl (v, 2)) (Sum.inl (w, j)))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- An edge between slots `0` of two vertices of the second factor is such an edge of the
stacked diagram. -/
theorem stack_pair_inr_zero {v w : E.V}
    (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (stack D E).graph.pair (Sum.inl (Sum.inr v, 0)) = Sum.inl (Sum.inr w, 0) := by
  have h := stack_pair_inr D E (Sum.inl (v, 0))
  rw [hD] at h
  exact h

/-- An edge between slots `0` of two vertices of the first factor is such an edge of the
stacked diagram. -/
theorem stack_pair_inl_zero {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    (stack D E).graph.pair (Sum.inl (Sum.inl v, 0)) = Sum.inl (Sum.inl w, 0) := by
  have h := stack_pair_inl D E (Sum.inl (v, 0))
  rw [hD] at h
  exact h

/-- Renaming the legs of the second factor. -/
theorem iso_stack_permLegs_right (σ : Equiv.Perm E.L) :
    Iso κ ((stack D E).permLegs (Equiv.sumCongr (Equiv.refl D.L) σ)) (stack D (E.permLegs σ)) :=
  Iso.of_same rfl (fun t => stack_legs_sumCongr_right σ (D.legs t) (E.legs t)) _ _ _ _ _ _ _ _

/-- Renaming the legs of the first factor. -/
theorem iso_stack_permLegs_left (σ : Equiv.Perm D.L) :
    Iso κ ((stack D E).permLegs (Equiv.sumCongr σ (Equiv.refl E.L))) (stack (D.permLegs σ) E) :=
  Iso.of_same rfl (fun t => stack_legs_sumCongr_left σ (D.legs t) (E.legs t)) _ _ _ _ _ _ _ _

/-- Merging two legs of the second factor. -/
theorem iso_stack_fuse_right {p q : E.L} (hpq : p ≠ q)
    (hpq' : (Sum.inr p : D.L ⊕ E.L) ≠ Sum.inr q) :
    Iso κ ((stack D E).fuse (Sum.inr p) (Sum.inr q) hpq') (stack D (E.fuse p q hpq)) := by
  refine Iso.of_fuse (stack D E) hpq' (optionSumRight D.V E.V) (subtypeSumRight D.L q)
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
        (stack_pair_inl D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      exact stack_pair_inl D (E.fuse p q hpq) y
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumRight D.V E.V)
        (subtypeSumRight D.L q) (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl z)))
        (stack_pair_inr D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      refine (stack_pair_inr D (E.fuse p q hpq) _).trans ?_
      exact congrArg (fun z => sumEquiv D.V (Option E.V) D.L {l : E.L // l ≠ q} (Sum.inr z))
        (fuse_pair_emb E hpq w)
  · have h := stack_pair_inr D (E.fuse p q hpq) (Sum.inl (none, 0))
    rw [fuse_pair_none_zero] at h
    exact h
  · exact SiteKind.SameLegs.of_eq _ (stack_legs_fuse_right q (D.legs t) (E.legs t))

/-- Merging two legs of the first factor. -/
theorem iso_stack_fuse_left {p q : D.L} (hpq : p ≠ q)
    (hpq' : (Sum.inl p : D.L ⊕ E.L) ≠ Sum.inl q) :
    Iso κ ((stack D E).fuse (Sum.inl p) (Sum.inl q) hpq') (stack (D.fuse p q hpq) E) := by
  refine Iso.of_fuse (stack D E) hpq' (optionSumLeft D.V E.V) (subtypeSumLeft E.L q)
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
        (stack_pair_inl D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      refine (stack_pair_inl (D.fuse p q hpq) E _).trans ?_
      exact congrArg (fun z => sumEquiv (Option D.V) E.V {l : D.L // l ≠ q} E.L (Sum.inl z))
        (fuse_pair_emb D hpq y)
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumLeft D.V E.V)
        (subtypeSumLeft E.L q) (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl z)))
        (stack_pair_inr D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      exact stack_pair_inr (D.fuse p q hpq) E w
  · have h := stack_pair_inl (D.fuse p q hpq) E (Sum.inl (none, 0))
    rw [fuse_pair_none_zero] at h
    exact h
  · exact SiteKind.SameLegs.of_eq _ (stack_legs_fuse_left q (D.legs t) (E.legs t))

/-- Second factors whose graphs correspond under bijections of their vertices and legs give
identified stacked diagrams, as soon as the lists of the two stacked diagrams place the legs in
the same way. -/
theorem iso_stack_right_of {E E' : TangleDiagram S} (f : E.V ≃ E'.V) (g : E.L ≃ E'.L)
    (hg : E'.graph = E.graph.map (halfEdgeEquiv f g))
    (hl : ∀ t, (κ t).SameLegs ((D.legs t).map Sum.inl ++ (E'.legs t).map Sum.inr)
      ((D.legs t).map Sum.inl ++ ((E.legs t).map g).map Sum.inr)) :
    Iso κ (stack D E) (stack D E') := by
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
        (Equiv.sumCongr (Equiv.refl D.L) g)) (stack_pair_inl D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      exact stack_pair_inl D E' y
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumCongr (Equiv.refl D.V) f)
        (Equiv.sumCongr (Equiv.refl D.L) g)) (stack_pair_inr D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      refine (stack_pair_inr D E' _).trans ?_
      exact congrArg (fun z => sumEquiv D.V E'.V D.L E'.L (Sum.inr z)) (Iso.pair_eq hg w)
  · have e : ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map
        (Equiv.sumCongr (Equiv.refl D.L) g)
        = (D.legs t).map Sum.inl ++ ((E.legs t).map g).map Sum.inr := by
      simp [Function.comp_def]
    exact SameLegs.congr rfl e (hl t)

/-- Identified second factors give identified stacked diagrams, away from circles. -/
theorem iso_stack_right {E E' : TangleDiagram S} (h : Iso κ E E')
    (hκ : ∀ t, κ t ≠ SiteKind.circle) : Iso κ (stack D E) (stack D E') := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact iso_stack_right_of D f g hg fun t => ((hl t).map Sum.inr).append_left (hκ t) _

/-- First factors whose graphs correspond under bijections of their vertices and legs give
identified stacked diagrams, as soon as the lists of the two stacked diagrams place the legs in
the same way. -/
theorem iso_stack_left_of {D D' : TangleDiagram S} (E : TangleDiagram S) (f : D.V ≃ D'.V)
    (g : D.L ≃ D'.L) (hg : D'.graph = D.graph.map (halfEdgeEquiv f g))
    (hl : ∀ t, (κ t).SameLegs ((D'.legs t).map Sum.inl ++ (E.legs t).map Sum.inr)
      (((D.legs t).map g).map Sum.inl ++ (E.legs t).map Sum.inr)) :
    Iso κ (stack D E) (stack D' E) := by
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
        (Equiv.sumCongr g (Equiv.refl E.L))) (stack_pair_inl D E y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      refine (stack_pair_inl D' E _).trans ?_
      exact congrArg (fun z => sumEquiv D'.V E.V D'.L E.L (Sum.inl z)) (Iso.pair_eq hg y)
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl E.V))
        (Equiv.sumCongr g (Equiv.refl E.L))) (stack_pair_inr D E w).symm)
      refine Eq.trans ?_ (key (Sum.inr (E.graph.pair w))).symm
      exact stack_pair_inr D' E w
  · have e : ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map
        (Equiv.sumCongr g (Equiv.refl E.L))
        = ((D.legs t).map g).map Sum.inl ++ (E.legs t).map Sum.inr := by
      simp [Function.comp_def]
    exact SameLegs.congr rfl e (hl t)

/-- Identified first factors give identified stacked diagrams, away from circles. -/
theorem iso_stack_left {D D' : TangleDiagram S} (E : TangleDiagram S) (h : Iso κ D D')
    (hκ : ∀ t, κ t ≠ SiteKind.circle) : Iso κ (stack D E) (stack D' E) := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact iso_stack_left_of E f g hg fun t => ((hl t).map Sum.inl).append_right (hκ t) _

/-- Degrees add under stacking. -/
theorem degree_stack : (stack D E).degree = D.degree + E.degree := by
  have h1 := D.two_dvd_card
  have h2 := E.two_dvd_card
  change (Fintype.card (D.V ⊕ E.V) + Fintype.card (D.L ⊕ E.L)) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2 + (Fintype.card E.V + Fintype.card E.L) / 2
  rw [Fintype.card_sum, Fintype.card_sum]
  omega

/-- The empty diagram stacked before a diagram is identified with that diagram. -/
theorem iso_empty_stack : Iso κ (stack (empty S) E) E := by
  have key : ∀ z : HalfEdge E.V E.L,
      halfEdgeEquiv (Equiv.emptySum Empty E.V) (Equiv.emptySum Empty E.L)
        (sumEquiv Empty E.V Empty E.L (Sum.inr z)) = z := by
    rintro (⟨e, i⟩ | l) <;> rfl
  refine Iso.of_pair (Equiv.emptySum Empty E.V) (Equiv.emptySum Empty E.L) (fun x => ?_)
    (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv Empty E.V Empty E.L).surjective x
    rcases x with y | w
    · rcases y with ⟨v, _⟩ | l
      · exact v.elim
      · exact l.elim
    · refine (congrArg _ (key w)).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.emptySum Empty E.V)
        (Equiv.emptySum Empty E.L)) (stack_pair_inr (empty S) E w).symm)
      exact (key _).symm
  · exact SiteKind.SameLegs.of_eq _ (stack_legs_emptySum (E.legs t)).symm

/-- The empty diagram stacked after a diagram is identified with that diagram. -/
theorem iso_stack_empty : Iso κ (stack E (empty S)) E := by
  have key : ∀ z : HalfEdge E.V E.L,
      halfEdgeEquiv (Equiv.sumEmpty E.V Empty) (Equiv.sumEmpty E.L Empty)
        (sumEquiv E.V Empty E.L Empty (Sum.inl z)) = z := by
    rintro (⟨e, i⟩ | l) <;> rfl
  refine Iso.of_pair (Equiv.sumEmpty E.V Empty) (Equiv.sumEmpty E.L Empty) (fun x => ?_)
    (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv E.V Empty E.L Empty).surjective x
    rcases x with w | y
    · refine (congrArg _ (key w)).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.sumEmpty E.V Empty)
        (Equiv.sumEmpty E.L Empty)) (stack_pair_inl E (empty S) w).symm)
      exact (key _).symm
    · rcases y with ⟨v, _⟩ | l
      · exact v.elim
      · exact l.elim
  · exact SiteKind.SameLegs.of_eq _ (stack_legs_sumEmpty (E.legs t)).symm

/-- A diagram without vertices and without legs is identified with the empty diagram. -/
theorem iso_empty_of_isEmpty (O : TangleDiagram S) [IsEmpty O.V] [IsEmpty O.L] :
    Iso κ (empty S) O := by
  refine Iso.of_pair (Equiv.equivOfIsEmpty Empty O.V) (Equiv.equivOfIsEmpty Empty O.L)
    (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · have h : O.legs s = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ => isEmptyElim a
    exact SiteKind.SameLegs.of_eq _ (h.trans rfl)

/-- Stacking is associative up to identification. -/
theorem iso_stack_assoc (F : TangleDiagram S) :
    Iso κ (stack (stack D E) F) (stack D (stack E F)) :=
  ⟨Equiv.sumAssoc D.V E.V F.V, Equiv.sumAssoc D.L E.L F.L, sum_assoc D.graph E.graph F.graph,
    fun t => SiteKind.SameLegs.of_eq _ (stack_legs_sumAssoc (D.legs t) (E.legs t) (F.legs t))⟩

/-- Two diagrams that have no site in common can be stacked in either order. -/
theorem iso_stack_comm_of_disjoint (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    Iso κ (stack D E) (stack E D) := by
  refine ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, sum_comm D.graph E.graph, fun t => ?_⟩
  refine SiteKind.SameLegs.of_eq _ ?_
  have e : ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map (Equiv.sumComm D.L E.L)
      = (D.legs t).map Sum.inr ++ (E.legs t).map Sum.inl := legs_sumComm _ _
  refine Eq.trans ?_ e.symm
  exact stack_legs_comm_of_nil (D.legs t) (E.legs t) (h t)

end TangleDiagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- AS in the second factor. -/
theorem of_stack_swapSlots_right (D E : TangleDiagram S) (v : E.V) {i j : Fin 3} (hij : i ≠ j) :
    of k κ (stack D (E.swapSlots v i j)) = - of k κ (stack D E) := by
  rw [of_iso (iso_stack_swapSlots_right D E v i j)]
  exact of_swapSlots (stack D E) (Sum.inr v) hij

/-- AS in the first factor. -/
theorem of_stack_swapSlots_left (D E : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k κ (stack (D.swapSlots v i j) E) = - of k κ (stack D E) := by
  rw [of_iso (iso_stack_swapSlots_left D E v i j)]
  exact of_swapSlots (stack D E) (Sum.inl v) hij

/-- IHX in the second factor. -/
theorem of_stack_ihx_right (D E : TangleDiagram S) {v w : E.V}
    (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ (stack D E) = of k κ (stack D (E.ihxSwap v w 1 hD (by decide)))
      + of k κ (stack D (E.ihxSwap v w 2 hD (by decide))) := by
  have hD' := stack_pair_inr_zero D E hD
  rw [of_iso (iso_stack_ihxSwap_right D E 1 hD (by decide) hD'),
    of_iso (iso_stack_ihxSwap_right D E 2 hD (by decide) hD')]
  exact of_ihx (stack D E) hD' (fun h => hvw (Sum.inr_injective h))

/-- IHX in the first factor. -/
theorem of_stack_ihx_left (D E : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ (stack D E) = of k κ (stack (D.ihxSwap v w 1 hD (by decide)) E)
      + of k κ (stack (D.ihxSwap v w 2 hD (by decide)) E) := by
  have hD' := stack_pair_inl_zero D E hD
  rw [of_iso (iso_stack_ihxSwap_left D E 1 hD (by decide) hD'),
    of_iso (iso_stack_ihxSwap_left D E 2 hD (by decide) hD')]
  exact of_ihx (stack D E) hD' (fun h => hvw (Sum.inl_injective h))

/-- STU in the second factor. -/
theorem of_stack_stu_right (D E : TangleDiagram S) {t : S} {l₁ l₂ : List E.L} {p q : E.L}
    (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : E.legs t = l₁ ++ p :: q :: l₂) :
    of k κ (stack D (E.fuse p q hpq))
      = of k κ (stack D E) - of k κ (stack D (E.permLegs (Equiv.swap p q))) := by
  have hpq' : (Sum.inr p : D.L ⊕ E.L) ≠ Sum.inr q := fun h => hpq (Sum.inr_injective h)
  have hl' : (stack D E).legs t
      = ((D.legs t).map Sum.inl ++ l₁.map Sum.inr)
        ++ Sum.inr p :: Sum.inr q :: l₂.map Sum.inr := by
    have e : ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr : List (D.L ⊕ E.L))
        = ((D.legs t).map Sum.inl ++ l₁.map Sum.inr)
          ++ Sum.inr p :: Sum.inr q :: l₂.map Sum.inr := by
      rw [hl, List.map_append, List.map_cons, List.map_cons, List.append_assoc]
    exact e
  have h := of_stu (k := k) (κ := κ) (stack D E) hpq' ht hl'
  have e : Equiv.sumCongr (Equiv.refl D.L) (Equiv.swap p q)
      = Equiv.swap (Sum.inr p) (Sum.inr q) := Equiv.Perm.sumCongr_refl_swap p q
  rw [of_iso (iso_stack_fuse_right D E hpq hpq'),
    of_iso (iso_stack_permLegs_right D E (Equiv.swap p q))]
  exact h.trans (congrArg (fun σ => of k κ (stack D E) - of k κ ((stack D E).permLegs σ))
    e.symm)

/-- STU in the first factor. -/
theorem of_stack_stu_left (D E : TangleDiagram S) {t : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    of k κ (stack (D.fuse p q hpq) E)
      = of k κ (stack D E) - of k κ (stack (D.permLegs (Equiv.swap p q)) E) := by
  have hpq' : (Sum.inl p : D.L ⊕ E.L) ≠ Sum.inl q := fun h => hpq (Sum.inl_injective h)
  have hl' : (stack D E).legs t
      = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q :: (l₂.map Sum.inl ++ (E.legs t).map Sum.inr) := by
    have e : ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr : List (D.L ⊕ E.L))
        = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q
          :: (l₂.map Sum.inl ++ (E.legs t).map Sum.inr) := by
      rw [hl, List.map_append, List.map_cons, List.map_cons, List.append_assoc]
      rfl
    exact e
  have h := of_stu (k := k) (κ := κ) (stack D E) hpq' ht hl'
  have e : Equiv.sumCongr (Equiv.swap p q) (Equiv.refl E.L)
      = Equiv.swap (Sum.inl p) (Sum.inl q) := Equiv.Perm.sumCongr_swap_refl p q
  rw [of_iso (iso_stack_fuse_left D E hpq hpq'),
    of_iso (iso_stack_permLegs_left D E (Equiv.swap p q))]
  exact h.trans (congrArg (fun σ => of k κ (stack D E) - of k κ ((stack D E).permLegs σ))
    e.symm)

end TangleSpace

end Jacobi

end
