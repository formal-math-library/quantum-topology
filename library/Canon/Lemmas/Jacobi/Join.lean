import Canon.Jacobi.JoinDiagram
import Canon.Lemmas.Jacobi.Stack
import Mathlib.Tactic.FinCases

/-!
# Joining the pieces of a skeleton respects the relations

The diagram `Jacobi.TangleDiagram.join D c` on a skeleton whose components are made of the sites
of `D` commutes with the exchange of half-edges, the merging of two legs and the renaming of
legs, and identified diagrams give identified diagrams. The same holds, in each of its two
arguments, for the diagram `Jacobi.TangleDiagram.beside D E` on a disjoint union of skeletons.
-/

noncomputable section

namespace Jacobi

variable {S T S₁ S₂ : Type}

/-- Lists that differ by a rotation give, piece by piece, lists that differ by a rotation. -/
theorem _root_.List.IsRotated.flatMap {α β : Type*} {l l' : List α} (h : l.IsRotated l')
    (f : α → List β) : (l.flatMap f).IsRotated (l'.flatMap f) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.flatMap_append]
  exact List.isRotated_append

namespace IsJoining

variable {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T}

/-- The pieces of a joining are intervals and circles. -/
theorem kind_piece (hc : IsJoining κT κ c) (t : T) :
    κT t = SiteKind.interval ∨ κT t = SiteKind.circle := by
  obtain ⟨s, hs⟩ := hc.toIsCutting.cover t
  rcases hc.kind s with ⟨t', ht', h, -⟩ | ⟨h, -⟩
  · rw [ht', List.mem_singleton] at hs
    exact Or.inr (hs ▸ h)
  · exact Or.inl (h t hs)

/-- The components of a joining are intervals and circles. -/
theorem kind_site (hc : IsJoining κT κ c) (s : S) :
    κ s = SiteKind.interval ∨ κ s = SiteKind.circle := by
  rcases hc.kind s with ⟨-, -, -, h⟩ | ⟨-, h⟩
  · exact Or.inr h
  · exact h

/-- No piece of a joining is a colour with link relations. -/
theorem ne_circledAsterisk (hc : IsJoining κT κ c) (t : T) : κT t ≠ SiteKind.circledAsterisk := by
  rcases hc.kind_piece t with h | h <;> simp [h]

end IsJoining

/-- One interval closed up into a circle: the circle has the interval as its only piece. -/
theorem isJoining_closure :
    IsJoining (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle)
      (fun _ => [()]) :=
  ⟨⟨fun _ => List.nodup_singleton (), fun s s' h => absurd (Subsingleton.elim s s') h,
    fun t => ⟨(), List.mem_singleton.mpr (Subsingleton.elim t ())⟩⟩,
    fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩

namespace IsConcatenation

variable {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : S → SiteKind} {c : S → List (S₁ ⊕ S₂)}

/-- No component of the first skeleton of a concatenation is a colour with link relations. -/
theorem left_ne (hc : IsConcatenation κ₁ κ₂ κ c) (s : S₁) : κ₁ s ≠ SiteKind.circledAsterisk :=
  hc.toIsJoining.ne_circledAsterisk (Sum.inl s)

/-- No component of the second skeleton of a concatenation is a colour with link relations. -/
theorem right_ne (hc : IsConcatenation κ₁ κ₂ κ c) (s : S₂) : κ₂ s ≠ SiteKind.circledAsterisk :=
  hc.toIsJoining.ne_circledAsterisk (Sum.inr s)

end IsConcatenation

/-- A concatenation with one component: all the components of the two skeletons are intervals,
and the list names each of them once, in turn from the one and from the other skeleton; the
component is an interval, or a circle when the number of the pieces is even. -/
theorem isConcatenation_of_one {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : Unit → SiteKind}
    {l : List (S₁ ⊕ S₂)} (hn : l.Nodup) (hcov : ∀ p, p ∈ l)
    (hint : ∀ p, Sum.elim κ₁ κ₂ p = SiteKind.interval)
    (halt : l.IsChain fun p q => p.isLeft ≠ q.isLeft) (hne : l ≠ [])
    (hκ : κ () = SiteKind.interval ∨ (κ () = SiteKind.circle ∧ Even l.length)) :
    IsConcatenation κ₁ κ₂ κ (fun _ => l) := by
  refine ⟨⟨⟨fun _ => hn, fun s s' h => absurd (Subsingleton.elim s s') h, fun p => ⟨(), hcov p⟩⟩,
    fun _ => Or.inr ⟨fun p _ => hint p, hκ.imp id And.left⟩⟩, fun _ => halt, fun _ => hne,
    fun _ h => ?_⟩
  rcases hκ with h' | h'
  · rw [h'] at h
    exact absurd h (by simp)
  · exact Or.inr h'.2

/-- A skeleton of strands is the concatenation of two copies of itself, every strand being the
strand of the first copy followed by that of the second. -/
theorem isConcatenation_strands (S : Type) :
    IsConcatenation (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.interval)
      (fun _ : S => SiteKind.interval) (fun s => [Sum.inl s, Sum.inr s]) := by
  refine ⟨⟨⟨fun s => by simp, fun s s' h => ?_, fun p => ?_⟩,
    fun s => Or.inr ⟨fun p _ => by rcases p with t | t <;> rfl, Or.inl rfl⟩⟩, fun s => by simp,
    fun s => by simp, fun s h => by simp at h⟩
  · simp only [List.disjoint_cons_left, List.mem_cons, Sum.inl.injEq, reduceCtorEq, or_false,
      List.not_mem_nil, false_or, Sum.inr.injEq, List.disjoint_nil_left, and_true]
    exact ⟨h, h⟩
  · rcases p with t | t
    · exact ⟨t, by simp⟩
    · exact ⟨t, by simp⟩

/-- The disjoint union of two skeletons of intervals and circles, every component being one
piece, is a concatenation of the two in which nothing is joined. -/
theorem isConcatenation_disjointUnion {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind}
    (h₁ : ∀ s, κ₁ s = SiteKind.interval ∨ κ₁ s = SiteKind.circle)
    (h₂ : ∀ s, κ₂ s = SiteKind.interval ∨ κ₂ s = SiteKind.circle) :
    IsConcatenation κ₁ κ₂ (Sum.elim κ₁ κ₂) (fun p => [p]) := by
  have h : ∀ p, Sum.elim κ₁ κ₂ p = SiteKind.interval ∨ Sum.elim κ₁ κ₂ p = SiteKind.circle := by
    rintro (s | s)
    · exact h₁ s
    · exact h₂ s
  refine ⟨⟨⟨fun p => by simp, fun p q hpq => by simpa using Ne.symm hpq, fun p => ⟨p, by simp⟩⟩,
    fun p => ?_⟩, fun p => by simp, fun p => by simp, fun p hp => Or.inl ⟨p, rfl, hp⟩⟩
  rcases h p with hp | hp
  · exact Or.inr ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact hp, Or.inl hp⟩
  · exact Or.inl ⟨p, rfl, hp, hp⟩

/-- A cap over a cup: the two intervals are joined into one circle. -/
theorem isConcatenation_capCup :
    IsConcatenation (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.interval)
      (fun _ : Unit => SiteKind.circle) (fun _ => [Sum.inl (), Sum.inr ()]) :=
  isConcatenation_of_one (by decide) (fun p => by rcases p with p | p <;> simp)
    (fun p => by rcases p with p | p <;> rfl) (by decide) (by decide) (Or.inr ⟨rfl, by decide⟩)

/-- Two caps over two cups, the first cup joining the end of the first cap to the beginning of
the second and the second cup the end of the second cap to the beginning of the first: the four
intervals are joined into one circle. -/
theorem isConcatenation_capsCups :
    IsConcatenation (fun _ : Fin 2 => SiteKind.interval) (fun _ : Fin 2 => SiteKind.interval)
      (fun _ : Unit => SiteKind.circle)
      (fun _ => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) :=
  isConcatenation_of_one (by decide)
    (fun p => by rcases p with p | p <;> fin_cases p <;> simp)
    (fun p => by rcases p with p | p <;> rfl) (by decide) (by decide) (Or.inr ⟨rfl, by decide⟩)

/-- The zigzag: a strand and a cap over a cup and a strand, the cup joining the end of the first
strand to the beginning of the cap and the second strand beginning at the end of the cap: the
four intervals are joined into one strand. -/
theorem isConcatenation_zigzag :
    IsConcatenation (fun _ : Fin 2 => SiteKind.interval) (fun _ : Fin 2 => SiteKind.interval)
      (fun _ : Unit => SiteKind.interval)
      (fun _ => [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]) :=
  isConcatenation_of_one (by decide)
    (fun p => by rcases p with p | p <;> fin_cases p <;> simp)
    (fun p => by rcases p with p | p <;> rfl) (by decide) (by decide) (Or.inl rfl)

namespace TangleDiagram

open Diagram

variable (D : TangleDiagram T) (c : S → List T) (hc : IsCutting c)

theorem join_permLegs (σ : Equiv.Perm D.L) :
    (D.permLegs σ).join c hc = (D.join c hc).permLegs σ := by
  unfold join permLegs
  congr 1
  funext s
  exact (List.map_flatMap ..).symm

theorem join_fuse (p q : D.L) (hpq : p ≠ q) :
    (D.fuse p q hpq).join c hc = (D.join c hc).fuse p q hpq := by
  unfold join fuse
  congr 1
  funext s
  exact (List.filterMap_flatMap ..).symm

/-- Identified diagrams on the pieces give identified diagrams on the skeleton. -/
theorem Iso.join {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T} {D E : TangleDiagram T}
    (h : Iso κT D E) (hc : IsJoining κT κ c) :
    Iso κ (D.join c hc.toIsCutting) (E.join c hc.toIsCutting) := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, hg, fun s => ?_⟩
  change (κ s).SameLegs ((c s).flatMap E.legs) (((c s).flatMap D.legs).map g)
  rcases hc.kind s with ⟨t, ht, hκT, hκ⟩ | ⟨hκT, -⟩
  · have h1 := hl t
    rw [hκT] at h1
    rw [ht, hκ]
    simpa using h1
  · refine SiteKind.SameLegs.of_eq _ ?_
    rw [List.map_flatMap]
    refine List.flatMap_congr fun t ht => ?_
    have h1 := hl t
    rw [hκT t ht] at h1
    exact h1

/-- Two ways of cutting a skeleton that list the pieces of every interval in the same order and
those of every circle in the same cyclic order give identified diagrams. -/
theorem iso_join_of_sameLegs {κ : S → SiteKind} {c c' : S → List T} (hc : IsCutting c)
    (hc' : IsCutting c') (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (h : ∀ s, (κ s).SameLegs (c' s) (c s)) : Iso κ (D.join c hc) (D.join c' hc') := by
  refine Iso.of_pair (Equiv.refl D.V) (Equiv.refl D.L) (fun x => ?_) (fun s => ?_)
  · change D.graph.pair (halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) x)
      = halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) (D.graph.pair x)
    rw [halfEdgeEquiv_refl]
    rfl
  · change (κ s).SameLegs ((c' s).flatMap D.legs) (((c s).flatMap D.legs).map (Equiv.refl D.L))
    have e : ((c s).flatMap D.legs).map (Equiv.refl D.L) = (c s).flatMap D.legs := by simp
    rw [e]
    have h1 := h s
    rcases hκ s with hs | hs <;> rw [hs] at h1 ⊢
    · exact congrArg (fun l => l.flatMap D.legs) h1
    · exact List.IsRotated.flatMap h1 D.legs

/-- The legs of a joined diagram on a component, split at one of its pieces. -/
theorem flatMap_legs_of_mem {s : S} {t : T} (ht : t ∈ c s) :
    ∃ a b : List D.L, (c s).flatMap D.legs = a ++ D.legs t ++ b := by
  obtain ⟨u, w, huw⟩ := List.append_of_mem ht
  refine ⟨u.flatMap D.legs, w.flatMap D.legs, ?_⟩
  rw [huw, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- The pairing of two diagrams side by side on the half-edges of the first. -/
theorem beside_pair_inl (D : TangleDiagram S₁) (E : TangleDiagram S₂) (x : HalfEdge D.V D.L) :
    (D.beside E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inl x))
      = sumEquiv D.V E.V D.L E.L (Sum.inl (D.graph.pair x)) :=
  sum_pair_inl D.graph E.graph x

/-- The pairing of two diagrams side by side on the half-edges of the second. -/
theorem beside_pair_inr (D : TangleDiagram S₁) (E : TangleDiagram S₂) (y : HalfEdge E.V E.L) :
    (D.beside E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inr y))
      = sumEquiv D.V E.V D.L E.L (Sum.inr (E.graph.pair y)) :=
  sum_pair_inr D.graph E.graph y

/-- Identified first factors give identified diagrams side by side. -/
theorem iso_beside_left {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {D D' : TangleDiagram S₁}
    (E : TangleDiagram S₂) (h : Iso κ₁ D D') :
    Iso (Sum.elim κ₁ κ₂) (D.beside E) (D'.beside E) := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine iso_stack_left_of _ f g hg fun t => ?_
  rcases t with s | s
  · have h1 := (hl s).map (Sum.inl : D'.L → D'.L ⊕ E.L)
    change (κ₁ s).SameLegs
      (([s].flatMap D'.legs).map (Sum.inl : D'.L → D'.L ⊕ E.L)
        ++ (([] : List S₂).flatMap E.legs).map (Sum.inr : E.L → D'.L ⊕ E.L))
      ((([s].flatMap D.legs).map g).map (Sum.inl : D'.L → D'.L ⊕ E.L)
        ++ (([] : List S₂).flatMap E.legs).map (Sum.inr : E.L → D'.L ⊕ E.L))
    simpa using h1
  · exact SiteKind.SameLegs.of_eq _ rfl

/-- Identified second factors give identified diagrams side by side. -/
theorem iso_beside_right {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} (D : TangleDiagram S₁)
    {E E' : TangleDiagram S₂} (h : Iso κ₂ E E') :
    Iso (Sum.elim κ₁ κ₂) (D.beside E) (D.beside E') := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine iso_stack_right_of _ f g hg fun t => ?_
  rcases t with s | s
  · exact SiteKind.SameLegs.of_eq _ rfl
  · have h1 := (hl s).map (Sum.inr : E'.L → D.L ⊕ E'.L)
    change (κ₂ s).SameLegs
      ((([] : List S₁).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E'.L)
        ++ ([s].flatMap E'.legs).map (Sum.inr : E'.L → D.L ⊕ E'.L))
      ((([] : List S₁).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E'.L)
        ++ (([s].flatMap E.legs).map g).map (Sum.inr : E'.L → D.L ⊕ E'.L))
    simpa using h1

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T}

/-- AS in a joined diagram. -/
theorem of_join_swapSlots (D : TangleDiagram T) (hc : IsCutting c) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : of k κ ((D.swapSlots v i j).join c hc) = - of k κ (D.join c hc) :=
  of_swapSlots (D.join c hc) v hij

/-- IHX in a joined diagram. -/
theorem of_join_ihx (D : TangleDiagram T) (hc : IsCutting c) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    of k κ (D.join c hc) = of k κ ((D.ihxSwap v w 1 hD (by decide)).join c hc)
      + of k κ ((D.ihxSwap v w 2 hD (by decide)).join c hc) :=
  of_ihx (D.join c hc) hD hvw

/-- STU on a piece of a joined diagram. -/
theorem of_join_stu (D : TangleDiagram T) (hc : IsJoining κT κ c) {t : T} {l₁ l₂ : List D.L}
    {p q : D.L} (hpq : p ≠ q) (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    of k κ ((D.fuse p q hpq).join c hc.toIsCutting)
      = of k κ (D.join c hc.toIsCutting)
        - of k κ ((D.permLegs (Equiv.swap p q)).join c hc.toIsCutting) := by
  obtain ⟨s, hs⟩ := hc.toIsCutting.cover t
  obtain ⟨a, b, hab⟩ := flatMap_legs_of_mem D c hs
  have e : (c s).flatMap D.legs = (a ++ l₁) ++ p :: q :: (l₂ ++ b) := by
    rw [hab, hl]
    simp
  rw [join_fuse, join_permLegs]
  exact of_stu (k := k) (κ := κ) (D.join c hc.toIsCutting) hpq (hc.kind_site s) e

variable {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} (D : TangleDiagram S₁) (E : TangleDiagram S₂)

/-- AS in the first of two diagrams side by side. -/
theorem of_beside_swapSlots_left (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k (Sum.elim κ₁ κ₂) ((D.swapSlots v i j).beside E) = - of k (Sum.elim κ₁ κ₂) (D.beside E) :=
  of_stack_swapSlots_left (D.join _ (isCutting_inlPieces S₁ S₂))
    (E.join _ (isCutting_inrPieces S₁ S₂)) v hij

/-- AS in the second of two diagrams side by side. -/
theorem of_beside_swapSlots_right (v : E.V) {i j : Fin 3} (hij : i ≠ j) :
    of k (Sum.elim κ₁ κ₂) (D.beside (E.swapSlots v i j)) = - of k (Sum.elim κ₁ κ₂) (D.beside E) :=
  of_stack_swapSlots_right (D.join _ (isCutting_inlPieces S₁ S₂))
    (E.join _ (isCutting_inrPieces S₁ S₂)) v hij

/-- IHX in the first of two diagrams side by side. -/
theorem of_beside_ihx_left {v w : D.V} (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    of k (Sum.elim κ₁ κ₂) (D.beside E)
      = of k (Sum.elim κ₁ κ₂) ((D.ihxSwap v w 1 hD (by decide)).beside E)
        + of k (Sum.elim κ₁ κ₂) ((D.ihxSwap v w 2 hD (by decide)).beside E) :=
  of_stack_ihx_left (D.join _ (isCutting_inlPieces S₁ S₂)) (E.join _ (isCutting_inrPieces S₁ S₂))
    hD hvw

/-- IHX in the second of two diagrams side by side. -/
theorem of_beside_ihx_right {v w : E.V} (hD : E.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hvw : v ≠ w) :
    of k (Sum.elim κ₁ κ₂) (D.beside E)
      = of k (Sum.elim κ₁ κ₂) (D.beside (E.ihxSwap v w 1 hD (by decide)))
        + of k (Sum.elim κ₁ κ₂) (D.beside (E.ihxSwap v w 2 hD (by decide))) :=
  of_stack_ihx_right (D.join _ (isCutting_inlPieces S₁ S₂)) (E.join _ (isCutting_inrPieces S₁ S₂))
    hD hvw

/-- STU in the first of two diagrams side by side. -/
theorem of_beside_stu_left {t : S₁} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (ht : κ₁ t = SiteKind.interval ∨ κ₁ t = SiteKind.circle)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    of k (Sum.elim κ₁ κ₂) ((D.fuse p q hpq).beside E)
      = of k (Sum.elim κ₁ κ₂) (D.beside E)
        - of k (Sum.elim κ₁ κ₂) ((D.permLegs (Equiv.swap p q)).beside E) := by
  have hl' : (D.join _ (isCutting_inlPieces S₁ S₂)).legs (Sum.inl t) = l₁ ++ p :: q :: l₂ := by
    change [t].flatMap D.legs = _
    simp [hl]
  unfold beside
  rw [join_fuse, join_permLegs]
  exact of_stack_stu_left (k := k) (κ := Sum.elim κ₁ κ₂) _ _ hpq (t := Sum.inl t) ht hl'

/-- STU in the second of two diagrams side by side. -/
theorem of_beside_stu_right {t : S₂} {l₁ l₂ : List E.L} {p q : E.L} (hpq : p ≠ q)
    (ht : κ₂ t = SiteKind.interval ∨ κ₂ t = SiteKind.circle)
    (hl : E.legs t = l₁ ++ p :: q :: l₂) :
    of k (Sum.elim κ₁ κ₂) (D.beside (E.fuse p q hpq))
      = of k (Sum.elim κ₁ κ₂) (D.beside E)
        - of k (Sum.elim κ₁ κ₂) (D.beside (E.permLegs (Equiv.swap p q))) := by
  have hl' : (E.join _ (isCutting_inrPieces S₁ S₂)).legs (Sum.inr t) = l₁ ++ p :: q :: l₂ := by
    change [t].flatMap E.legs = _
    simp [hl]
  unfold beside
  rw [join_fuse, join_permLegs]
  exact of_stack_stu_right (k := k) (κ := Sum.elim κ₁ κ₂) _ _ hpq (t := Sum.inr t) ht hl'

end TangleSpace

end Jacobi

end
