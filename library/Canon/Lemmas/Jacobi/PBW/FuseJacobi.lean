import Canon.Lemmas.Jacobi.PBW.FuseComm
import Canon.Lemmas.Jacobi.LegSlide

/-!
# The Jacobi identity for merged legs

Three legs `x`, `y`, `z` that follow each other at a site of a Jacobi diagram on a skeleton can be
merged into one leg in three ways, as the brackets `[[x, y], z]`, `[y, [x, z]]` and `[x, [y, z]]`.
A function on diagrams that respects the identification of diagrams and the AS and IHX relations
satisfies the Jacobi identity `[[x, y], z] + [y, [x, z]] = [x, [y, z]]` on the three diagrams.

In `[x, [y, z]]` the two new vertices are joined by an edge. After a reversal of the cyclic order
at the second new vertex this edge joins slot `0` of both, and the two terms of the IHX relation
at it are, up to one more reversal each, the diagram `[[x, y], z]` with the two new vertices
exchanged and the diagram `[y, [x, z]]`. The signs of the reversals cancel.
-/

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {M : Type*} [AddCommGroup M]

/-- The pairing of a diagram in which two half-edges at a vertex are exchanged, on the image of
a half-edge under the exchange. -/
theorem swapSlots_pair_apply (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    (c : HalfEdge D.V D.L) :
    (D.swapSlots v i j).graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) c)
      = Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (D.graph.pair c) :=
  Diagram.map_pair_apply _ _ _

/-- The pairing of a term of an IHX relation, on the image of a half-edge under the exchange of
the two slots. -/
theorem ihxSwap_pair_apply (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) (c : HalfEdge D.V D.L) :
    (D.ihxSwap v w j hD hj).graph.pair (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) c)
      = Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) (D.graph.pair c) :=
  Diagram.map_pair_apply _ _ _

/-- The pairing of a diagram obtained by three exchanges of partners: a reversal at `w`, a term
of the IHX relation at the edge joining `v` and `w`, and a reversal at `w'`. -/
theorem swapSlots_ihxSwap_swapSlots_pair (D : TangleDiagram S) (v w w' : D.V) (j i' j' : Fin 3)
    (hD : (D.swapSlots w 0 1).graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (c : HalfEdge D.V D.L) :
    (((D.swapSlots w 0 1).ihxSwap v w j hD hj).swapSlots w' i' j').graph.pair
        (Equiv.swap (Sum.inl (w', i')) (Sum.inl (w', j'))
          (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))
            (Equiv.swap (Sum.inl (w, 0)) (Sum.inl (w, 1)) c)))
      = Equiv.swap (Sum.inl (w', i')) (Sum.inl (w', j'))
          (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j))
            (Equiv.swap (Sum.inl (w, 0)) (Sum.inl (w, 1)) (D.graph.pair c))) :=
  (swapSlots_pair_apply ((D.swapSlots w 0 1).ihxSwap v w j hD hj) w' i' j' _).trans
    (congrArg (Equiv.swap (Sum.inl (w', i')) (Sum.inl (w', j')))
      ((ihxSwap_pair_apply (D.swapSlots w 0 1) v w j hD hj _).trans
        (congrArg (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))
          (swapSlots_pair_apply D w 0 1 c))))

/-- Dropping `a` from a list in which `a` follows `q`, or dropping `q` and renaming `a` to `q`,
gives the same list. -/
theorem filterMap_flipLegs_right {L : Type*} [DecidableEq L] (a q : L) (haq : a ≠ q)
    (u w : List L) (hl : (u ++ q :: a :: w).Nodup) :
    (u ++ q :: a :: w).filterMap
        (fun x => if h : x ≠ a then some (⟨x, h⟩ : {x : L // x ≠ a}) else none)
      = ((u ++ q :: a :: w).filterMap
        fun x => if h : x ≠ q then some (⟨x, h⟩ : {x : L // x ≠ q}) else none).map
        (flipLegs a q haq) := by
  have hu : a ∉ u ∧ q ∉ u := by
    rw [List.nodup_append] at hl
    exact ⟨fun h => hl.2.2 a h a (by simp) rfl, fun h => hl.2.2 q h q (by simp) rfl⟩
  have hw : a ∉ w ∧ q ∉ w := by
    have h2 := (List.nodup_append.mp hl).2.1
    rw [List.nodup_cons, List.nodup_cons] at h2
    exact ⟨h2.2.1, fun h => h2.1 (List.mem_cons_of_mem _ h)⟩
  rw [List.filterMap_append, List.filterMap_append, List.map_append,
    filterMap_flipLegs_of_notMem a q haq u hu.1 hu.2, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_cons, List.filterMap_cons,
    filterMap_flipLegs_of_notMem a q haq w hw.1 hw.2]
  simp [haq, haq.symm, flipLegs_self]

/-- A diagram in which two legs are merged, and then two legs of the result, is identified with
another diagram as soon as bijections of vertices and legs respect the pairing of the old
half-edges and the edges at slot `0` of the two new vertices. -/
theorem Iso.of_fuse_fuse {κ : S → SiteKind} (X : TangleDiagram S) {p q : X.L} (hpq : p ≠ q)
    {p' q' : {l : X.L // l ≠ q}} (h' : p' ≠ q') {E : TangleDiagram S}
    (f : Option (Option X.V) ≃ E.V) (g : {l : {l : X.L // l ≠ q} // l ≠ q'} ≃ E.L)
    (h1 : ∀ a : HalfEdge X.V X.L,
      E.graph.pair (halfEdgeEquiv f g
          (fuseEquiv p' q' h' (Sum.inl (fuseEquiv p q hpq (Sum.inl a)))))
        = halfEdgeEquiv f g
          (fuseEquiv p' q' h' (Sum.inl (fuseEquiv p q hpq (Sum.inl (X.graph.pair a))))))
    (h2 : E.graph.pair (Sum.inl (f (some none), 0))
        = halfEdgeEquiv f g (fuseEquiv p' q' h' (Sum.inl (Sum.inr ⟨p, hpq⟩))))
    (h3 : E.graph.pair (Sum.inl (f none, 0)) = Sum.inr (g ⟨p', h'⟩))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((((X.fuse p q hpq).fuse p' q' h').legs s).map g)) :
    Iso κ ((X.fuse p q hpq).fuse p' q' h') E := by
  refine Iso.of_fuse (X.fuse p q hpq) h' f g (fun w => ?_) h3 hlegs
  rcases fuse_cases X hpq w with ⟨a, rfl⟩ | rfl | rfl
  · exact (h1 a).trans (congrArg (fun z => halfEdgeEquiv f g (fuseEquiv p' q' h' (Sum.inl z)))
      (fuse_pair_emb X hpq a).symm)
  · exact h2.trans (congrArg (fun z => halfEdgeEquiv f g (fuseEquiv p' q' h' (Sum.inl z)))
      (fuse_pair_none_zero X hpq).symm)
  · refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv f g (fuseEquiv p' q' h' (Sum.inl z)))
      (fuse_pair_leg X hpq).symm)
    exact (E.graph.pair_eq_iff).mpr h2.symm

/-- In a diagram with two legs merged, and then two legs of the result, the old half-edges are
paired as before. -/
theorem fuse_fuse_pair_emb (X : TangleDiagram S) {p q : X.L} (hpq : p ≠ q)
    {p' q' : {l : X.L // l ≠ q}} (h' : p' ≠ q') (a : HalfEdge X.V X.L) :
    ((X.fuse p q hpq).fuse p' q' h').graph.pair
        (fuseEquiv p' q' h' (Sum.inl (fuseEquiv p q hpq (Sum.inl a))))
      = fuseEquiv p' q' h' (Sum.inl (fuseEquiv p q hpq (Sum.inl (X.graph.pair a)))) :=
  (fuse_pair_emb (X.fuse p q hpq) h' _).trans
    (congrArg (fun z => fuseEquiv p' q' h' (Sum.inl z)) (fuse_pair_emb X hpq a))

/-- In a diagram with two legs merged, and then two legs of the result, slot `0` of the first
new vertex is joined to the half-edge that the leg left by the first merge has become. -/
theorem fuse_fuse_pair_some_none (X : TangleDiagram S) {p q : X.L} (hpq : p ≠ q)
    {p' q' : {l : X.L // l ≠ q}} (h' : p' ≠ q') :
    ((X.fuse p q hpq).fuse p' q' h').graph.pair (Sum.inl (some none, 0))
      = fuseEquiv p' q' h' (Sum.inl (Sum.inr ⟨p, hpq⟩)) :=
  (fuse_pair_emb (X.fuse p q hpq) h' (Sum.inl (none, 0))).trans
    (congrArg (fun z => fuseEquiv p' q' h' (Sum.inl z)) (fuse_pair_none_zero X hpq))

section jacobi

variable (X : TangleDiagram S) {x y z : X.L} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
  (hB : (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ≠ ⟨x, hxz⟩)
  (hC : (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ≠ ⟨y, hyz⟩)

/-- In the diagram `[x, [y, z]]`, slot `0` of the first new vertex is joined to slot `1` of the
second one. -/
theorem fuse_fuse_pair_some_none_right :
    ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).graph.pair (Sum.inl (some none, 0))
      = Sum.inl (none, 1) :=
  (fuse_fuse_pair_some_none X hyz hC).trans (fuseEquiv_inl_inr_right _ _ hC)

/-- In the diagram `[x, [y, z]]` with slots `0` and `1` of the second new vertex exchanged,
slot `0` of the first new vertex is joined to slot `0` of the second one. -/
theorem fuse_fuse_swapSlots_pair :
    (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).graph.pair
      (Sum.inl (some none, 0)) = Sum.inl (none, 0) := by
  have e1 : Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)) (Sum.inl (some none, 0) :
      HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩})
      = Sum.inl (some none, 0) := by
    simp [Equiv.swap_apply_def]
  have e2 : Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)) (Sum.inl (none, 1) :
      HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩})
      = Sum.inl (none, 0) :=
    Equiv.swap_apply_right _ _
  have e := swapSlots_pair_apply ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC) none 0 1
    (Sum.inl (some none, 0))
  refine ((congrArg (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).graph.pair
    e1.symm).trans e).trans ?_
  exact (congrArg (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)))
    (fuse_fuse_pair_some_none_right X hxz hyz hC)).trans e2

/-- The diagram `[y, [x, z]]` is identified with a diagram obtained from `[x, [y, z]]` by three
exchanges of partners: two reversals of the cyclic order at the second new vertex and, between
them, the exchange of the second term of the IHX relation at the edge joining the two new
vertices. -/
theorem iso_fuse_fuse_ihxSwap_two (κ : S → SiteKind) {s : S} {u v : List X.L}
    (hl : X.legs s = u ++ x :: y :: z :: v)
    (hD : (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).graph.pair
      (Sum.inl (some none, 0)) = Sum.inl (none, 0)) :
    Iso κ ((X.fuse x z hxz).fuse ⟨y, hyz⟩ ⟨x, hxz⟩ hB)
      (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
        (some none) none 2 hD (by decide)).swapSlots none 0 1) := by
  have hxy : x ≠ y := fun h => hC (Subtype.ext h)
  -- the three exchanges, as one map of the half-edges
  obtain ⟨τ, hτ⟩ : ∃ τ : HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩} →
      HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩},
      ∀ c, τ c = Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))
        (Equiv.swap (Sum.inl (some none, 2)) (Sum.inl (none, 2))
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)) c)) := ⟨_, fun _ => rfl⟩
  have hpair : ∀ c, (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
        (some none) none 2 hD (by decide)).swapSlots none 0 1).graph.pair (τ c)
      = τ (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).graph.pair c) := fun c =>
    (congrArg _ (hτ c)).trans
      ((swapSlots_ihxSwap_swapSlots_pair ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC)
        (some none) none none 2 0 1 hD (by decide) c).trans (hτ _).symm)
  have τv : ∀ (w : X.V) (i : Fin 3),
      τ (Sum.inl (some (some w), i)) = Sum.inl (some (some w), i) := by
    intro w i
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τl : ∀ l, τ (Sum.inr l) = Sum.inr l := by
    intro l
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ10 : τ (Sum.inl (some none, 0)) = Sum.inl (some none, 0) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ11 : τ (Sum.inl (some none, 1)) = Sum.inl (some none, 1) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ12 : τ (Sum.inl (some none, 2)) = Sum.inl (none, 2) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ20 : τ (Sum.inl (none, 0)) = Sum.inl (none, 0) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ21 : τ (Sum.inl (none, 1)) = Sum.inl (none, 1) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ22 : τ (Sum.inl (none, 2)) = Sum.inl (some none, 2) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  -- the half-edges of `X` sit in the two diagrams in corresponding places
  have key : ∀ a : HalfEdge X.V X.L,
      halfEdgeEquiv (Equiv.refl (Option (Option X.V)))
          (flipLegs (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB)
          (fuseEquiv (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB
            (Sum.inl (fuseEquiv x z hxz (Sum.inl a))))
        = τ (fuseEquiv (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ⟨y, hyz⟩ hC
                (Sum.inl (fuseEquiv y z hyz (Sum.inl a)))) := by
    rintro (⟨w, i⟩ | l)
    · rw [fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, τv]
      rfl
    · by_cases h1 : l = x
      · rw [h1, fuseEquiv_inl_inr_left, fuseEquiv_inl_inl,
          fuseEquiv_inl_inr_of_ne y z hyz hxz hxy, fuseEquiv_inl_inr_left, τ22]
        rfl
      · by_cases h2 : l = y
        · rw [h2, fuseEquiv_inl_inr_of_ne x z hxz hyz (Ne.symm hxy), fuseEquiv_inl_inr_left,
            fuseEquiv_inl_inr_left, fuseEquiv_inl_inl, τ12]
          rfl
        · by_cases h3 : l = z
          · rw [h3, fuseEquiv_inl_inr_right, fuseEquiv_inl_inl, fuseEquiv_inl_inr_right,
              fuseEquiv_inl_inl, τ11]
            rfl
          · rw [fuseEquiv_inl_inr_of_ne x z hxz h3 h1,
              fuseEquiv_inl_inr_of_ne _ _ hB (fun h => h1 (congrArg Subtype.val h))
                (fun h => h2 (congrArg Subtype.val h)),
              fuseEquiv_inl_inr_of_ne y z hyz h3 h2,
              fuseEquiv_inl_inr_of_ne _ _ hC (fun h => h2 (congrArg Subtype.val h))
                (fun h => h1 (congrArg Subtype.val h)), τl]
            exact congrArg Sum.inr (flipLegs_of_ne _ _ hB (l := ⟨l, h3⟩)
              (fun h => h1 (congrArg Subtype.val h)) (fun h => h2 (congrArg Subtype.val h)))
  refine Iso.of_fuse_fuse X hxz hB (Equiv.refl _)
    (flipLegs (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB) (fun a => ?_) ?_ ?_ (fun t => ?_)
  · exact (congrArg _ (key a)).trans ((hpair _).trans
      ((congrArg τ (fuse_fuse_pair_emb X hyz hC a)).trans (key _).symm))
  · have e3 : halfEdgeEquiv (Equiv.refl (Option (Option X.V)))
        (flipLegs (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB)
        (fuseEquiv (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB (Sum.inl (Sum.inr ⟨x, hxz⟩)))
        = Sum.inl (none, 1) := by
      rw [fuseEquiv_inl_inr_right]
      rfl
    refine Eq.trans ?_ e3.symm
    refine (congrArg _ τ10.symm).trans ((hpair _).trans ?_)
    exact (congrArg τ (fuse_fuse_pair_some_none_right X hxz hyz hC)).trans τ21
  · refine (congrArg _ τ20.symm).trans ((hpair _).trans ?_)
    refine (congrArg τ (fuse_pair_none_zero (X.fuse y z hyz) hC)).trans ((τl _).trans ?_)
    exact congrArg Sum.inr (flipLegs_self _ _ hB).symm
  · refine SiteKind.SameLegs.of_eq _ ?_
    by_cases hts : t = s
    · subst hts
      have hnd := (X.fuse y z hyz).legs_nodup t
      have e : (X.fuse y z hyz).legs t
          = (u.filterMap fun l => if h : l ≠ z then some (⟨l, h⟩ : {l : X.L // l ≠ z}) else none)
            ++ ⟨x, hxz⟩ :: ⟨y, hyz⟩ :: (v.filterMap fun l =>
              if h : l ≠ z then some (⟨l, h⟩ : {l : X.L // l ≠ z}) else none) := by
        change (X.legs t).filterMap _ = _
        rw [hl]
        simp [List.filterMap_append, hxz, hyz]
      rw [e] at hnd
      have h := filterMap_flipLegs_right (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB _ _ hnd
      rw [← e] at h
      exact h
    · have hmem : ∀ (a : X.L) (ha : a ≠ z), a ∈ X.legs s →
          (⟨a, ha⟩ : {l : X.L // l ≠ z}) ∉ (X.fuse y z hyz).legs t := by
        intro a ha has h
        obtain ⟨l, hl1, hl2⟩ := List.mem_filterMap.mp h
        by_cases hlz : l ≠ z
        · rw [dif_pos hlz] at hl2
          have e : l = a := congrArg Subtype.val (Option.some.inj hl2)
          rw [e] at hl1
          exact X.legs_disjoint t s hts hl1 has
        · rw [dif_neg hlz] at hl2
          cases hl2
      exact filterMap_flipLegs_of_notMem (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ⟨x, hxz⟩ hB _
        (hmem y hyz (by rw [hl]; simp)) (hmem x hxz (by rw [hl]; simp))

/-- The diagram `[[x, y], z]` is identified with a diagram obtained from `[x, [y, z]]` by three
exchanges of partners: a reversal of the cyclic order at the second new vertex, the exchange of
the first term of the IHX relation at the edge joining the two new vertices, and a reversal at
the first new vertex. The two new vertices exchange their roles. -/
theorem iso_fuse_fuse_ihxSwap_one (κ : S → SiteKind)
    (hA : (⟨x, hxy⟩ : {l : X.L // l ≠ y}) ≠ ⟨z, hyz.symm⟩)
    (hD : (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).graph.pair
      (Sum.inl (some none, 0)) = Sum.inl (none, 0)) :
    Iso κ ((X.fuse x y hxy).fuse ⟨x, hxy⟩ ⟨z, hyz.symm⟩ hA)
      (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
        (some none) none 1 hD (by decide)).swapSlots (some none) 0 2) := by
  -- the three exchanges, as one map of the half-edges
  obtain ⟨τ, hτ⟩ : ∃ τ : HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩} →
      HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩},
      ∀ c, τ c = Equiv.swap (Sum.inl (some none, 0)) (Sum.inl (some none, 2))
        (Equiv.swap (Sum.inl (some none, 2)) (Sum.inl (none, 1))
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)) c)) := ⟨_, fun _ => rfl⟩
  have hpair : ∀ c, (((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
        (some none) none 1 hD (by decide)).swapSlots (some none) 0 2).graph.pair (τ c)
      = τ (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).graph.pair c) := fun c =>
    (congrArg _ (hτ c)).trans
      ((swapSlots_ihxSwap_swapSlots_pair ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC)
        (some none) none (some none) 1 0 2 hD (by decide) c).trans (hτ _).symm)
  have τv : ∀ (w : X.V) (i : Fin 3),
      τ (Sum.inl (some (some w), i)) = Sum.inl (some (some w), i) := by
    intro w i
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τl : ∀ l, τ (Sum.inr l) = Sum.inr l := by
    intro l
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ10 : τ (Sum.inl (some none, 0)) = Sum.inl (some none, 2) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ11 : τ (Sum.inl (some none, 1)) = Sum.inl (some none, 1) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ12 : τ (Sum.inl (some none, 2)) = Sum.inl (none, 1) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ20 : τ (Sum.inl (none, 0)) = Sum.inl (some none, 0) := by
    rw [hτ]
    simp
  have τ21 : τ (Sum.inl (none, 1)) = Sum.inl (none, 0) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  have τ22 : τ (Sum.inl (none, 2)) = Sum.inl (none, 2) := by
    rw [hτ]
    simp [Equiv.swap_apply_def]
  -- the half-edges of `X` sit in the two diagrams in corresponding places
  have key : ∀ a : HalfEdge X.V X.L,
      halfEdgeEquiv (Equiv.swap (none : Option (Option X.V)) (some none)) (dropLegsComm y z hyz)
          (fuseEquiv (⟨x, hxy⟩ : {l : X.L // l ≠ y}) ⟨z, hyz.symm⟩ hA
            (Sum.inl (fuseEquiv x y hxy (Sum.inl a))))
        = τ (fuseEquiv (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ⟨y, hyz⟩ hC
                (Sum.inl (fuseEquiv y z hyz (Sum.inl a)))) := by
    rintro (⟨w, i⟩ | l)
    · rw [fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, τv]
      change Sum.inl (Equiv.swap none (some none) (some (some w)), i) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    · by_cases h1 : l = x
      · rw [h1, fuseEquiv_inl_inr_left, fuseEquiv_inl_inl,
          fuseEquiv_inl_inr_of_ne y z hyz hxz hxy, fuseEquiv_inl_inr_left, τ22]
        change Sum.inl (Equiv.swap none (some none) (some none), 2) = _
        rw [Equiv.swap_apply_right]
      · by_cases h2 : l = y
        · rw [h2, fuseEquiv_inl_inr_right, fuseEquiv_inl_inl,
            fuseEquiv_inl_inr_left, fuseEquiv_inl_inl, τ12]
          change Sum.inl (Equiv.swap none (some none) (some none), 1) = _
          rw [Equiv.swap_apply_right]
        · by_cases h3 : l = z
          · rw [h3, fuseEquiv_inl_inr_of_ne x y hxy (Ne.symm hyz) (Ne.symm hxz),
              fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_right, fuseEquiv_inl_inl, τ11]
            change Sum.inl (Equiv.swap none (some none) none, 1) = _
            rw [Equiv.swap_apply_left]
          · rw [fuseEquiv_inl_inr_of_ne x y hxy h2 h1,
              fuseEquiv_inl_inr_of_ne _ _ hA (fun h => h3 (congrArg Subtype.val h))
                (fun h => h1 (congrArg Subtype.val h)),
              fuseEquiv_inl_inr_of_ne y z hyz h3 h2,
              fuseEquiv_inl_inr_of_ne _ _ hC (fun h => h2 (congrArg Subtype.val h))
                (fun h => h1 (congrArg Subtype.val h)), τl]
            rfl
  have hf1 : Equiv.swap (none : Option (Option X.V)) (some none) (some none) = none :=
    Equiv.swap_apply_right _ _
  have hf2 : Equiv.swap (none : Option (Option X.V)) (some none) none = some none :=
    Equiv.swap_apply_left _ _
  refine Iso.of_fuse_fuse X hxy hA (Equiv.swap none (some none)) (dropLegsComm y z hyz)
    (fun a => ?_) ?_ ?_ (fun t => ?_)
  · exact (congrArg _ (key a)).trans ((hpair _).trans
      ((congrArg τ (fuse_fuse_pair_emb X hyz hC a)).trans (key _).symm))
  · have e3 : halfEdgeEquiv (Equiv.swap (none : Option (Option X.V)) (some none))
        (dropLegsComm y z hyz)
        (fuseEquiv (⟨x, hxy⟩ : {l : X.L // l ≠ y}) ⟨z, hyz.symm⟩ hA (Sum.inl (Sum.inr ⟨x, hxy⟩)))
        = Sum.inl (some none, 2) := by
      rw [fuseEquiv_inl_inr_left]
      change Sum.inl (Equiv.swap none (some none) none, 2) = _
      rw [hf2]
    have e0 : (Sum.inl (Equiv.swap none (some none) (some none), 0) :
        HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩})
        = τ (Sum.inl (none, 1)) := by
      rw [hf1, τ21]
    refine Eq.trans ?_ e3.symm
    refine (congrArg _ e0).trans ((hpair _).trans ?_)
    refine Eq.trans (congrArg τ ?_) τ10
    exact (Diagram.pair_eq_iff _).mpr (fuse_fuse_pair_some_none_right X hxz hyz hC).symm
  · have e0 : (Sum.inl (Equiv.swap none (some none) none, 0) :
        HalfEdge (Option (Option X.V)) {l : {l : X.L // l ≠ z} // l ≠ ⟨y, hyz⟩})
        = τ (Sum.inl (none, 0)) := by
      rw [hf2, τ20]
    refine (congrArg _ e0).trans ((hpair _).trans ?_)
    exact (congrArg τ (fuse_pair_none_zero (X.fuse y z hyz) hC)).trans (τl _)
  · exact SiteKind.SameLegs.of_eq _ (filterMap_dropLegsComm y z hyz (X.legs t))

end jacobi

/-- The Jacobi identity for three legs that follow each other at a site, for a function `G` on
diagrams that respects the identification of diagrams, AS and IHX: merging `y` into `x` and then
`z` into the result, plus merging `z` into `x` and then the result into `y`, is merging `z` into
`y` and then the result into `x`. -/
theorem jacobi_fuse (κ : S → SiteKind) (G : TangleDiagram S → M)
    (hiso : ∀ D E : TangleDiagram S, Iso κ D E → G E = G D)
    (has : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), i ≠ j →
      G (D.swapSlots v i j) = - G D)
    (hihx : ∀ (D : TangleDiagram S) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      G D = G (D.ihxSwap v w 1 hD (by decide)) + G (D.ihxSwap v w 2 hD (by decide)))
    (X : TangleDiagram S) {s : S} {u v : List X.L} {x y z : X.L}
    (hl : X.legs s = u ++ x :: y :: z :: v) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G ((X.fuse x y hxy).fuse ⟨x, hxy⟩ ⟨z, hyz.symm⟩ fun h => hxz (congrArg Subtype.val h))
      + G ((X.fuse x z hxz).fuse ⟨y, hyz⟩ ⟨x, hxz⟩ fun h => hxy (congrArg Subtype.val h).symm)
      = G ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ fun h => hxy (congrArg Subtype.val h)) := by
  have hA : (⟨x, hxy⟩ : {l : X.L // l ≠ y}) ≠ ⟨z, hyz.symm⟩ :=
    fun h => hxz (congrArg Subtype.val h)
  have hB : (⟨y, hyz⟩ : {l : X.L // l ≠ z}) ≠ ⟨x, hxz⟩ :=
    fun h => hxy (congrArg Subtype.val h).symm
  have hC : (⟨x, hxz⟩ : {l : X.L // l ≠ z}) ≠ ⟨y, hyz⟩ :=
    fun h => hxy (congrArg Subtype.val h)
  have hD := fuse_fuse_swapSlots_pair X hxz hyz hC
  have e1 := has ((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC) none 0 1 (by decide)
  have e2 := hihx (((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1)
    (some none) none hD (Option.some_ne_none none)
  have e3 := has ((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
    (some none) none 1 hD (by decide)) (some none) 0 2 (by decide)
  have e4 := has ((((X.fuse y z hyz).fuse ⟨x, hxz⟩ ⟨y, hyz⟩ hC).swapSlots none 0 1).ihxSwap
    (some none) none 2 hD (by decide)) none 0 1 (by decide)
  have e5 := hiso _ _ (iso_fuse_fuse_ihxSwap_one X hxy hxz hyz hC κ hA hD)
  have e6 := hiso _ _ (iso_fuse_fuse_ihxSwap_two X hxz hyz hB hC κ hl hD)
  rw [← e5, ← e6, e3, e4, ← neg_add, ← e2, e1, neg_neg]

end TangleDiagram

end Jacobi
