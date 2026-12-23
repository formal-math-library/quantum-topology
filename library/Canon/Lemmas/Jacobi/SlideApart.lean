import Canon.Lemmas.Jacobi.ProductLaws

/-!
# Sliding a leg across a part of a diagram that does not contain it

Over any commutative ring, a leg on the skeleton can be moved across all the legs of a union of
connected components of the graph, provided the leg itself lies outside that union. The Kirchhoff
sum over a set of half-edges closed under the pairing vanishes because the two ends of every edge
cancel, and when the moved leg lies outside the union no diagram with a loop occurs; so nothing is
divided by `2`. Hence the class of a product `Jacobi.TangleDiagram.unionAt s D E` depends only on
the class of its second factor, over any commutative ring.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype V]
variable {R : Type*} [CommRing R]

/-- The Kirchhoff law on a set of half-edges closed under the pairing, over any commutative ring:
the two ends of each edge cancel. -/
theorem kirchhoff_sum_pair (D : Diagram V L) {n : V}
    (hloop : D.pair (Sum.inl (n, 1)) = Sum.inl (n, 2)) (T : Finset (HalfEdge V L))
    (hT : ∀ h ∈ T, D.pair h ∈ T) (hn1 : Sum.inl (n, 1) ∉ T) (hn2 : Sum.inl (n, 2) ∉ T) :
    ∑ h ∈ T, (D.conj (swap h (Sum.inl (n, 2)))).cls R = 0 := by
  refine Finset.sum_involution (fun h _ => D.pair h) (fun h hh => ?_)
    (fun h _ _ => D.pair_ne h) (fun h hh => hT h hh) (fun h _ => D.pair_pair h)
  rw [kirchhoff_pair D hloop h (by rintro rfl; exact hn1 hh) (by rintro rfl; exact hn2 hh)]
  exact add_neg_cancel _

variable [Fintype L]

/-- The Kirchhoff law for the edge of a leg `ℓ` that is cut off, over any commutative ring: moving
its new end onto the edges of the legs of a union `P` of components that does not contain `ℓ`
gives classes with sum zero. -/
theorem sum_cls_cutLeg_conj_of_notMem (G : Diagram V L) (ℓ : L) (P : Set (V ⊕ L))
    [DecidablePred (· ∈ P)] (hP : ∀ a b, G.Adj a b → a ∈ P → b ∈ P) (hℓ : Sum.inr ℓ ∉ P) :
    ∑ v : {l : L // l ≠ ℓ}, (if Sum.inr v.1 ∈ P then
      ((G.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).cls R else 0) = 0 := by
  have hloop := G.cutLeg_pair_loop ℓ
  let emb : HalfEdge V L ↪ HalfEdge (Option V) {l : L // l ≠ ℓ} :=
    ⟨fun y => cutEquiv ℓ (Sum.inl y), fun a b h => Sum.inl_injective ((cutEquiv ℓ).injective h)⟩
  let T := (Finset.univ.filter (fun y : HalfEdge V L => vertexOf y ∈ P)).map emb
  have hT : ∀ h ∈ T, (G.cutLeg ℓ).pair h ∈ T := by
    intro h hh
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hh
    rw [Finset.mem_filter] at hy
    refine Finset.mem_map.mpr ⟨G.pair y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP _ _ (G.adj_pair y) hy.2⟩, ?_⟩
    exact (G.cutLeg_pair_cutEquiv ℓ y).symm
  have hn : ∀ j : Fin 3, j ≠ 0 → Sum.inl (none, j) ∉ T := by
    intro j hj hh
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hh
    rcases y with ⟨v, i⟩ | l
    · simp [emb, cutEquiv] at hy
    · by_cases hl : l = ℓ
      · simp [emb, cutEquiv, hl] at hy
        exact hj hy.symm
      · simp [emb, cutEquiv, hl] at hy
  have key := kirchhoff_sum_pair (R := R) (G.cutLeg ℓ) hloop T hT (hn 1 (by decide))
    (hn 2 (by decide))
  rw [Finset.sum_map, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type] at key
  have h1 : ∑ x : V, ∑ y : Fin 3, (if vertexOf (Sum.inl (x, y) : HalfEdge V L) ∈ P then
      ((G.cutLeg ℓ).conj (Equiv.swap (emb (Sum.inl (x, y))) (Sum.inl (none, 2)))).cls R else 0)
      = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : (Sum.inl w : V ⊕ L) ∈ P
    · have e : ∀ y : Fin 3, (if vertexOf (Sum.inl (w, y) : HalfEdge V L) ∈ P then
          ((G.cutLeg ℓ).conj (Equiv.swap (emb (Sum.inl (w, y))) (Sum.inl (none, 2)))).cls R
          else 0) = ((G.cutLeg ℓ).conj
            (Equiv.swap (Sum.inl (some w, y)) (Sum.inl (none, 2)))).cls R :=
        fun y => if_pos hw
      rw [Finset.sum_congr rfl fun y _ => e y]
      exact kirchhoff_vertex (G.cutLeg ℓ) hloop (v := some w) (by simp)
    · exact Finset.sum_eq_zero fun y _ => if_neg hw
  rw [h1, zero_add, Fintype.sum_eq_add_sum_subtype_ne _ ℓ] at key
  have h2 : (if vertexOf (Sum.inr ℓ : HalfEdge V L) ∈ P then
      ((G.cutLeg ℓ).conj (Equiv.swap (emb (Sum.inr ℓ)) (Sum.inl (none, 2)))).cls R else 0) = 0 :=
    if_neg hℓ
  rw [h2, zero_add] at key
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  have : emb (Sum.inr v.1) = Sum.inr v := by simp [emb, cutEquiv, v.2]
  rw [this]
  rfl

end Diagram

namespace TangleSpace

open TangleDiagram Diagram

section link

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The generalised link relation over any commutative ring: the sum of the diagrams in which the
leg `ℓ` is merged into the legs of a union `P` of connected components of the graph that does not
contain `ℓ` vanishes. -/
theorem sum_fuse_eq_zero_of_notMem (F : TangleDiagram S) (ℓ : F.L)
    (P : Set (F.V ⊕ F.L)) [DecidablePred (· ∈ P)]
    (hP : ∀ a b, F.graph.Adj a b → a ∈ P → b ∈ P) (hℓ : Sum.inr ℓ ∉ P) :
    ∑ v : {v : F.L // v ≠ ℓ},
      (if Sum.inr v.1 ∈ P then of k κ (F.fuse v.1 ℓ v.2) else 0) = 0 := by
  rcases isEmpty_or_nonempty {v : F.L // v ≠ ℓ} with hE | ⟨⟨v₀⟩⟩
  · exact Finset.sum_of_isEmpty _
  · have hgraph : ∀ v : {v : F.L // v ≠ ℓ}, (F.fuse v.1 ℓ v.2).graph =
        ((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))) := by
      intro v
      rw [cutLeg, ofPerm_conj, ofPerm_conj, ← fuseEquiv_eq_cutEquiv]
      rfl
    have h1 : ∀ v : {v : F.L // v ≠ ℓ},
        (((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)))).LegLinked :=
      fun v => hgraph v ▸ (F.fuse v.1 ℓ v.2).linked_leg
    have key := sum_of_withGraph_conj_eq_zero (k := k) (κ := κ) (F.fuse v₀.1 ℓ v₀.2)
      (fun v : {v : F.L // v ≠ ℓ} => Sum.inr v.1 ∈ P)
      (fun v => (F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2))))
      none (i := 0) (j := 1) (by decide) h1 (sum_cls_cutLeg_conj_of_notMem F.graph ℓ P hP hℓ)
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
    exact congrArg (fun D => if Sum.inr v.1 ∈ P then of k κ D else 0)
      ((F.fuse v₀.1 ℓ v₀.2).withGraph_congr (hgraph v) (F.fuse v.1 ℓ v.2).linked_leg (h1 v))

end link

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind} (s : S)

/-- Over any commutative ring, a leg on the skeleton can be moved across all the legs of a union
of components of the graph that does not contain it, when these legs are its right neighbours. -/
theorem of_setLegs_slide_eq_of_notMem (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (a : F.L) (l₁ r l₂ : List F.L)
    (hperm : (l₁ ++ a :: (r ++ l₂)).Perm (F.legs s)) (P : Set (F.V ⊕ F.L))
    (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P)
    (hr : ∀ v, v ∈ r ↔ v ≠ a ∧ Sum.inr v ∈ P) (ha : Sum.inr a ∉ P) :
    of k κ (F.setLegs s (l₁ ++ a :: (r ++ l₂))) = of k κ (F.setLegs s (l₁ ++ r ++ a :: l₂)) := by
  classical
  have hslide := of_setLegs_slide (k := k) (κ := κ) F hs a r l₂ l₁ hperm
  have hperm' : (l₁ ++ r ++ a :: l₂).Perm (F.legs s) := by
    refine List.Perm.trans ?_ hperm
    rw [List.append_assoc]
    refine List.Perm.append_left l₁ ?_
    exact (List.perm_middle (l₁ := r) (l₂ := l₂) (a := a))
  have hnd : r.Nodup := by
    have h1 : (l₁ ++ a :: (r ++ l₂)).Nodup := hperm.nodup_iff.mpr (F.legs_nodup s)
    have h2 := (List.nodup_append.mp h1).2.1
    rw [List.nodup_cons] at h2
    exact (List.nodup_append.mp h2.2).1
  set m₀ := (l₁ ++ r ++ l₂).filterMap (F.keepLeg a) with hm₀
  have hfuse : ∀ v : {v : F.L // v ≠ a},
      (F.setLegs s (l₁ ++ r ++ a :: l₂)).fuse v.1 a v.2 = F.fuseSetLegs s v.1 a v.2 m₀ := by
    intro v
    rw [setLegs_fuse F s hperm' v.1 a v.2, hm₀]
    congr 1
    simp only [List.filterMap_append, List.filterMap_cons, keepLeg_self]
  have hsum : (r.map (slideTerm k κ F s a m₀)).sum = 0 := by
    have hk := sum_fuse_eq_zero_of_notMem (k := k) (κ := κ) (F.setLegs s (l₁ ++ r ++ a :: l₂)) a
      P hP ha
    rw [← List.sum_toFinset _ hnd]
    rw [← hk]
    have e1 : ∑ v ∈ r.toFinset, slideTerm k κ F s a m₀ v
        = ∑ v : F.L, if v ∈ r then slideTerm k κ F s a m₀ v else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp
    rw [e1]
    have e2 : ∑ v : F.L, (if v ∈ r then slideTerm k κ F s a m₀ v else 0)
        = ∑ v ∈ Finset.univ.filter (· ≠ a), if v ∈ r then slideTerm k κ F s a m₀ v else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_).symm
      have hva : v = a := by simpa using hv
      rw [if_neg]
      rw [hva, hr]
      exact fun h => h.1 rfl
    rw [e2, Finset.sum_subtype (Finset.univ.filter (· ≠ a)) (p := (· ≠ a)) (by simp)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : v.1 ∈ r ↔ Sum.inr v.1 ∈ P := by
      rw [hr]
      exact ⟨fun h => h.2, fun h => ⟨v.2, h⟩⟩
    by_cases hvP : Sum.inr v.1 ∈ P
    · rw [if_pos (hv.mpr hvP), slideTerm, dif_pos v.2, ← hfuse v]
      exact (if_pos hvP).symm
    · rw [if_neg (fun h => hvP (hv.mp h))]
      exact (if_neg hvP).symm
  rw [hsum, neg_zero, sub_eq_zero] at hslide
  exact hslide

/-- A leg of the second factor of a product does not lie in the first factor. -/
theorem inr_inr_notMem_firstPart (D : TangleDiagram Unit) (E : TangleDiagram S) (x : E.L) :
    (Sum.inr (Sum.inr x) : (unionAt s D E).V ⊕ (unionAt s D E).L) ∉ firstPart s D E := fun h => by
  obtain ⟨d, hd⟩ := (inr_mem_firstPart s D E _).mp h
  exact Sum.inr_ne_inl hd

/-- Over any commutative ring, in a product along a circle, the first leg of the second factor
can be moved behind its other legs. -/
theorem of_unionAt_rotate_snd (D : TangleDiagram Unit) (E : TangleDiagram S)
    (hs : κ s = SiteKind.circle) (x : E.L) (m : List E.L) (hm : (x :: m).Perm (E.legs s)) :
    of k κ ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ (m ++ [x]).map Sum.inr))
      = of k κ ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ (x :: m).map Sum.inr)) := by
  have hperm : ((Sum.inr x : D.L ⊕ E.L) :: ((D.legs ()).map Sum.inl ++ m.map Sum.inr)).Perm
      ((unionAt s D E).legs s) := by
    rw [unionAt_legs_self]
    refine List.Perm.trans (List.perm_middle (l₁ := (D.legs ()).map Sum.inl)).symm ?_
    exact List.Perm.append_left _ (hm.map Sum.inr)
  have hr : ∀ v : D.L ⊕ E.L, v ∈ (D.legs ()).map Sum.inl ↔
      v ≠ Sum.inr x ∧ (Sum.inr v : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ firstPart s D E := by
    intro v
    refine Iff.trans ?_ (and_congr_right' (inr_mem_firstPart s D E v).symm)
    constructor
    · intro hv
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨Sum.inl_ne_inr, d, rfl⟩
    · rintro ⟨-, d, rfl⟩
      exact List.mem_map.mpr ⟨d, D.mem_legs_unit d, rfl⟩
  have h1 := of_iso (k := k) (Iso.setLegs_rotate (κ := κ) (unionAt s D E) hs hperm)
  have h2 := of_setLegs_slide_eq_of_notMem (k := k) (κ := κ) (unionAt s D E) (Or.inr hs)
    (Sum.inr x) [] ((D.legs ()).map Sum.inl) (m.map Sum.inr) hperm (firstPart s D E)
    (firstPart_adj s D E) hr (inr_inr_notMem_firstPart s D E x)
  have e1 : (D.legs ()).map Sum.inl ++ (m ++ [x]).map (Sum.inr : E.L → D.L ⊕ E.L)
      = ((D.legs ()).map Sum.inl ++ m.map Sum.inr) ++ [Sum.inr x] := by
    rw [List.map_append, List.append_assoc]
    rfl
  exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e1).trans (h1.trans h2)

/-- Over any commutative ring, identified second factors give the same class of the product. -/
theorem of_unionAt_iso_snd (D : TangleDiagram Unit) {E E' : TangleDiagram S}
    (h : Iso κ E E') : of k κ (unionAt s D E') = of k κ (unionAt s D E) := by
  by_cases hs : κ s = SiteKind.circle
  · obtain ⟨f, g, hg, hl⟩ := h
    have hrot : (E'.legs s).IsRotated ((E.legs s).map g) := by
      have := hl s
      rw [hs] at this
      exact this
    have hmap : ((E'.legs s).map g.symm).map g = E'.legs s := by
      rw [List.map_map]
      simp
    have hrot' : (E.legs s).IsRotated ((E'.legs s).map g.symm) := by
      have h1 := (hrot.map g.symm).symm
      rw [List.map_map] at h1
      simpa using h1
    have hperm : ((E'.legs s).map g.symm).Perm (E.legs s) := hrot'.perm.symm
    have hiso : Iso κ (unionAt s D (E.setLegs s ((E'.legs s).map g.symm))) (unionAt s D E') := by
      refine iso_unionAt_right s D f g hg (fun t => ?_) (fun _ => ?_)
      · by_cases ht : t = s
        · subst ht
          exact SiteKind.SameLegs.of_eq _
            ((congrArg (List.map g) (setLegs_legs_self E hperm)).trans hmap).symm
        · have e : (E.legs t).map g = ((E.setLegs s ((E'.legs s).map g.symm)).legs t).map g :=
            congrArg (List.map g) (setLegs_legs_of_ne E _ ht).symm
          exact e ▸ hl t
      · exact ((congrArg (List.map g) (setLegs_legs_self E hperm)).trans hmap).symm
    rw [of_iso hiso, unionAt_setLegs_right s D E hperm]
    have key := eq_of_isRotated
      (fun l => of k κ ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ l.map Sum.inr)))
      (E.legs s) (fun x m hm => of_unionAt_rotate_snd s D E hs x m hm) (List.Perm.refl _) hrot'
    refine key.trans ?_
    have e : (D.legs ()).map Sum.inl ++ (E.legs s).map Sum.inr = (unionAt s D E).legs s :=
      (unionAt_legs_self s D E).symm
    exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e).trans
      (congrArg (of k κ) (setLegs_self (unionAt s D E) s))
  · exact of_unionAt_iso_right_of_ne_circle s D h hs

/-- Over any commutative ring, the link relation in the second factor of a product. -/
theorem sum_of_unionAt_fuse_snd (D : TangleDiagram Unit) (E : TangleDiagram S) {t : S}
    {ℓ : E.L} (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ E.legs t) :
    ∑ v : {v : E.L // v ≠ ℓ},
      (if v.1 ∈ E.legs t then of k κ (unionAt s D (E.fuse v.1 ℓ v.2)) else 0) = 0 := by
  classical
  have hℓ' : (Sum.inr ℓ : D.L ⊕ E.L) ∈ (unionAt s D E).legs t :=
    (inr_mem_unionAt_legs s D E ℓ t).mpr hℓ
  have hlink := of_link (k := k) (κ := κ) (unionAt s D E) ht hℓ'
  let P : Set ((unionAt s D E).V ⊕ (unionAt s D E).L) := {y | y ∈ firstPart s D E ∧ t = s}
  have hP : ∀ a b, (unionAt s D E).graph.Adj a b → a ∈ P → b ∈ P :=
    fun a b hab ha => ⟨firstPart_adj s D E a b hab ha.1, ha.2⟩
  have hK := sum_fuse_eq_zero_of_notMem (k := k) (κ := κ) (unionAt s D E) (Sum.inr ℓ) P hP
    (fun h => inr_inr_notMem_firstPart s D E ℓ h.1)
  have key := sum_inr_eq_zero_of_sum_eq_zero (A := D.L) (B := E.L) ℓ
    (fun w => of k κ ((unionAt s D E).fuse w.1 (Sum.inr ℓ) w.2))
    (fun w => w.1 ∈ (unionAt s D E).legs t)
    (fun w => (Sum.inr w.1 : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ P) hlink hK
    (fun a => by
      refine (inl_mem_unionAt_legs s D E a t).trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      exact (inr_mem_firstPart s D E _).mpr ⟨a, rfl⟩)
    (fun b h => by
      obtain ⟨d, hd⟩ := (inr_mem_firstPart s D E _).mp h.1
      exact Sum.inr_ne_inl hd)
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  by_cases hv : v.1 ∈ E.legs t
  · rw [if_pos hv]
    refine Eq.trans ?_ (if_pos ((inr_mem_unionAt_legs s D E v.1 t).mpr hv)).symm
    exact of_iso (iso_unionAt_fuse_right s D E v.2 _)
  · rw [if_neg hv]
    exact (if_neg (fun h => hv ((inr_mem_unionAt_legs s D E v.1 t).mp h))).symm

/-- Over any commutative ring, on a component of the skeleton the first diagram may be inserted at
any place among the legs of the second: if the legs of `E` on `s` are the list `l₁` followed by
the list `l₂`, the diagram in which the legs of `D` stand between `l₁` and `l₂` has the class of
the product. -/
theorem of_unionAt_setLegs_snd (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram Unit) (E : TangleDiagram S) (l₁ l₂ : List E.L)
    (h : E.legs s = l₁ ++ l₂) :
    of k κ ((unionAt s D E).setLegs s
        (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)))
      = of k κ (unionAt s D E) := by
  have hr : ∀ (a : E.L) (v : D.L ⊕ E.L), v ∈ (D.legs ()).map Sum.inl ↔
      v ≠ Sum.inr a ∧ (Sum.inr v : (unionAt s D E).V ⊕ (unionAt s D E).L) ∈ firstPart s D E := by
    intro a v
    refine Iff.trans ?_ (and_congr_right' (inr_mem_firstPart s D E v).symm)
    constructor
    · intro hv
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨Sum.inl_ne_inr, d, rfl⟩
    · rintro ⟨-, d, rfl⟩
      exact List.mem_map.mpr ⟨d, D.mem_legs_unit d, rfl⟩
  have key : ∀ l₁ l₂ : List E.L, (l₁ ++ l₂).Perm (E.legs s) →
      of k κ ((unionAt s D E).setLegs s
          (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)))
        = of k κ ((unionAt s D E).setLegs s
          ((D.legs ()).map Sum.inl ++ (l₁ ++ l₂).map Sum.inr)) := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro l₂ _; rfl
    | append_singleton l₁ a ih =>
      intro l₂ hp
      have hp' : (l₁ ++ a :: l₂).Perm (E.legs s) := by
        rw [List.append_assoc] at hp
        exact hp
      have hperm : (l₁.map (Sum.inr : E.L → D.L ⊕ E.L) ++
          Sum.inr a :: ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)).Perm
          ((unionAt s D E).legs s) := by
        rw [unionAt_legs_self]
        have e : (l₁.map (Sum.inr : E.L → D.L ⊕ E.L) ++
            Sum.inr a :: ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)).Perm
            ((D.legs ()).map Sum.inl ++ (l₁ ++ a :: l₂).map Sum.inr) := by
          rw [List.map_append, List.map_cons]
          refine List.Perm.trans ?_ List.perm_append_comm
          rw [List.append_assoc]
          refine List.Perm.append_left _ ?_
          refine List.Perm.cons _ ?_
          exact List.perm_append_comm
        exact e.trans (List.Perm.append_left _ (hp'.map Sum.inr))
      have h1 := of_setLegs_slide_eq_of_notMem (k := k) (κ := κ) (unionAt s D E) hs
        (Sum.inr a) (l₁.map Sum.inr) ((D.legs ()).map Sum.inl) (l₂.map Sum.inr) hperm
        (firstPart s D E) (firstPart_adj s D E) (hr a) (inr_inr_notMem_firstPart s D E a)
      have e1 : (l₁ ++ [a]).map (Sum.inr : E.L → D.L ⊕ E.L) ++
          ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr)
          = l₁.map Sum.inr ++ Sum.inr a :: ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr) := by
        simp
      have e2 : l₁.map (Sum.inr : E.L → D.L ⊕ E.L) ++ (D.legs ()).map Sum.inl ++
          Sum.inr a :: l₂.map Sum.inr
          = l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ (a :: l₂).map Sum.inr) := by
        simp
      have e3 : (l₁ ++ [a]) ++ l₂ = l₁ ++ a :: l₂ := by simp
      exact (congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e1).trans
        (h1.trans ((congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e2).trans
          ((ih (a :: l₂) hp').trans (congrArg (fun l => of k κ
            ((unionAt s D E).setLegs s ((D.legs ()).map Sum.inl ++ l.map Sum.inr))) e3.symm))))
  have h2 := key l₁ l₂ (h ▸ List.Perm.refl _)
  have e : (D.legs ()).map Sum.inl ++ (l₁ ++ l₂).map Sum.inr = (unionAt s D E).legs s := by
    rw [← h]
    exact (unionAt_legs_self s D E).symm
  exact h2.trans ((congrArg (fun l => of k κ ((unionAt s D E).setLegs s l)) e).trans
    (congrArg (of k κ) (setLegs_self (unionAt s D E) s)))

/-- Over any commutative ring, the class of the product of two diagrams on one site does not
depend on their order, whatever the kind of the site. -/
theorem of_unionAt_comm_snd (κ : Unit → SiteKind) (D E : TangleDiagram Unit) :
    of k κ (unionAt () E D) = of k κ (unionAt () D E) := by
  by_cases hκ : κ () = SiteKind.interval
  · have h1 := of_unionAt_setLegs_snd (k := k) (κ := κ) () (Or.inl hκ) D E (E.legs ()) []
      (List.append_nil _).symm
    rw [← h1]
    have hp : ((E.legs ()).map (Sum.inr : E.L → D.L ⊕ E.L) ++
        ((D.legs ()).map Sum.inl ++ ([] : List E.L).map Sum.inr)).Perm
        ((unionAt () D E).legs ()) := by
      rw [unionAt_legs_self, List.map_nil, List.append_nil]
      exact List.perm_append_comm
    refine of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L,
      Diagram.sum_comm D.graph E.graph, fun t => ?_⟩
    cases t
    refine SiteKind.SameLegs.of_eq _ ?_
    have e : (E.legs ()).map (Sum.inl : E.L → E.L ⊕ D.L) ++ (D.legs ()).map Sum.inr
        = ((E.legs ()).map (Sum.inr : E.L → D.L ⊕ E.L) ++
          ((D.legs ()).map Sum.inl ++ ([] : List E.L).map Sum.inr)).map
            (Equiv.sumComm D.L E.L) := by
      simp [Function.comp_def]
    exact (unionAt_legs_self () E D).trans
      (e.trans (congrArg (List.map (Equiv.sumComm D.L E.L))
        (setLegs_legs_self (unionAt () D E) (s := ()) hp).symm))
  · exact (of_iso (iso_unionAt_comm hκ E D)).symm

/-- Over any commutative ring, inserting two diagrams on one line into a component of the
skeleton, one after the other, gives the same class in either order. -/
theorem of_unionAt_unionAt_comm (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D₁ D₂ : TangleDiagram Unit) (E : TangleDiagram S) :
    of k κ (unionAt s D₁ (unionAt s D₂ E)) = of k κ (unionAt s D₂ (unionAt s D₁ E)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k] TangleSpace k κ,
      ∀ G : TangleDiagram Unit, φ (of k _ G) = of k κ (unionAt s G E) :=
    ⟨lift (fun G => of k κ (unionAt s G E))
      (fun G G' h => by
        obtain ⟨f, g, hg, hl⟩ := h
        have e : G'.legs () = (G.legs ()).map g := hl ()
        exact of_iso (iso_unionAt_left s E f g hg (SiteKind.SameLegs.of_eq _
          (congrArg (fun l => l.map Sum.inl ++ (E.legs s).map Sum.inr) e))))
      (fun G v _ _ hij => of_unionAt_swapSlots_left s G E v hij)
      (fun G _ _ hD hvw => of_unionAt_ihx_left s G E hD hvw)
      (fun G t _ _ _ _ hpq _ hl => of_unionAt_stu_left s G E hpq hs hl)
      (fun _ _ _ ht _ => absurd ht (by decide)),
      fun G => lift_of _ _ _ _ _ _ G⟩
  rw [of_iso (iso_unionAt_assoc s D₁ D₂ E), of_iso (iso_unionAt_assoc s D₂ D₁ E), ← hφ, ← hφ,
    of_unionAt_comm_snd (fun _ : Unit => SiteKind.interval) D₂ D₁]

end TangleSpace

end Jacobi

end
