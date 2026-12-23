import Canon.Lemmas.Jacobi.SupportSlide
import Canon.Lemmas.Jacobi.UnionAt

/-!
# The connected sum of chord diagrams along distinguished components

For a chord diagram `D` with support `X`, a component `c` of `X`, a chord diagram `D'` with
support `X'` and a component `c'` of `X'`, the diagram `D.connSumAlong c D' c'` has the two dashed
graphs side by side; the component `c`, cut open, is inserted into `c'`, and the other components
are kept. When all the components of `X` are circles, its class in the space of chord diagrams
depends only on the classes of `D` and `D'`: these are the lemmas under the connected sum
`Jacobi.SupportSpace.connSumAlong`.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

open Diagram TangleDiagram

variable {X X' : Type} [DecidableEq X']

/-- The places of the univalent vertices of a connected sum: the components of `X` other than
`c` keep the vertices of `D`, and the components of `X'` those of `D'`, the component `c'`
receiving before them the vertices that `D` has on `c`. -/
def connSumLegs (D : ListedDiagram X) (c : X) (D' : ListedDiagram X') (c' : X') :
    {x : X // x ≠ c} ⊕ X' → List (D.L ⊕ D'.L) :=
  Sum.elim (fun x => (D.legs x.1).map Sum.inl)
    (fun y => (if y = c' then (D.legs c).map Sum.inl else []) ++ (D'.legs y).map Sum.inr)

variable (D : ListedDiagram X) (c : X) (D' : ListedDiagram X') (c' : X')

theorem inl_mem_connSumLegs_inl (d : D.L) (x : {x : X // x ≠ c}) :
    Sum.inl d ∈ connSumLegs D c D' c' (Sum.inl x) ↔ d ∈ D.legs x.1 := by
  simp [connSumLegs]

theorem inl_mem_connSumLegs_inr (d : D.L) (y : X') :
    Sum.inl d ∈ connSumLegs D c D' c' (Sum.inr y) ↔ y = c' ∧ d ∈ D.legs c := by
  by_cases hy : y = c' <;> simp [connSumLegs, hy]

theorem inr_notMem_connSumLegs_inl (e : D'.L) (x : {x : X // x ≠ c}) :
    Sum.inr e ∉ connSumLegs D c D' c' (Sum.inl x) := by
  simp [connSumLegs]

theorem inr_mem_connSumLegs_inr (e : D'.L) (y : X') :
    Sum.inr e ∈ connSumLegs D c D' c' (Sum.inr y) ↔ e ∈ D'.legs y := by
  by_cases hy : y = c' <;> simp [connSumLegs, hy]

/-- The connected sum of a chord diagram `D` with support `X` and a chord diagram `D'` with
support `X'`, along the component `c` of `X` and the component `c'` of `X'`: the dashed graph
consists of the two dashed graphs side by side; the component `c` is cut open at the point where
its list of univalent vertices starts and inserted into `c'` before the first univalent vertex
of `D'`, so that on `c'` the univalent vertices that `D` has on `c` are followed by those of `D'`,
each in their own order; the other components of `X` and of `X'` keep their univalent
vertices. -/
abbrev connSumAlong : ListedDiagram ({x : X // x ≠ c} ⊕ X') :=
  .mk (V := D.V ⊕ D'.V) (L := D.L ⊕ D'.L) (graph := D.graph.sum D'.graph)
    (legs := connSumLegs D c D' c')
    (legs_nodup := by
      rintro (x | y)
      · exact (D.legs_nodup x.1).map Sum.inl_injective
      · refine List.Nodup.append ?_ ((D'.legs_nodup y).map Sum.inr_injective) ?_
        · split_ifs
          · exact (D.legs_nodup c).map Sum.inl_injective
          · exact List.nodup_nil
        · intro a ha hb
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hb
          split_ifs at ha
          · obtain ⟨d, -, hd⟩ := List.mem_map.mp ha
            exact Sum.inl_ne_inr hd
          · exact List.not_mem_nil ha)
    (legs_disjoint := by
      rintro z z' hzz' (d | e) hz hz'
      · rcases z with x | y <;> rcases z' with x' | y'
        · rw [inl_mem_connSumLegs_inl] at hz hz'
          exact D.legs_disjoint x.1 x'.1 (fun h => hzz' (congrArg Sum.inl (Subtype.ext h))) hz hz'
        · rw [inl_mem_connSumLegs_inl] at hz
          rw [inl_mem_connSumLegs_inr] at hz'
          exact D.legs_disjoint x.1 c x.2 hz hz'.2
        · rw [inl_mem_connSumLegs_inr] at hz
          rw [inl_mem_connSumLegs_inl] at hz'
          exact D.legs_disjoint x'.1 c x'.2 hz' hz.2
        · rw [inl_mem_connSumLegs_inr] at hz hz'
          exact hzz' (congrArg Sum.inr (hz.1.trans hz'.1.symm))
      · rcases z with x | y <;> rcases z' with x' | y'
        · exact inr_notMem_connSumLegs_inl D c D' c' e x hz
        · exact inr_notMem_connSumLegs_inl D c D' c' e x hz
        · exact inr_notMem_connSumLegs_inl D c D' c' e x' hz'
        · rw [inr_mem_connSumLegs_inr] at hz hz'
          exact D'.legs_disjoint y y' (fun h => hzz' (congrArg Sum.inr h)) hz hz')
    (legs_cover := by
      rintro (d | e)
      · obtain ⟨x, hx⟩ := D.legs_cover d
        by_cases hxc : x = c
        · exact ⟨Sum.inr c', (inl_mem_connSumLegs_inr D c D' c' d c').mpr ⟨rfl, hxc ▸ hx⟩⟩
        · exact ⟨Sum.inl ⟨x, hxc⟩, (inl_mem_connSumLegs_inl D c D' c' d ⟨x, hxc⟩).mpr hx⟩
      · obtain ⟨y, hy⟩ := D'.legs_cover e
        exact ⟨Sum.inr y, (inr_mem_connSumLegs_inr D c D' c' e y).mpr hy⟩)

theorem connSumAlong_legs_inl (x : {x : X // x ≠ c}) :
    (D.connSumAlong c D' c').legs (Sum.inl x) = (D.legs x.1).map Sum.inl :=
  rfl

theorem connSumAlong_legs_inr (y : X') :
    (D.connSumAlong c D' c').legs (Sum.inr y)
      = (if y = c' then (D.legs c).map Sum.inl else []) ++ (D'.legs y).map Sum.inr :=
  rfl

theorem connSumAlong_legs_self :
    (D.connSumAlong c D' c').legs (Sum.inr c')
      = (D.legs c).map Sum.inl ++ (D'.legs c').map Sum.inr := by
  rw [connSumAlong_legs_inr, if_pos rfl]

/-- Two chord diagrams with the same vertices and the same lists of univalent vertices and with
equal dashed graphs are equal. -/
theorem mk_congr_graph (V L : Type) [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {G G' : Diagram V L} (e : G = G') {Y : Type} (legs : Y → List L) (h₁ h₂ h₃) :
    (mk V L G legs h₁ h₂ h₃ : ListedDiagram Y) = mk V L G' legs h₁ h₂ h₃ := by
  subst e
  rfl

/-- Exchanging the partners of two half-edges of the second summand. -/
theorem connSumAlong_conj_swap_right (a b : HalfEdge D'.V D'.L) :
    D.connSumAlong c (D'.conj (Equiv.swap a b)) c'
      = (D.connSumAlong c D' c').conj (Equiv.swap (sumEquiv D.V D'.V D.L D'.L (Sum.inr a))
        (sumEquiv D.V D'.V D.L D'.L (Sum.inr b))) :=
  mk_congr_graph _ _ (sum_conj_swap_right D.graph D'.graph a b) _ _ _ _

/-- Exchanging the partners of two half-edges of the first summand. -/
theorem connSumAlong_conj_swap_left (a b : HalfEdge D.V D.L) :
    (D.conj (Equiv.swap a b)).connSumAlong c D' c'
      = (D.connSumAlong c D' c').conj (Equiv.swap (sumEquiv D.V D'.V D.L D'.L (Sum.inl a))
        (sumEquiv D.V D'.V D.L D'.L (Sum.inl b))) :=
  mk_congr_graph _ _ (sum_conj_swap_left D.graph D'.graph a b) _ _ _ _

theorem map_inl_sumCongr_right {A B B' : Type*} (g : B ≃ B') (l : List A) :
    l.map (Sum.inl : A → A ⊕ B') = (l.map Sum.inl).map (Equiv.sumCongr (Equiv.refl A) g) := by
  rw [List.map_map]
  rfl

theorem map_inl_sumCongr_left {A A' B : Type*} (g : A ≃ A') (l : List A) :
    (l.map g).map (Sum.inl : A' → A' ⊕ B)
      = (l.map Sum.inl).map (Equiv.sumCongr g (Equiv.refl B)) := by
  rw [List.map_map, List.map_map]
  rfl

theorem map_inr_sumCongr_right {A B B' : Type*} (g : B ≃ B') (l : List B) :
    (l.map g).map (Sum.inr : B' → A ⊕ B')
      = (l.map Sum.inr).map (Equiv.sumCongr (Equiv.refl A) g) := by
  rw [List.map_map, List.map_map]
  rfl

theorem map_inr_sumCongr_left {A A' B : Type*} (g : A ≃ A') (l : List B) :
    l.map (Sum.inr : B → A' ⊕ B) = (l.map Sum.inr).map (Equiv.sumCongr g (Equiv.refl B)) := by
  rw [List.map_map]
  rfl

/-- Renaming the univalent vertices of the second summand. -/
theorem connSumAlong_permLegs_right (σ : Equiv.Perm D'.L) :
    D.connSumAlong c (D'.permLegs σ) c'
      = (D.connSumAlong c D' c').permLegs (Equiv.sumCongr (Equiv.refl D.L) σ) := by
  refine mk_congr_legs _ _ _ (fun z => ?_) _ _ _ _ _ _
  rcases z with x | y
  · exact map_inl_sumCongr_right σ (D.legs x.1)
  · exact legs_sumCongr_right (y = c') σ (D.legs c) (D'.legs y)

/-- Renaming the univalent vertices of the first summand. -/
theorem connSumAlong_permLegs_left (σ : Equiv.Perm D.L) :
    (D.permLegs σ).connSumAlong c D' c'
      = (D.connSumAlong c D' c').permLegs (Equiv.sumCongr σ (Equiv.refl D'.L)) := by
  refine mk_congr_legs _ _ _ (fun z => ?_) _ _ _ _ _ _
  rcases z with x | y
  · exact map_inl_sumCongr_left σ (D.legs x.1)
  · exact legs_sumCongr_left (y = c') σ (D.legs c) (D'.legs y)

end ListedDiagram

namespace ListedDiagram

open Diagram TangleDiagram

variable {X : Type} {closed : X → Bool}

/-- Two chord diagrams are identified as soon as bijections of their vertices commute with the
pairings of the half-edges and carry the lists of univalent vertices to each other. -/
theorem Iso.of_pair {D E : ListedDiagram X} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hlegs : ∀ x, if closed x then (E.legs x).IsRotated ((D.legs x).map g)
      else E.legs x = (D.legs x).map g) : Iso closed D E := by
  refine ⟨f, g, ?_, hlegs⟩
  ext y
  obtain ⟨x, rfl⟩ := (halfEdgeEquiv f g).surjective y
  rw [hpair, Diagram.map_pair_apply]

/-- Equal lists place the univalent vertices in the same way, on a circle and on an interval. -/
theorem sameLegs_of_eq {α : Type*} (b : Bool) {l l' : List α} (h : l' = l) :
    if b then l'.IsRotated l else l' = l := by
  subst h
  split_ifs
  exacts [List.IsRotated.refl _, rfl]

variable (D : ListedDiagram X) {p q : D.L} (hpq : p ≠ q)

/-- In a chord diagram with two univalent vertices merged the old half-edges are paired as
before. -/
theorem fuse_pair_emb (x : HalfEdge D.V D.L) :
    (D.fuse p q hpq).graph.pair (fuseEquiv p q hpq (Sum.inl x))
      = fuseEquiv p q hpq (Sum.inl (D.graph.pair x)) := by
  change (ofPerm (fuseEquiv p q hpq) _ _ _).pair _ = _
  rw [ofPerm_pair_apply]
  rfl

/-- Slot `0` of the new vertex is joined to the remaining univalent vertex. -/
theorem fuse_pair_none_zero :
    (D.fuse p q hpq).graph.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := by
  change (ofPerm (fuseEquiv p q hpq) _ _ _).pair (Sum.inl ((none : Option D.V), 0))
    = Sum.inr (⟨p, hpq⟩ : {l : D.L // l ≠ q})
  rw [← fuseEquiv_inr_zero p q hpq, ofPerm_pair_apply]
  simp

/-- The remaining univalent vertex is joined to slot `0` of the new vertex. -/
theorem fuse_pair_leg :
    (D.fuse p q hpq).graph.pair (Sum.inr ⟨p, hpq⟩) = Sum.inl (none, 0) :=
  (((D.fuse p q hpq).graph.pair_eq_iff).mp (fuse_pair_none_zero D hpq)).symm

/-- Every half-edge of a chord diagram with two univalent vertices merged is an old half-edge,
slot `0` of the new vertex, or the half-edge of the remaining univalent vertex. -/
theorem fuse_cases (z : HalfEdge (Option D.V) {l : D.L // l ≠ q}) :
    (∃ x : HalfEdge D.V D.L, z = fuseEquiv p q hpq (Sum.inl x)) ∨ z = Sum.inl (none, 0) ∨
      z = Sum.inr ⟨p, hpq⟩ := by
  obtain ⟨y, rfl⟩ := (fuseEquiv (V := D.V) p q hpq).surjective z
  rcases y with x | i
  · exact Or.inl ⟨x, rfl⟩
  · fin_cases i
    · exact Or.inr (Or.inl (fuseEquiv_inr_zero p q hpq))
    · exact Or.inr (Or.inr (fuseEquiv_inr_one p q hpq))

/-- A chord diagram with two univalent vertices merged is identified with another diagram as
soon as bijections of the vertices respect the pairing of the old half-edges, the edge at the
new vertex and the lists of univalent vertices. -/
theorem Iso.of_fuse {E : ListedDiagram X} (f : Option D.V ≃ E.V)
    (g : {l : D.L // l ≠ q} ≃ E.L)
    (h1 : ∀ x : HalfEdge D.V D.L,
      E.graph.pair (halfEdgeEquiv f g (fuseEquiv p q hpq (Sum.inl x)))
        = halfEdgeEquiv f g (fuseEquiv p q hpq (Sum.inl (D.graph.pair x))))
    (h2 : E.graph.pair (Sum.inl (f none, 0)) = Sum.inr (g ⟨p, hpq⟩))
    (hlegs : ∀ x, E.legs x = ((D.fuse p q hpq).legs x).map g) :
    Iso closed (D.fuse p q hpq) E := by
  refine Iso.of_pair f g (fun z => ?_) (fun x => sameLegs_of_eq (closed x) (hlegs x))
  rcases fuse_cases D hpq z with ⟨x, rfl⟩ | rfl | rfl
  · exact (h1 x).trans (congrArg (halfEdgeEquiv f g) (fuse_pair_emb D hpq x).symm)
  · exact h2.trans (congrArg (halfEdgeEquiv f g) (fuse_pair_none_zero D hpq).symm)
  · refine Eq.trans ?_ (congrArg (halfEdgeEquiv f g) (fuse_pair_leg D hpq).symm)
    exact (E.graph.pair_eq_iff).mpr h2.symm

end ListedDiagram

namespace ListedDiagram

open Diagram TangleDiagram

variable {X X' : Type} [DecidableEq X'] (D : ListedDiagram X) (c : X) (D' : ListedDiagram X')
  (c' : X')

/-- The pairing of a connected sum on the half-edges of its first summand. -/
theorem connSumAlong_pair_inl (x : HalfEdge D.V D.L) :
    (D.connSumAlong c D' c').graph.pair (sumEquiv D.V D'.V D.L D'.L (Sum.inl x))
      = sumEquiv D.V D'.V D.L D'.L (Sum.inl (D.graph.pair x)) :=
  sum_pair_inl D.graph D'.graph x

/-- The pairing of a connected sum on the half-edges of its second summand. -/
theorem connSumAlong_pair_inr (y : HalfEdge D'.V D'.L) :
    (D.connSumAlong c D' c').graph.pair (sumEquiv D.V D'.V D.L D'.L (Sum.inr y))
      = sumEquiv D.V D'.V D.L D'.L (Sum.inr (D'.graph.pair y)) :=
  sum_pair_inr D.graph D'.graph y

/-- Merging two univalent vertices of the second summand. -/
theorem iso_connSumAlong_fuse_right {closed : {x : X // x ≠ c} ⊕ X' → Bool} {p q : D'.L}
    (hpq : p ≠ q) (hpq' : (Sum.inr p : D.L ⊕ D'.L) ≠ Sum.inr q) :
    Iso closed ((D.connSumAlong c D' c').fuse (Sum.inr p) (Sum.inr q) hpq')
      (D.connSumAlong c (D'.fuse p q hpq) c') := by
  refine Iso.of_fuse (D.connSumAlong c D' c') hpq' (optionSumRight D.V D'.V)
    (subtypeSumRight D.L q) (fun x => ?_) ?_ (fun z => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V D'.V D.L D'.L).surjective x
    have key : ∀ z : HalfEdge D.V D.L ⊕ HalfEdge D'.V D'.L,
        halfEdgeEquiv (optionSumRight D.V D'.V) (subtypeSumRight D.L q)
          (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl (sumEquiv D.V D'.V D.L D'.L z)))
        = sumEquiv D.V (Option D'.V) D.L {l : D'.L // l ≠ q}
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
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumRight D.V D'.V)
        (subtypeSumRight D.L q) (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl z)))
        (connSumAlong_pair_inl D c D' c' y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      exact connSumAlong_pair_inl D c (D'.fuse p q hpq) c' y
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumRight D.V D'.V)
        (subtypeSumRight D.L q) (fuseEquiv (Sum.inr p) (Sum.inr q) hpq' (Sum.inl z)))
        (connSumAlong_pair_inr D c D' c' w).symm)
      refine Eq.trans ?_ (key (Sum.inr (D'.graph.pair w))).symm
      refine (connSumAlong_pair_inr D c (D'.fuse p q hpq) c' _).trans ?_
      exact congrArg (fun z => sumEquiv D.V (Option D'.V) D.L {l : D'.L // l ≠ q} (Sum.inr z))
        (fuse_pair_emb D' hpq w)
  · have h := connSumAlong_pair_inr D c (D'.fuse p q hpq) c' (Sum.inl (none, 0))
    rw [fuse_pair_none_zero] at h
    exact h
  · rcases z with x | y
    · have h := legs_fuse_right True q (D.legs x.1) ([] : List D'.L)
      simp only [if_true, List.filterMap_nil, List.map_nil, List.append_nil] at h
      exact h
    · exact legs_fuse_right (y = c') q (D.legs c) (D'.legs y)

/-- Merging two univalent vertices of the first summand. -/
theorem iso_connSumAlong_fuse_left {closed : {x : X // x ≠ c} ⊕ X' → Bool} {p q : D.L}
    (hpq : p ≠ q) (hpq' : (Sum.inl p : D.L ⊕ D'.L) ≠ Sum.inl q) :
    Iso closed ((D.connSumAlong c D' c').fuse (Sum.inl p) (Sum.inl q) hpq')
      ((D.fuse p q hpq).connSumAlong c D' c') := by
  refine Iso.of_fuse (D.connSumAlong c D' c') hpq' (optionSumLeft D.V D'.V)
    (subtypeSumLeft D'.L q) (fun x => ?_) ?_ (fun z => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv D.V D'.V D.L D'.L).surjective x
    have key : ∀ z : HalfEdge D.V D.L ⊕ HalfEdge D'.V D'.L,
        halfEdgeEquiv (optionSumLeft D.V D'.V) (subtypeSumLeft D'.L q)
          (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl (sumEquiv D.V D'.V D.L D'.L z)))
        = sumEquiv (Option D.V) D'.V {l : D.L // l ≠ q} D'.L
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
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumLeft D.V D'.V)
        (subtypeSumLeft D'.L q) (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl z)))
        (connSumAlong_pair_inl D c D' c' y).symm)
      refine Eq.trans ?_ (key (Sum.inl (D.graph.pair y))).symm
      refine (connSumAlong_pair_inl (D.fuse p q hpq) c D' c' _).trans ?_
      exact congrArg (fun z => sumEquiv (Option D.V) D'.V {l : D.L // l ≠ q} D'.L (Sum.inl z))
        (fuse_pair_emb D hpq y)
    · refine (congrArg _ (key (Sum.inr w))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (optionSumLeft D.V D'.V)
        (subtypeSumLeft D'.L q) (fuseEquiv (Sum.inl p) (Sum.inl q) hpq' (Sum.inl z)))
        (connSumAlong_pair_inr D c D' c' w).symm)
      refine Eq.trans ?_ (key (Sum.inr (D'.graph.pair w))).symm
      exact connSumAlong_pair_inr (D.fuse p q hpq) c D' c' w
  · have h := connSumAlong_pair_inl (D.fuse p q hpq) c D' c' (Sum.inl (none, 0))
    rw [fuse_pair_none_zero] at h
    exact h
  · rcases z with x | y
    · have h := legs_fuse_left True q (D.legs x.1) ([] : List D'.L)
      simp only [if_true, List.map_nil, List.append_nil] at h
      exact h
    · exact legs_fuse_left (y = c') q (D.legs c) (D'.legs y)

end ListedDiagram

namespace Diagram

variable {V W L M : Type*}

/-- The vertices of the first summand, among the vertices of a disjoint union of two graphs. -/
def firstSummand (V W L M : Type*) : Set ((V ⊕ W) ⊕ (L ⊕ M)) :=
  Set.range (Sum.map Sum.inl Sum.inl)

theorem inr_mem_firstSummand (w : L ⊕ M) :
    (Sum.inr w : (V ⊕ W) ⊕ (L ⊕ M)) ∈ firstSummand V W L M ↔ ∃ d, w = Sum.inl d := by
  constructor
  · rintro ⟨c | c, hc⟩
    · exact absurd hc (by simp)
    · exact ⟨c, (Sum.inr_injective hc).symm⟩
  · rintro ⟨d, rfl⟩
    exact ⟨Sum.inr d, rfl⟩

/-- No edge leaves the first summand of a disjoint union of two graphs. -/
theorem sum_adj_firstSummand (D : Diagram V L) (E : Diagram W M) (a b : (V ⊕ W) ⊕ (L ⊕ M))
    (h : (D.sum E).Adj a b) (ha : a ∈ firstSummand V W L M) : b ∈ firstSummand V W L M := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨z, rfl⟩ := (sumEquiv V W L M).surjective x
  rcases z with y | w
  · refine ⟨vertexOf (D.pair y), ?_⟩
    rw [← vertexOf_sumEquiv_inl]
    exact congrArg vertexOf (sum_pair_inl D E y).symm
  · exfalso
    obtain ⟨c, hc⟩ := ha
    have h2 := hc.trans (vertexOf_sumEquiv_inr (V := V) (L := L) w)
    generalize vertexOf w = u at h2
    rcases c with c | c <;> rcases u with u | u
    · exact Sum.inl_ne_inr (Sum.inl_injective h2)
    · exact Sum.inl_ne_inr h2
    · exact Sum.inr_ne_inl h2
    · exact Sum.inl_ne_inr (Sum.inr_injective h2)

end Diagram

namespace Diagram

variable {V W L M W' M' V' L' : Type*}

/-- Transport of the second summand of a disjoint union along bijections of its vertices. -/
theorem sum_pair_sumCongr_right (D : Diagram V L) (E : Diagram W M) (E' : Diagram W' M')
    (f : W ≃ W') (g : M ≃ M') (hG : E' = E.map (TangleDiagram.halfEdgeEquiv f g))
    (x : HalfEdge (V ⊕ W) (L ⊕ M)) :
    (D.sum E').pair (TangleDiagram.halfEdgeEquiv (Equiv.sumCongr (Equiv.refl V) f)
        (Equiv.sumCongr (Equiv.refl L) g) x)
      = TangleDiagram.halfEdgeEquiv (Equiv.sumCongr (Equiv.refl V) f)
        (Equiv.sumCongr (Equiv.refl L) g) ((D.sum E).pair x) := by
  have e : sumMapEquiv (Equiv.refl (HalfEdge V L)) (TangleDiagram.halfEdgeEquiv f g)
      = TangleDiagram.halfEdgeEquiv (Equiv.sumCongr (Equiv.refl V) f)
        (Equiv.sumCongr (Equiv.refl L) g) := by
    ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl
  have h := sum_map D E (Equiv.refl _) (TangleDiagram.halfEdgeEquiv f g)
  rw [map_refl, ← hG, e] at h
  rw [h, map_pair_apply]

/-- Transport of the first summand of a disjoint union along bijections of its vertices. -/
theorem sum_pair_sumCongr_left (D : Diagram V L) (D' : Diagram V' L') (E : Diagram W M)
    (f : V ≃ V') (g : L ≃ L') (hG : D' = D.map (TangleDiagram.halfEdgeEquiv f g))
    (x : HalfEdge (V ⊕ W) (L ⊕ M)) :
    (D'.sum E).pair (TangleDiagram.halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl W))
        (Equiv.sumCongr g (Equiv.refl M)) x)
      = TangleDiagram.halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl W))
        (Equiv.sumCongr g (Equiv.refl M)) ((D.sum E).pair x) := by
  have e : sumMapEquiv (TangleDiagram.halfEdgeEquiv f g) (Equiv.refl (HalfEdge W M))
      = TangleDiagram.halfEdgeEquiv (Equiv.sumCongr f (Equiv.refl W))
        (Equiv.sumCongr g (Equiv.refl M)) := by
    ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl
  have h := sum_map D E (TangleDiagram.halfEdgeEquiv f g) (Equiv.refl _)
  rw [map_refl, ← hG, e] at h
  rw [h, map_pair_apply]

end Diagram

namespace ListedDiagram

/-- The lists of a connected sum on a component of the second support, when the second summand
is replaced by an identified diagram. -/
theorem sameLegs_connSum_right {A B B' : Type*} (c : Prop) [Decidable c] (b : Bool) (g : B ≃ B')
    (P : List A) (l : List B) (l' : List B')
    (h : if b then l'.IsRotated (l.map g) else l' = l.map g) (hc : c → l' = l.map g) :
    if b then ((if c then P.map Sum.inl else []) ++ l'.map Sum.inr).IsRotated
        (((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
          (Equiv.sumCongr (Equiv.refl A) g))
      else (if c then P.map Sum.inl else []) ++ l'.map Sum.inr
        = ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
          (Equiv.sumCongr (Equiv.refl A) g) := by
  have e : ((if c then P.map Sum.inl else []) ++ l.map Sum.inr).map
      (Equiv.sumCongr (Equiv.refl A) g)
      = (if c then P.map Sum.inl else []) ++ (l.map g).map Sum.inr := by
    split_ifs <;> simp [Function.comp_def]
  rw [e]
  by_cases hcc : c
  · rw [hc hcc]
    exact sameLegs_of_eq b rfl
  · rw [if_neg hcc, List.nil_append, List.nil_append]
    cases b
    · exact congrArg (List.map Sum.inr) h
    · exact List.IsRotated.map h Sum.inr

end ListedDiagram

namespace SupportSpace

open ListedDiagram Diagram TangleDiagram

variable {k : Type*} [CommRing k] {X X' : Type} [DecidableEq X'] (closed' : X' → Bool)
  (c : X) (c' : X')

/-- AS in the second summand of a connected sum. -/
theorem of_connSumAlong_swapSlots_right {closed : {x : X // x ≠ c} ⊕ X' → Bool}
    (D : ListedDiagram X) (D' : ListedDiagram X') (v : D'.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed (D.connSumAlong c (D'.swapSlots v i j) c')
      = - of k closed (D.connSumAlong c D' c') := by
  rw [show D'.swapSlots v i j = D'.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) from rfl,
    connSumAlong_conj_swap_right]
  exact of_swapSlots (D.connSumAlong c D' c') (Sum.inr v) hij

/-- AS in the first summand of a connected sum. -/
theorem of_connSumAlong_swapSlots_left {closed : {x : X // x ≠ c} ⊕ X' → Bool}
    (D : ListedDiagram X) (D' : ListedDiagram X') (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    of k closed ((D.swapSlots v i j).connSumAlong c D' c')
      = - of k closed (D.connSumAlong c D' c') := by
  rw [show D.swapSlots v i j = D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) from rfl,
    connSumAlong_conj_swap_left]
  exact of_swapSlots (D.connSumAlong c D' c') (Sum.inl v) hij

/-- IHX in the second summand of a connected sum. -/
theorem of_connSumAlong_ihx_right {closed : {x : X // x ≠ c} ⊕ X' → Bool}
    (D : ListedDiagram X) (D' : ListedDiagram X') {v w : D'.V} (hvw : v ≠ w)
    (hD : D'.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed (D.connSumAlong c D' c')
      = of k closed (D.connSumAlong c (D'.ihxH v w) c')
        - of k closed (D.connSumAlong c (D'.ihxX v w) c') := by
  have hD' : (D.connSumAlong c D' c').graph.pair (Sum.inl (Sum.inr v, 0))
      = Sum.inl (Sum.inr w, 0) := by
    have h := connSumAlong_pair_inr D c D' c' (Sum.inl (v, 0))
    rw [hD] at h
    exact h
  have g1 : D.graph.sum (((D'.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).conj
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).conj
        (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2))))
      = (((D.graph.sum D'.graph).conj
          (Equiv.swap (Sum.inl (Sum.inr v, 2)) (Sum.inl (Sum.inr w, 2)))).conj
          (Equiv.swap (Sum.inl (Sum.inr v, 1)) (Sum.inl (Sum.inr v, 2)))).conj
          (Equiv.swap (Sum.inl (Sum.inr w, 1)) (Sum.inl (Sum.inr w, 2))) := by
    rw [sum_conj_swap_right, sum_conj_swap_right, sum_conj_swap_right]
    rfl
  have g2 : D.graph.sum ((D'.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).conj
        (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2))))
      = ((D.graph.sum D'.graph).conj
          (Equiv.swap (Sum.inl (Sum.inr v, 2)) (Sum.inl (Sum.inr w, 1)))).conj
          (Equiv.swap (Sum.inl (Sum.inr w, 1)) (Sum.inl (Sum.inr w, 2))) := by
    rw [sum_conj_swap_right, sum_conj_swap_right]
    rfl
  have e1 : D.connSumAlong c (D'.ihxH v w) c'
      = (D.connSumAlong c D' c').ihxH (Sum.inr v) (Sum.inr w) :=
    mk_congr_graph _ _ g1 _ _ _ _
  have e2 : D.connSumAlong c (D'.ihxX v w) c'
      = (D.connSumAlong c D' c').ihxX (Sum.inr v) (Sum.inr w) :=
    mk_congr_graph _ _ g2 _ _ _ _
  rw [e1, e2]
  exact of_ihx (D.connSumAlong c D' c') (fun h => hvw (Sum.inr_injective h)) hD'

/-- IHX in the first summand of a connected sum. -/
theorem of_connSumAlong_ihx_left {closed : {x : X // x ≠ c} ⊕ X' → Bool}
    (D : ListedDiagram X) (D' : ListedDiagram X') {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of k closed (D.connSumAlong c D' c')
      = of k closed ((D.ihxH v w).connSumAlong c D' c')
        - of k closed ((D.ihxX v w).connSumAlong c D' c') := by
  have hD' : (D.connSumAlong c D' c').graph.pair (Sum.inl (Sum.inl v, 0))
      = Sum.inl (Sum.inl w, 0) := by
    have h := connSumAlong_pair_inl D c D' c' (Sum.inl (v, 0))
    rw [hD] at h
    exact h
  have g1 : (((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).conj
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).conj
        (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2)))).sum D'.graph
      = (((D.graph.sum D'.graph).conj
          (Equiv.swap (Sum.inl (Sum.inl v, 2)) (Sum.inl (Sum.inl w, 2)))).conj
          (Equiv.swap (Sum.inl (Sum.inl v, 1)) (Sum.inl (Sum.inl v, 2)))).conj
          (Equiv.swap (Sum.inl (Sum.inl w, 1)) (Sum.inl (Sum.inl w, 2))) := by
    rw [sum_conj_swap_left, sum_conj_swap_left, sum_conj_swap_left]
    rfl
  have g2 : ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).conj
        (Equiv.swap (Sum.inl (w, 1)) (Sum.inl (w, 2)))).sum D'.graph
      = ((D.graph.sum D'.graph).conj
          (Equiv.swap (Sum.inl (Sum.inl v, 2)) (Sum.inl (Sum.inl w, 1)))).conj
          (Equiv.swap (Sum.inl (Sum.inl w, 1)) (Sum.inl (Sum.inl w, 2))) := by
    rw [sum_conj_swap_left, sum_conj_swap_left]
    rfl
  have e1 : (D.ihxH v w).connSumAlong c D' c'
      = (D.connSumAlong c D' c').ihxH (Sum.inl v) (Sum.inl w) :=
    mk_congr_graph _ _ g1 _ _ _ _
  have e2 : (D.ihxX v w).connSumAlong c D' c'
      = (D.connSumAlong c D' c').ihxX (Sum.inl v) (Sum.inl w) :=
    mk_congr_graph _ _ g2 _ _ _ _
  rw [e1, e2]
  exact of_ihx (D.connSumAlong c D' c') (fun h => hvw (Sum.inl_injective h)) hD'

/-- STU in the second summand of a connected sum. -/
theorem of_connSumAlong_stu_right {closed : {x : X // x ≠ c} ⊕ X' → Bool}
    (D : ListedDiagram X) (D' : ListedDiagram X') {y : X'} {l₁ l₂ : List D'.L} {p q : D'.L}
    (hpq : p ≠ q) (hl : D'.legs y = l₁ ++ p :: q :: l₂) :
    of k closed (D.connSumAlong c (D'.fuse p q hpq) c')
      = of k closed (D.connSumAlong c D' c')
        - of k closed (D.connSumAlong c (D'.permLegs (Equiv.swap p q)) c') := by
  have hpq' : (Sum.inr p : D.L ⊕ D'.L) ≠ Sum.inr q := fun h => hpq (Sum.inr_injective h)
  have e0 : ((if y = c' then (D.legs c).map Sum.inl else []) ++ (D'.legs y).map Sum.inr
        : List (D.L ⊕ D'.L))
      = ((if y = c' then (D.legs c).map Sum.inl else []) ++ l₁.map Sum.inr)
        ++ Sum.inr p :: Sum.inr q :: l₂.map Sum.inr := by
    rw [hl, List.map_append, List.map_cons, List.map_cons, List.append_assoc]
  have hl' : (D.connSumAlong c D' c').legs (Sum.inr y)
      = ((if y = c' then (D.legs c).map Sum.inl else []) ++ l₁.map Sum.inr)
        ++ Sum.inr p :: Sum.inr q :: l₂.map Sum.inr := e0
  have h := of_stu (k := k) (closed := closed) (D.connSumAlong c D' c') hpq' hl'
  have e : Equiv.sumCongr (Equiv.refl D.L) (Equiv.swap p q)
      = Equiv.swap (Sum.inr p) (Sum.inr q) := Equiv.Perm.sumCongr_refl_swap p q
  rw [of_iso (iso_connSumAlong_fuse_right D c D' c' hpq hpq'), connSumAlong_permLegs_right]
  exact h.trans (congrArg (fun σ => of k closed (D.connSumAlong c D' c')
    - of k closed ((D.connSumAlong c D' c').permLegs σ)) e.symm)

/-- STU in the first summand of a connected sum. -/
theorem of_connSumAlong_stu_left {closed : {x : X // x ≠ c} ⊕ X' → Bool}
    (D : ListedDiagram X) (D' : ListedDiagram X') {x : X} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    of k closed ((D.fuse p q hpq).connSumAlong c D' c')
      = of k closed (D.connSumAlong c D' c')
        - of k closed ((D.permLegs (Equiv.swap p q)).connSumAlong c D' c') := by
  have hpq' : (Sum.inl p : D.L ⊕ D'.L) ≠ Sum.inl q := fun h => hpq (Sum.inl_injective h)
  have e : Equiv.sumCongr (Equiv.swap p q) (Equiv.refl D'.L)
      = Equiv.swap (Sum.inl p) (Sum.inl q) := Equiv.Perm.sumCongr_swap_refl p q
  rw [of_iso (iso_connSumAlong_fuse_left D c D' c' hpq hpq'), connSumAlong_permLegs_left]
  refine Eq.trans ?_ (congrArg (fun σ => of k closed (D.connSumAlong c D' c')
    - of k closed ((D.connSumAlong c D' c').permLegs σ)) e.symm)
  by_cases hx : x = c
  · subst hx
    have e0 : ((if c' = c' then (D.legs x).map Sum.inl else []) ++ (D'.legs c').map Sum.inr
          : List (D.L ⊕ D'.L))
        = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q
          :: (l₂.map Sum.inl ++ (D'.legs c').map Sum.inr) := by
      rw [if_pos rfl, hl, List.map_append, List.map_cons, List.map_cons, List.append_assoc]
      rfl
    have hl' : (D.connSumAlong x D' c').legs (Sum.inr c')
        = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q
          :: (l₂.map Sum.inl ++ (D'.legs c').map Sum.inr) := e0
    exact of_stu (k := k) (closed := closed) (D.connSumAlong x D' c') hpq' hl'
  · have e0 : ((D.legs x).map Sum.inl : List (D.L ⊕ D'.L))
        = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q :: l₂.map Sum.inl := by
      rw [hl, List.map_append, List.map_cons, List.map_cons]
    have hl' : (D.connSumAlong c D' c').legs (Sum.inl ⟨x, hx⟩)
        = l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q :: l₂.map Sum.inl := e0
    exact of_stu (k := k) (closed := closed) (D.connSumAlong c D' c') hpq' hl'

section iso

variable [Invertible (2 : k)]

/-- In a connected sum the univalent vertices of the first summand fill circles, apart from those
on the component that was inserted. -/
theorem connSumAlong_firstSummand (D : ListedDiagram X) (D' : ListedDiagram X')
    (t : {x : X // x ≠ c} ⊕ X') (ht : t ≠ Sum.inr c') (v : D.L ⊕ D'.L)
    (hv : v ∈ (D.connSumAlong c D' c').legs t)
    (hvP : (Sum.inr v : (D.V ⊕ D'.V) ⊕ (D.L ⊕ D'.L)) ∈ firstSummand D.V D'.V D.L D'.L) :
    Sum.elim (fun _ : {x : X // x ≠ c} => true) closed' t = true ∧
      ∀ w ∈ (D.connSumAlong c D' c').legs t,
        (Sum.inr w : (D.V ⊕ D'.V) ⊕ (D.L ⊕ D'.L)) ∈ firstSummand D.V D'.V D.L D'.L := by
  rcases t with x | y
  · refine ⟨rfl, fun w hw => ?_⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hw
    exact (inr_mem_firstSummand _).mpr ⟨d, rfl⟩
  · obtain ⟨d, rfl⟩ := (inr_mem_firstSummand v).mp hvP
    exact absurd (congrArg Sum.inr ((inl_mem_connSumLegs_inr D c D' c' d y).mp hv).1) ht

/-- Identified second summands give connected sums with the same class. -/
theorem of_connSumAlong_iso_right (D : ListedDiagram X) {D' E' : ListedDiagram X'}
    (h : ListedDiagram.Iso closed' D' E') :
    of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') (D.connSumAlong c E' c')
      = of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
        (D.connSumAlong c D' c') := by
  classical
  obtain ⟨f, g, hG, hl⟩ := h
  have hmap : ∀ l : List D'.L, (l.map g).map g.symm = l := fun l => by simp
  have hmap' : ∀ l : List E'.L, (l.map g.symm).map g = l := fun l => by simp
  have hperm : ((E'.legs c').map g.symm).Perm (D'.legs c') := by
    have h1 := hl c'
    split_ifs at h1 with hc
    · have h2 := h1.perm.map g.symm
      rwa [hmap] at h2
    · rw [h1, hmap]
  have hself : (D.connSumAlong c D' c').legs (Sum.inr c')
      = (D.legs c).map Sum.inl ++ (D'.legs c').map Sum.inr := connSumAlong_legs_self D c D' c'
  have hp1 : ((D.legs c).map Sum.inl ++ ((E'.legs c').map g.symm).map Sum.inr).Perm
      ((D.connSumAlong c D' c').legs (Sum.inr c')) := by
    rw [hself]
    exact List.Perm.append_left _ (hperm.map _)
  -- the connected sum with `E'` is the connected sum with `D'`, its list on `c'` read from `E'`
  have hA : ListedDiagram.Iso (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
      ((D.connSumAlong c D' c').setSite (Sum.inr c')
        ((D.legs c).map Sum.inl ++ ((E'.legs c').map g.symm).map Sum.inr))
      (D.connSumAlong c E' c') := by
    refine Iso.of_pair (Equiv.sumCongr (Equiv.refl D.V) f) (Equiv.sumCongr (Equiv.refl D.L) g)
      (fun x => sum_pair_sumCongr_right D.graph D'.graph E'.graph f g hG x) (fun z => ?_)
    rcases z with x | y
    · refine sameLegs_of_eq _ ?_
      rw [setSite_legs_of_ne _ _ (by simp)]
      exact map_inl_sumCongr_right g (D.legs x.1)
    · by_cases hy : y = c'
      · subst hy
        refine sameLegs_of_eq _ ?_
        rw [setSite_legs_self _ hp1, List.map_append, ← map_inl_sumCongr_right,
          ← map_inr_sumCongr_right, hmap']
        exact connSumAlong_legs_self D c E' y
      · rw [setSite_legs_of_ne _ _ (fun e => hy (Sum.inr_injective e))]
        exact sameLegs_connSum_right (y = c') (closed' y) g (D.legs c) (D'.legs y) (E'.legs y)
          (hl y) (fun e => absurd e hy)
  rw [of_iso hA]
  by_cases hc : closed' c' = true
  · have hrot : ((D'.legs c').map (Sum.inr : D'.L → D.L ⊕ D'.L)).IsRotated
        (((E'.legs c').map g.symm).map Sum.inr) := by
      have h1 := hl c'
      rw [if_pos hc] at h1
      have h2 := (h1.map g.symm).symm
      rw [hmap] at h2
      exact h2.map Sum.inr
    have key := of_setSite_rotate_after (k := k)
      (closed := Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') (D.connSumAlong c D' c')
      (Sum.inr c') hc ((D.legs c).map Sum.inl) ((D'.legs c').map Sum.inr)
      (((E'.legs c').map g.symm).map Sum.inr) (List.Perm.of_eq hself.symm) hrot
      (firstSummand D.V D'.V D.L D'.L) (sum_adj_firstSummand D.graph D'.graph)
      (fun v hv => by
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
        exact (inr_mem_firstSummand _).mpr ⟨d, rfl⟩)
      (fun v hv hvP => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hv
        obtain ⟨d, hd⟩ := (inr_mem_firstSummand _).mp hvP
        exact Sum.inr_ne_inl hd)
      (connSumAlong_firstSummand closed' c c' D D')
    rw [key, ← hself, setSite_self]
  · have h1 := hl c'
    rw [if_neg hc] at h1
    rw [h1, hmap, ← hself, setSite_self]

/-- Identified first summands give connected sums with the same class, when all the components
of the first support are circles. -/
theorem of_connSumAlong_iso_left {D E : ListedDiagram X}
    (h : ListedDiagram.Iso (fun _ : X => true) D E) (D' : ListedDiagram X') :
    of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') (E.connSumAlong c D' c')
      = of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
        (D.connSumAlong c D' c') := by
  classical
  obtain ⟨f, g, hG, hl⟩ := h
  have hmap : ∀ l : List D.L, (l.map g).map g.symm = l := fun l => by simp
  have hmap' : ∀ l : List E.L, (l.map g.symm).map g = l := fun l => by simp
  have hrot : ∀ x, (E.legs x).IsRotated ((D.legs x).map g) := fun x => by
    have h1 := hl x
    rwa [if_pos rfl] at h1
  have hrotc : ((E.legs c).map g.symm).IsRotated (D.legs c) := by
    have h2 := (hrot c).map g.symm
    rwa [hmap] at h2
  have hself : (D.connSumAlong c D' c').legs (Sum.inr c')
      = (D.legs c).map Sum.inl ++ (D'.legs c').map Sum.inr := connSumAlong_legs_self D c D' c'
  have hp1 : (((E.legs c).map g.symm).map Sum.inl ++ (D'.legs c').map Sum.inr).Perm
      ((D.connSumAlong c D' c').legs (Sum.inr c')) := by
    rw [hself]
    exact List.Perm.append_right _ (hrotc.perm.map _)
  -- the connected sum of `E` is the connected sum of `D`, its list on `c'` read from `E`
  have hA : ListedDiagram.Iso (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
      ((D.connSumAlong c D' c').setSite (Sum.inr c')
        (((E.legs c).map g.symm).map Sum.inl ++ (D'.legs c').map Sum.inr))
      (E.connSumAlong c D' c') := by
    refine Iso.of_pair (Equiv.sumCongr f (Equiv.refl D'.V)) (Equiv.sumCongr g (Equiv.refl D'.L))
      (fun x => sum_pair_sumCongr_left D.graph E.graph D'.graph f g hG x) (fun z => ?_)
    rcases z with x | y
    · rw [setSite_legs_of_ne _ _ (by simp),
        if_pos (show Sum.elim (fun _ : {x : X // x ≠ c} => true) closed' (Sum.inl x) = true
          from rfl)]
      have h2 := (hrot x.1).map (Sum.inl : E.L → E.L ⊕ D'.L)
      rw [map_inl_sumCongr_left] at h2
      exact h2
    · by_cases hy : y = c'
      · subst hy
        refine sameLegs_of_eq _ ?_
        rw [setSite_legs_self _ hp1, List.map_append, ← map_inl_sumCongr_left,
          ← map_inr_sumCongr_left, hmap']
        exact connSumAlong_legs_self E c D' y
      · rw [setSite_legs_of_ne _ _ (fun e => hy (Sum.inr_injective e))]
        refine sameLegs_of_eq _ ?_
        rw [connSumAlong_legs_inr, connSumAlong_legs_inr, if_neg hy, if_neg hy, List.nil_append,
          List.nil_append]
        exact map_inr_sumCongr_left g (D'.legs y)
  rw [of_iso hA]
  have key := of_setSite_rotate_block (k := k)
    (closed := Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') (D.connSumAlong c D' c')
    (Sum.inr c') ((D.legs c).map Sum.inl) (((E.legs c).map g.symm).map Sum.inl)
    ((D'.legs c').map Sum.inr) (List.Perm.of_eq hself.symm) (hrotc.symm.map Sum.inl)
    (firstSummand D.V D'.V D.L D'.L) (sum_adj_firstSummand D.graph D'.graph)
    (fun v hv => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
      exact (inr_mem_firstSummand _).mpr ⟨d, rfl⟩)
    (fun v hv hvP => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hv
      obtain ⟨d, hd⟩ := (inr_mem_firstSummand _).mp hvP
      exact Sum.inr_ne_inl hd)
    (connSumAlong_firstSummand closed' c c' D D')
  rw [key, ← hself, setSite_self]

/-- The component `c`, cut open at any place, may be inserted at any place of `c'`: if the
univalent vertices of `D'` on `c'` are the list `l₁` followed by the list `l₂`, and `r` lists
those of `D` on `c` from another starting point, then the diagram in which `r` stands between
`l₁` and `l₂` has the class of the connected sum. -/
theorem of_connSumAlong_insert (D : ListedDiagram X) (D' : ListedDiagram X')
    [DecidableEq ({x : X // x ≠ c} ⊕ X')] {l₁ l₂ : List D'.L}
    (h : D'.legs c' = l₁ ++ l₂) {r : List D.L} (hr : (D.legs c).IsRotated r) :
    of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
        ((D.connSumAlong c D' c').setSite (Sum.inr c')
          (l₁.map Sum.inr ++ (r.map Sum.inl ++ l₂.map Sum.inr)))
      = of k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed')
        (D.connSumAlong c D' c') := by
  have hself : (D.connSumAlong c D' c').legs (Sum.inr c')
      = (D.legs c).map Sum.inl ++ (l₁.map Sum.inr ++ l₂.map Sum.inr) := by
    rw [connSumAlong_legs_self, h, List.map_append]
  have hP1 : ∀ v ∈ (D.legs c).map (Sum.inl : D.L → D.L ⊕ D'.L),
      (Sum.inr v : (D.V ⊕ D'.V) ⊕ (D.L ⊕ D'.L)) ∈ firstSummand D.V D'.V D.L D'.L := by
    intro v hv
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
    exact (inr_mem_firstSummand _).mpr ⟨d, rfl⟩
  have hP2 : ∀ v ∈ r.map (Sum.inl : D.L → D.L ⊕ D'.L),
      (Sum.inr v : (D.V ⊕ D'.V) ⊕ (D.L ⊕ D'.L)) ∈ firstSummand D.V D'.V D.L D'.L := by
    intro v hv
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
    exact (inr_mem_firstSummand _).mpr ⟨d, rfl⟩
  have hP3 : ∀ l : List D'.L, ∀ v ∈ l.map (Sum.inr : D'.L → D.L ⊕ D'.L),
      (Sum.inr v : (D.V ⊕ D'.V) ⊕ (D.L ⊕ D'.L)) ∉ firstSummand D.V D'.V D.L D'.L := by
    intro l v hv hvP
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hv
    obtain ⟨d, hd⟩ := (inr_mem_firstSummand _).mp hvP
    exact Sum.inr_ne_inl hd
  have hP4 : ∀ v ∈ l₁.map (Sum.inr : D'.L → D.L ⊕ D'.L) ++ l₂.map Sum.inr,
      (Sum.inr v : (D.V ⊕ D'.V) ⊕ (D.L ⊕ D'.L)) ∉ firstSummand D.V D'.V D.L D'.L := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hP3 l₁ v hv
    · exact hP3 l₂ v hv
  have hp0 : ((D.legs c).map Sum.inl ++ (l₁.map Sum.inr ++ l₂.map Sum.inr)).Perm
      ((D.connSumAlong c D' c').legs (Sum.inr c')) := List.Perm.of_eq hself.symm
  have hp1 : ([] ++ (l₁.map Sum.inr ++ (r.map Sum.inl ++ l₂.map Sum.inr))).Perm
      ((D.connSumAlong c D' c').legs (Sum.inr c')) := by
    refine List.Perm.trans ?_ hp0
    rw [List.nil_append, ← List.append_assoc, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    exact List.perm_append_comm.trans (List.Perm.append_right _ (hr.perm.map _).symm)
  have h1 := of_setSite_block (k := k)
    (closed := Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') (D.connSumAlong c D' c')
    (Sum.inr c') (r.map Sum.inl) (firstSummand D.V D'.V D.L D'.L)
    (sum_adj_firstSummand D.graph D'.graph) hP2 (connSumAlong_firstSummand closed' c c' D D')
    (l₁.map Sum.inr) [] (l₂.map Sum.inr) hP4 hp1
  have h2 := of_setSite_rotate_block (k := k)
    (closed := Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') (D.connSumAlong c D' c')
    (Sum.inr c') ((D.legs c).map Sum.inl) (r.map Sum.inl) (l₁.map Sum.inr ++ l₂.map Sum.inr)
    hp0 (hr.map Sum.inl) (firstSummand D.V D'.V D.L D'.L)
    (sum_adj_firstSummand D.graph D'.graph) hP1 hP4 (connSumAlong_firstSummand closed' c c' D D')
  rw [List.nil_append, List.nil_append] at h1
  rw [← h1, h2, ← hself, setSite_self]

end iso

end SupportSpace

end Jacobi

end
