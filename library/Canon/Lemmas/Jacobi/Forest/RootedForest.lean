import Canon.Lemmas.Jacobi.Forest.ReadingMap
import Canon.Lemmas.Jacobi.Forest.RootedDefs
import Canon.Lemmas.Jacobi.Restrict
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.TreeAS

/-!
# Rooted forests on a strand

A *rooted forest* at a strand `z` is a Jacobi diagram without cycles in which every connected
component has exactly one leg on `z`, its root. When the other legs carry plain colours, the
class of a rooted forest in the stacking algebra is the product, along the strand, of the Lie
words of its trees, read from the roots and evaluated at the struts that join `z` to the
colours, with the commutator as bracket (`Jacobi.TangleSpace.of_eq_prod_strutLie`). In
particular a tree with one of its legs put on a strand is the Lie word read from this leg
(`Jacobi.Forest.of_rootAt`).

The proof removes the trivalent vertices one by one: the vertex next to the first root is taken
off the strand by the STU relation, which turns the bracket at the vertex into a commutator; a
first root joined to a leg by an edge is a strut, which splits off as a factor.
-/

noncomputable section

namespace Jacobi

open Diagram

/-! ### Lie words in the struts -/

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] {ι : Type*}

/-- The value of a Lie polynomial in the letters `ι` at the struts from the site `z` to the
sites `c i`, in the stacking algebra of Jacobi diagrams with the commutator as bracket. -/
def strutLie (c : ι → S) (z : S) (hzc : ∀ i, z ≠ c i) :
    FreeLieAlgebra k ι →ₗ[k] TangleSpace k κ :=
  (FreeAlgebra.lift k fun i => of k κ (struts z (c i) (hzc i) 1)).toLinearMap ∘ₗ
    (FreeLieAlgebra.toFreeAlgebra k ι : FreeLieAlgebra k ι →ₗ[k] FreeAlgebra k ι)

variable {k κ}

/-- The value of a Lie polynomial at the struts is that of its image in the free associative
algebra, whose letters go to the classes of the struts. -/
theorem strutLie_apply (c : ι → S) (z : S) (hzc : ∀ i, z ≠ c i) (x : FreeLieAlgebra k ι) :
    strutLie k κ c z hzc x = FreeAlgebra.lift k (fun i => of k κ (struts z (c i) (hzc i) 1))
      (FreeLieAlgebra.toFreeAlgebra k ι x) :=
  rfl

/-- A letter goes to its strut. -/
theorem strutLie_of (c : ι → S) (z : S) (hzc : ∀ i, z ≠ c i) (i : ι) :
    strutLie k κ c z hzc (FreeLieAlgebra.of k i) = of k κ (struts z (c i) (hzc i) 1) := by
  rw [strutLie_apply, FreeLieAlgebra.toFreeAlgebra_of, FreeAlgebra.lift_ι_apply]

/-- A bracket goes to the commutator. -/
theorem strutLie_lie (c : ι → S) (z : S) (hzc : ∀ i, z ≠ c i) (a b : FreeLieAlgebra k ι) :
    strutLie k κ c z hzc ⁅a, b⁆ = strutLie k κ c z hzc a * strutLie k κ c z hzc b
      - strutLie k κ c z hzc b * strutLie k κ c z hzc a := by
  rw [strutLie_apply, FreeLieAlgebra.toFreeAlgebra_lie, map_sub, map_mul, map_mul]
  rfl

end TangleSpace

namespace TangleDiagram

variable {S : Type}

/-! ### Rooted forests -/

/-- A rooted forest at the site `z`: the graph has no cycle, no leg at `z` is met by the reading
from a leg at `z`, and every other leg is met by the reading from some leg at `z`. So every
connected component is a tree with exactly one leg at `z`, its root. -/
structure IsRootedForest (F : TangleDiagram S) (z : S) : Prop where
  acyclic : ¬ F.graph.HasCycle
  notMem_of_sees : ∀ r ∈ F.legs z, ∀ l, F.graph.Sees (Sum.inr r) l → l ∉ F.legs z
  mem_or_sees : ∀ l, l ∈ F.legs z ∨ ∃ r ∈ F.legs z, F.graph.Sees (Sum.inr r) l

/-- The number of half-edges of a graph. -/
theorem card_halfEdge (V L : Type*) [Fintype V] [Fintype L] :
    Fintype.card (HalfEdge V L) = Fintype.card V * 3 + Fintype.card L := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-! ### Turning the half-edges at a vertex -/

/-- Turning the half-edges at the vertices of a list carries readings to readings. -/
theorem isReadingMap_turnPerm (F : TangleDiagram S) (lst : List F.V) :
    IsReadingMap F.graph (F.turn lst).graph (F.turnPerm lst) id where
  pair y := (Diagram.map_pair_apply (F.turnPerm lst) F.graph y).symm
  inl u := ⟨u, Fin.ofNat 3 (lst.count u), fun i => F.turnPerm_inl lst u i⟩
  inr l := F.turnPerm_inr lst l

/-- Turning the half-edges at the vertices of a list neither creates nor removes cycles. -/
theorem hasCycle_turn_iff (F : TangleDiagram S) (lst : List F.V) :
    (F.turn lst).graph.HasCycle ↔ F.graph.HasCycle := by
  induction lst with
  | nil =>
    have h : F.turnPerm [] = 1 := rfl
    change (F.graph.conj (F.turnPerm [])).HasCycle ↔ _
    rw [h, Diagram.conj_one]
  | cons v l ih =>
    rw [turn_cons]
    exact (hasCycle_conj_swap_slots_iff _ v 0 1).trans
      ((hasCycle_conj_swap_slots_iff _ v 1 2).trans ih)

/-- Turning does not change the legs met from a leg. -/
theorem sees_turn_inr_iff (F : TangleDiagram S) (lst : List F.V) (r l : F.L) :
    (F.turn lst).graph.Sees (Sum.inr r) l ↔ F.graph.Sees (Sum.inr r) l := by
  have h := (F.isReadingMap_turnPerm lst).sees_iff (Sum.inr r) l
  rw [F.turnPerm_inr] at h
  exact h.trans ⟨fun ⟨l', hl', hs⟩ => hl' ▸ hs, fun hs => ⟨l, rfl, hs⟩⟩

/-- Turning does not change the word read from a leg. -/
theorem word_turn_inr (F : TangleDiagram S) (hF : ¬ F.graph.HasCycle) (lst : List F.V)
    (R : Type*) [CommRing R] {X : Type*} (c : F.L → X) (r : F.L) :
    (F.turn lst).graph.word R c (Sum.inr r) = F.graph.word R c (Sum.inr r) := by
  have h := (F.isReadingMap_turnPerm lst).word ((F.hasCycle_turn_iff lst).not.mpr hF) R c
    (Sum.inr r)
  rw [F.turnPerm_inr] at h
  exact h

/-- Turning the half-edges at the vertices of a list keeps a rooted forest a rooted forest. -/
theorem IsRootedForest.turn {F : TangleDiagram S} {z : S} (hF : F.IsRootedForest z)
    (lst : List F.V) : (F.turn lst).IsRootedForest z where
  acyclic := (F.hasCycle_turn_iff lst).not.mpr hF.acyclic
  notMem_of_sees r hr l hs := hF.notMem_of_sees r hr l ((F.sees_turn_inr_iff lst r l).mp hs)
  mem_or_sees l := (hF.mem_or_sees l).imp id fun ⟨r, hr, hs⟩ =>
    ⟨r, hr, (F.sees_turn_inr_iff lst r l).mpr hs⟩

/-- The half-edges at a vertex can be turned so that the edge of a leg ends in slot `0`. -/
theorem exists_turn_pair_eq (F : TangleDiagram S) {r : F.L} {v : F.V} {i : Fin 3}
    (hp : F.graph.pair (Sum.inr r) = Sum.inl (v, i)) :
    ∃ lst : List F.V, (F.turn lst).graph.pair (Sum.inr r) = Sum.inl (v, 0) := by
  refine ⟨List.replicate (-i).val v, ?_⟩
  have h := Diagram.map_pair_apply (F.turnPerm (List.replicate (-i).val v)) F.graph (Sum.inr r)
  rw [F.turnPerm_inr, hp, F.turnPerm_inl, List.count_replicate_self, Fin.ofNat_val_eq_self,
    add_neg_cancel] at h
  exact h

/-! ### Exchanging two roots -/

/-- Renaming the legs by a permutation that preserves the set of legs at `z` keeps a rooted forest
at `z` a rooted forest. -/
theorem IsRootedForest.permLegs {F : TangleDiagram S} {z : S} (hF : F.IsRootedForest z)
    (σ : Equiv.Perm F.L) (hσ : ∀ l, σ l ∈ F.legs z ↔ l ∈ F.legs z) :
    (F.permLegs σ).IsRootedForest z := by
  have hmem : ∀ l : F.L, l ∈ (F.legs z).map σ ↔ l ∈ F.legs z := by
    intro l
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (hσ a).mpr ha
    · intro h
      refine List.mem_map.mpr ⟨σ.symm l, (hσ _).mp ?_, σ.apply_symm_apply l⟩
      rwa [σ.apply_symm_apply]
  exact
    { acyclic := hF.acyclic
      notMem_of_sees := fun r hr l hs hl =>
        hF.notMem_of_sees r ((hmem r).mp hr) l hs ((hmem l).mp hl)
      mem_or_sees := fun l => (hF.mem_or_sees l).imp (hmem l).mpr fun ⟨r, hr, hs⟩ =>
        ⟨r, (hmem r).mpr hr, hs⟩ }

/-! ### Removing the vertex next to a root -/

section Unfuse

variable (F : TangleDiagram S) {r : F.L} {v : F.V}
  (hpv : F.graph.pair (Sum.inr r) = Sum.inl (v, 0))

/-- The legs at a site after the vertex next to the leg `r` has been removed: the legs that were at
the site and, when `r` was one of them, the new leg `none`. -/
theorem mem_unfuse_legs {t : S} {l' : Option F.L} :
    l' ∈ (F.unfuse r v hpv).legs t ↔
      (∃ l ∈ F.legs t, l' = some l) ∨ (l' = none ∧ r ∈ F.legs t) := by
  change l' ∈ (F.legs t).flatMap (F.unfuseLegs r) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hl'⟩
    rcases (mem_unfuseLegs F).mp hl' with rfl | ⟨rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨rfl, ha⟩
  · rintro (⟨l, hl, rfl⟩ | ⟨rfl, hr⟩)
    · exact ⟨l, hl, (mem_unfuseLegs F).mpr (Or.inl rfl)⟩
    · exact ⟨r, hr, (mem_unfuseLegs F).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Removing the vertex next to a leg `p` leaves every leg of a list that does not contain `p` in
its place. -/
theorem flatMap_unfuseLegs_of_notMem {p : F.L} {m : List F.L} (h : p ∉ m) :
    m.flatMap (F.unfuseLegs p) = m.map some := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    have ha : a ≠ p := fun e => h (e ▸ List.mem_cons_self)
    rw [List.flatMap_cons, List.map_cons, ih fun hm => h (List.mem_cons_of_mem _ hm)]
    unfold unfuseLegs
    rw [if_neg ha]
    rfl

/-- The legs at the site of `r` after the vertex next to the first leg `r` has been removed. -/
theorem unfuse_legs_of_eq_cons {z : S} {rest : List F.L} (hlegs : F.legs z = r :: rest) :
    (F.unfuse r v hpv).legs z = some r :: none :: rest.map some := by
  have hr : r ∉ rest := by
    have h := F.legs_nodup z
    rw [hlegs, List.nodup_cons] at h
    exact h.1
  change (F.legs z).flatMap (F.unfuseLegs r) = _
  rw [hlegs, List.flatMap_cons, F.flatMap_unfuseLegs_of_notMem hr]
  unfold unfuseLegs
  rw [if_pos rfl]
  rfl

variable {F}

/-- As a half-edge of the old graph, the new leg `some r` is slot `2` of the removed vertex `v`. -/
theorem unfuseEmb_inr_some_self :
    unfuseEmb v r (Sum.inr (some r) : HalfEdge {u : F.V // u ≠ v} (Option F.L))
      = Sum.inl (v, 2) := by
  simp [unfuseEmb]

/-- As a half-edge of the old graph, the leg `some x` of a leg `x` other than `r` is the leg `x`. -/
theorem unfuseEmb_inr_some_of_ne {x : F.L} (hx : x ≠ r) :
    unfuseEmb v r (Sum.inr (some x) : HalfEdge {u : F.V // u ≠ v} (Option F.L))
      = Sum.inr x := by
  simp [unfuseEmb, hx]

include hpv in
/-- In a graph without cycles, the leg `r` is not met by the reading through slot `1` of the vertex
at the end of its edge. -/
theorem not_sees_slot_one (hF : ¬ F.graph.HasCycle) : ¬ F.graph.Sees (Sum.inl (v, 1)) r :=
  not_sees_of_pair_eq hF hpv rfl (by simp)

include hpv in
/-- In a graph without cycles, the leg `r` is not met by the reading through slot `2` of the vertex
at the end of its edge. -/
theorem not_sees_slot_two (hF : ¬ F.graph.HasCycle) : ¬ F.graph.Sees (Sum.inl (v, 2)) r :=
  not_sees_of_pair_eq hF hpv rfl (by simp)

include hpv in
/-- The legs met by the reading from the leg `r` are those met through slots `1` and `2` of the
vertex at the end of its edge. -/
theorem sees_root_iff (l : F.L) :
    F.graph.Sees (Sum.inr r) l ↔
      F.graph.Sees (Sum.inl (v, 1)) l ∨ F.graph.Sees (Sum.inl (v, 2)) l :=
  sees_iff_of_pair_eq_inl hpv

/-- Removing the vertex next to a root of a rooted forest gives a rooted forest: the tree of the
root is cut into two trees, whose roots are the two legs that replace the root. -/
theorem IsRootedForest.unfuse {z : S} (hF : F.IsRootedForest z) (hr : r ∈ F.legs z) :
    (F.unfuse r v hpv).IsRootedForest z := by
  have h1 := not_sees_slot_one hpv hF.acyclic
  have h2 := not_sees_slot_two hpv hF.acyclic
  have hx : ∀ x ∈ F.legs z, ¬ F.graph.Sees (Sum.inr x) r := fun x hx hs =>
    hF.notMem_of_sees x hx r hs hr
  have hnot : ∀ l, l ∉ F.legs z → (some l : Option F.L) ∉ (F.unfuse r v hpv).legs z := by
    intro l hl h
    rcases (F.mem_unfuse_legs hpv).mp h with ⟨l₀, hl₀, e⟩ | ⟨e, -⟩
    · exact hl (Option.some_injective _ e ▸ hl₀)
    · exact Option.some_ne_none l e
  refine ⟨fun h => hF.acyclic (hasCycle_of_unfuse hpv h), ?_, ?_⟩
  · intro r' hr' l' hs
    rcases (F.mem_unfuse_legs hpv).mp hr' with ⟨x, hxz, rfl⟩ | ⟨rfl, -⟩
    · by_cases hxr : x = r
      · subst hxr
        have hs' := (sees_unfuse_iff hpv (Sum.inr (some x))
          (by rw [unfuseEmb_inr_some_self]; exact h2) l').mp hs
        obtain ⟨l, rfl, hl⟩ := hs'
        rw [unfuseEmb_inr_some_self] at hl
        exact hnot l (hF.notMem_of_sees x hr l ((sees_root_iff hpv l).mpr (Or.inr hl)))
      · have hs' := (sees_unfuse_iff hpv (Sum.inr (some x))
          (by rw [unfuseEmb_inr_some_of_ne hxr]; exact hx x hxz) l').mp hs
        obtain ⟨l, rfl, hl⟩ := hs'
        rw [unfuseEmb_inr_some_of_ne hxr] at hl
        exact hnot l (hF.notMem_of_sees x hxz l hl)
    · obtain ⟨l, rfl, hl⟩ := (sees_unfuse_iff hpv (Sum.inr none) h1 l').mp hs
      exact hnot l (hF.notMem_of_sees r hr l ((sees_root_iff hpv l).mpr (Or.inl hl)))
  · intro l'
    rcases l' with _ | l
    · exact Or.inl ((F.mem_unfuse_legs hpv).mpr (Or.inr ⟨rfl, hr⟩))
    · rcases hF.mem_or_sees l with hl | ⟨x, hxz, hs⟩
      · exact Or.inl ((F.mem_unfuse_legs hpv).mpr (Or.inl ⟨l, hl, rfl⟩))
      · refine Or.inr ?_
        by_cases hxr : x = r
        · subst hxr
          rcases (sees_root_iff hpv l).mp hs with hs | hs
          · exact ⟨none, (F.mem_unfuse_legs hpv).mpr (Or.inr ⟨rfl, hr⟩),
              (sees_unfuse_iff hpv (Sum.inr none) h1 (some l)).mpr ⟨l, rfl, hs⟩⟩
          · exact ⟨some x, (F.mem_unfuse_legs hpv).mpr (Or.inl ⟨x, hr, rfl⟩),
              (sees_unfuse_iff hpv (Sum.inr (some x))
                (by rw [unfuseEmb_inr_some_self]; exact h2) (some l)).mpr
                ⟨l, rfl, by rw [unfuseEmb_inr_some_self]; exact hs⟩⟩
        · exact ⟨some x, (F.mem_unfuse_legs hpv).mpr (Or.inl ⟨x, hxz, rfl⟩),
            (sees_unfuse_iff hpv (Sum.inr (some x))
              (by rw [unfuseEmb_inr_some_of_ne hxr]; exact hx x hxz) (some l)).mpr
              ⟨l, rfl, by rw [unfuseEmb_inr_some_of_ne hxr]; exact hs⟩⟩

end Unfuse

/-! ### Splitting off a strut -/

section Strut

variable (F : TangleDiagram S)

/-- The vertices and legs other than the two legs `r` and `l`. -/
def OffStrut (r l : F.L) (a : F.V ⊕ F.L) : Prop :=
  a ≠ Sum.inr r ∧ a ≠ Sum.inr l

instance (r l : F.L) : DecidablePred (F.OffStrut r l) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

variable {F} {r l : F.L}

/-- The complement of the two ends of an edge that joins two legs is a union of components. -/
theorem isPart_offStrut (hp : F.graph.pair (Sum.inr r) = Sum.inr l) :
    F.IsPart (F.OffStrut r l) := by
  have hp' : F.graph.pair (Sum.inr l) = Sum.inr r := (F.graph.pair_eq_iff.mp hp).symm
  have key : ∀ x : HalfEdge F.V F.L, ¬ F.OffStrut r l (vertexOf x) →
      ¬ F.OffStrut r l (vertexOf (F.graph.pair x)) := by
    intro x hx
    have h : vertexOf x = Sum.inr r ∨ vertexOf x = Sum.inr l := by
      by_contra hcon
      exact hx ⟨fun e => hcon (Or.inl e), fun e => hcon (Or.inr e)⟩
    rcases x with ⟨w, i⟩ | m
    · rcases h with h | h <;> exact absurd h Sum.inl_ne_inr
    · rcases h with h | h
      · obtain rfl : m = r := Sum.inr_injective h
        rw [hp]
        exact fun h' => h'.2 rfl
      · obtain rfl : m = l := Sum.inr_injective h
        rw [hp']
        exact fun h' => h'.1 rfl
  intro x
  constructor
  · intro h
    by_contra hx
    exact key x hx h
  · intro h
    by_contra hx
    have h' := key _ hx
    rw [F.graph.pair_pair] at h'
    exact h' h

variable (F) in
/-- The inclusion of a union of components carries readings to readings. -/
theorem isReadingMap_partIncl (P : F.V ⊕ F.L → Prop) [DecidablePred P] (hP : F.IsPart P) :
    IsReadingMap (F.restrict P hP).graph F.graph (F.partIncl P) Subtype.val where
  pair y := F.partIncl_restrictGraph_pair P hP y
  inl u := ⟨u.1, 0, fun i => by rw [add_zero]; rfl⟩
  inr _ := rfl

/-- Keeping the entries of a list that satisfy a predicate, as elements of the subtype, and then
forgetting the proofs gives the filtered list. -/
theorem _root_.List.map_val_filterMap_dite {α : Type*} (p : α → Prop) [DecidablePred p]
    (m : List α) :
    (m.filterMap fun a => if h : p a then some (⟨a, h⟩ : {a : α // p a}) else none).map
      Subtype.val = m.filter fun a => p a := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    by_cases h : p a
    · rw [List.filterMap_cons_some (dif_pos h), List.map_cons, ih,
        List.filter_cons_of_pos (by simpa using h)]
    · rw [List.filterMap_cons_none (dif_neg h), ih, List.filter_cons_of_neg (by simpa using h)]

variable (F) in
/-- The legs of a union of components at a site, as legs of the diagram. -/
theorem map_val_restrict_legs (P : F.V ⊕ F.L → Prop) [DecidablePred P] (hP : F.IsPart P)
    (t : S) :
    ((F.restrict P hP).legs t).map Subtype.val = (F.legs t).filter fun a => P (Sum.inr a) :=
  List.map_val_filterMap_dite _ _

variable (F) in
/-- A leg of a union of components lies at a site exactly when it does so as a leg of the
diagram. -/
theorem mem_restrict_legs (P : F.V ⊕ F.L → Prop) [DecidablePred P] (hP : F.IsPart P) {t : S}
    {x : {a : F.L // P (Sum.inr a)}} : x ∈ (F.restrict P hP).legs t ↔ x.1 ∈ F.legs t := by
  constructor
  · intro h
    have h' : x.1 ∈ ((F.restrict P hP).legs t).map Subtype.val := List.mem_map.mpr ⟨x, h, rfl⟩
    rw [F.map_val_restrict_legs P hP t] at h'
    exact (List.mem_filter.mp h').1
  · intro h
    exact List.mem_filterMap.mpr ⟨x.1, h, dif_pos x.2⟩

/-- Without the strut at one of its roots, a rooted forest is a rooted forest. -/
theorem IsRootedForest.restrict_offStrut {z : S} (hF : F.IsRootedForest z) (hr : r ∈ F.legs z)
    (hp : F.graph.pair (Sum.inr r) = Sum.inr l) :
    (F.restrict (F.OffStrut r l) (isPart_offStrut hp)).IsRootedForest z := by
  have hmap := F.isReadingMap_partIncl (F.OffStrut r l) (isPart_offStrut hp)
  have hlz : l ∉ F.legs z := hF.notMem_of_sees r hr l (sees_of_pair_eq_inr hp)
  refine ⟨fun h => hF.acyclic (hmap.hasCycle h), ?_, ?_⟩
  · intro r' hr' l' hs hl'
    have hs' : F.graph.Sees (Sum.inr r'.1) l'.1 :=
      (hmap.sees_iff (Sum.inr r') l'.1).mpr ⟨l', rfl, hs⟩
    exact hF.notMem_of_sees r'.1 ((F.mem_restrict_legs _ _).mp hr') l'.1 hs'
      ((F.mem_restrict_legs _ _).mp hl')
  · intro l'
    rcases hF.mem_or_sees l'.1 with h | ⟨x, hx, hs⟩
    · exact Or.inl ((F.mem_restrict_legs _ _).mpr h)
    · refine Or.inr ?_
      by_cases hxr : x = r
      · subst hxr
        have e : l'.1 = l := (sees_iff_of_pair_eq_inr hp).mp hs
        exact absurd (congrArg Sum.inr e) l'.2.2
      · have hxl : x ≠ l := fun e => hlz (e ▸ hx)
        have hx' : F.OffStrut r l (Sum.inr x) :=
          ⟨fun e => hxr (Sum.inr_injective e), fun e => hxl (Sum.inr_injective e)⟩
        obtain ⟨l'', hl'', hs''⟩ := (hmap.sees_iff (Sum.inr ⟨x, hx'⟩) l'.1).mp hs
        obtain rfl : l'' = l' := Subtype.ext hl''
        exact ⟨⟨x, hx'⟩, (F.mem_restrict_legs _ _).mpr hx, hs''⟩

variable (F) in
/-- The trivalent vertices of a diagram are those of the diagram without two of its legs. -/
def offStrutVertexEquiv (r l : F.L) : Empty ⊕ {v : F.V // F.OffStrut r l (Sum.inl v)} ≃ F.V where
  toFun := Sum.elim Empty.elim Subtype.val
  invFun v := Sum.inr ⟨v, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  left_inv x := by
    rcases x with e | v
    · exact e.elim
    · rfl
  right_inv _ := rfl

variable (F) in
/-- The legs of a diagram are two legs `r ≠ l`, taken as the two ends of a strut, and the legs
of the diagram without them. -/
def offStrutLegEquiv (r l : F.L) (hrl : r ≠ l) :
    (Fin 1 ⊕ Fin 1) ⊕ {a : F.L // F.OffStrut r l (Sum.inr a)} ≃ F.L where
  toFun
    | Sum.inl (Sum.inl _) => r
    | Sum.inl (Sum.inr _) => l
    | Sum.inr x => x.1
  invFun a :=
    if h1 : a = r then Sum.inl (Sum.inl 0)
    else if h2 : a = l then Sum.inl (Sum.inr 0)
    else Sum.inr ⟨a, fun e => h1 (Sum.inr_injective e), fun e => h2 (Sum.inr_injective e)⟩
  left_inv x := by
    rcases x with (i | i) | x
    · simp [Subsingleton.elim i 0]
    · simp [Ne.symm hrl, Subsingleton.elim i 0]
    · have h1 : x.1 ≠ r := fun e => x.2.1 (congrArg Sum.inr e)
      have h2 : x.1 ≠ l := fun e => x.2.2 (congrArg Sum.inr e)
      simp [h1, h2]
  right_inv a := by
    by_cases h1 : a = r
    · simp [h1]
    · by_cases h2 : a = l
      · subst h2
        simp [h1]
      · simp [h1, h2]

variable [DecidableEq S]

/-- A diagram whose first leg `r` at the site `z` is joined by an edge to a leg `l` at a plain
colour `s` is the strut from `z` to `s` followed by the rest of the diagram. -/
theorem iso_stack_struts_restrict {κ : S → SiteKind} {z s : S} (hzs : z ≠ s) {rest : List F.L}
    (hlegs : F.legs z = r :: rest) (hl : l ∈ F.legs s) (hs : κ s = SiteKind.asterisk)
    (hp : F.graph.pair (Sum.inr r) = Sum.inr l) :
    Iso κ ((struts z s hzs 1).stack (F.restrict (F.OffStrut r l) (isPart_offStrut hp))) F := by
  have hr : r ∈ F.legs z := hlegs ▸ List.mem_cons_self
  have hrl : r ≠ l := fun e => F.legs_disjoint z s hzs hr (e ▸ hl)
  have hp' : F.graph.pair (Sum.inr l) = Sum.inr r := (F.graph.pair_eq_iff.mp hp).symm
  have hnd := F.legs_nodup z
  rw [hlegs, List.nodup_cons] at hnd
  refine Iso.of_pair (F.offStrutVertexEquiv r l) (F.offStrutLegEquiv r l hrl) (fun x => ?_)
    (fun t => ?_)
  · obtain ⟨y, rfl⟩ := (sumEquiv _ _ _ _).surjective x
    rcases y with (⟨e, -⟩ | i | i) | b
    · exact e.elim
    · rw [stack_pair_inl]
      exact hp
    · rw [stack_pair_inl]
      exact hp'
    · rw [stack_pair_inr]
      have e : ∀ b' : HalfEdge {v : F.V // F.OffStrut r l (Sum.inl v)}
          {a : F.L // F.OffStrut r l (Sum.inr a)},
          halfEdgeEquiv (F.offStrutVertexEquiv r l) (F.offStrutLegEquiv r l hrl)
            (sumEquiv _ _ _ _ (Sum.inr b')) = F.partIncl (F.OffStrut r l) b' := by
        rintro (⟨w, j⟩ | m) <;> rfl
      exact (congrArg F.graph.pair (e b)).trans
        ((F.partIncl_restrictGraph_pair _ (isPart_offStrut hp) b).symm.trans (e _).symm)
  · have h1 : ∀ (A : List (Fin 1 ⊕ Fin 1)) (B : List {a : F.L // F.OffStrut r l (Sum.inr a)}),
        (A.map Sum.inl ++ B.map Sum.inr).map (F.offStrutLegEquiv r l hrl)
          = A.map (fun x => F.offStrutLegEquiv r l hrl (Sum.inl x)) ++ B.map Subtype.val := by
      intro A B
      rw [List.map_append, List.map_map, List.map_map]
      rfl
    have hmap : (((struts z s hzs 1).stack
        (F.restrict (F.OffStrut r l) (isPart_offStrut hp))).legs t).map
          (F.offStrutLegEquiv r l hrl)
        = ((struts z s hzs 1).legs t).map (fun x => F.offStrutLegEquiv r l hrl (Sum.inl x))
          ++ (F.legs t).filter fun a => F.OffStrut r l (Sum.inr a) :=
      (h1 _ _).trans (congrArg _
        (F.map_val_restrict_legs (F.OffStrut r l) (isPart_offStrut hp) t))
    suffices key : (κ t).SameLegs (F.legs t)
        (((struts z s hzs 1).legs t).map (fun x => F.offStrutLegEquiv r l hrl (Sum.inl x))
          ++ (F.legs t).filter fun a => F.OffStrut r l (Sum.inr a)) from
      (congrArg ((κ t).SameLegs (F.legs t)) hmap).mpr key
    by_cases htz : t = z
    · subst htz
      refine SiteKind.SameLegs.of_eq _ ?_
      rw [struts_legs_left, hlegs]
      have hfil : (r :: rest).filter (fun a => F.OffStrut r l (Sum.inr a)) = rest := by
        rw [List.filter_cons_of_neg (by simpa using fun h : F.OffStrut r l (Sum.inr r) => h.1 rfl)]
        refine List.filter_eq_self.mpr fun a ha => ?_
        have h1 : a ≠ r := fun e => hnd.1 (e ▸ ha)
        have h2 : a ≠ l := fun e =>
          F.legs_disjoint t s hzs (hlegs ▸ List.mem_cons_of_mem _ ha) (e ▸ hl)
        exact decide_eq_true (⟨fun e => h1 (Sum.inr_injective e),
          fun e => h2 (Sum.inr_injective e)⟩ : F.OffStrut r l (Sum.inr a))
      rw [hfil]
      rfl
    · by_cases hts : t = s
      · subst hts
        have hfil : (F.legs t).filter (fun a => F.OffStrut r l (Sum.inr a))
            = (F.legs t).erase l := by
          rw [(F.legs_nodup t).erase_eq_filter]
          refine List.filter_congr fun a ha => ?_
          have h1 : a ≠ r := fun e => F.legs_disjoint t z htz ha (e ▸ hr)
          by_cases h2 : a = l
          · subst h2
            rw [decide_eq_false fun h : F.OffStrut r a (Sum.inr a) => h.2 rfl]
            simp
          · have h3 : F.OffStrut r l (Sum.inr a) :=
              ⟨fun e => h1 (Sum.inr_injective e), fun e => h2 (Sum.inr_injective e)⟩
            rw [decide_eq_true h3]
            simp [h2]
        rw [struts_legs_right, hfil]
        have hgoal : (F.legs t).Perm (l :: (F.legs t).erase l) := List.perm_cons_erase hl
        rw [hs]
        exact hgoal
      · refine SiteKind.SameLegs.of_eq _ ?_
        rw [struts_legs_of_ne z s hzs 1 htz hts]
        refine (List.filter_eq_self.mpr fun a ha => ?_).symm
        have h1 : a ≠ r := fun e => F.legs_disjoint t z htz ha (e ▸ hr)
        have h2 : a ≠ l := fun e => F.legs_disjoint t s hts ha (e ▸ hl)
        exact decide_eq_true (⟨fun e => h1 (Sum.inr_injective e),
          fun e => h2 (Sum.inr_injective e)⟩ : F.OffStrut r l (Sum.inr a))

end Strut

end TangleDiagram

/-! ### The class of a rooted forest -/

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] {ι : Type*}

/-- For two entries `p` and `q` of a list, the transposition of `p` and `q` sends an element into
the list exactly when the element is in the list. -/
theorem _root_.List.swap_mem_iff {α : Type*} [DecidableEq α] {m : List α} {p q : α}
    (hp : p ∈ m) (hq : q ∈ m) (a : α) : Equiv.swap p q a ∈ m ↔ a ∈ m := by
  by_cases h1 : a = p
  · subst h1
    rw [Equiv.swap_apply_left]
    exact ⟨fun _ => hp, fun _ => hq⟩
  · by_cases h2 : a = q
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun _ => hq, fun _ => hp⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The class of a rooted forest at a strand, by induction on the number of half-edges. -/
theorem of_eq_prod_strutLie_aux (c : ι → S) {z : S} (hz : κ z = SiteKind.interval)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hzc : ∀ i, z ≠ c i) :
    ∀ (n : ℕ) (F : TangleDiagram S), Fintype.card (HalfEdge F.V F.L) = n →
      F.IsRootedForest z → ∀ col : F.L → ι, (∀ l, l ∉ F.legs z → l ∈ F.legs (c (col l))) →
        of k κ F = ((F.legs z).map fun r =>
          strutLie k κ c z hzc (F.graph.word k col (Sum.inr r))).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- the first root is joined to slot `0` of a trivalent vertex
    have step0 : ∀ (F : TangleDiagram S), Fintype.card (HalfEdge F.V F.L) = n →
        F.IsRootedForest z → ∀ col : F.L → ι, (∀ l, l ∉ F.legs z → l ∈ F.legs (c (col l))) →
        ∀ (r : F.L) (rest : List F.L), F.legs z = r :: rest → ∀ v : F.V,
        F.graph.pair (Sum.inr r) = Sum.inl (v, 0) →
        of k κ F = ((F.legs z).map fun r =>
          strutLie k κ c z hzc (F.graph.word k col (Sum.inr r))).prod := by
      intro F hn hF col hcol r rest hlegs v hpv
      have hr : r ∈ F.legs z := hlegs ▸ List.mem_cons_self
      have hnd := F.legs_nodup z
      rw [hlegs, List.nodup_cons] at hnd
      have hF' := hF.unfuse hpv hr
      have hlegs' := F.unfuse_legs_of_eq_cons hpv hlegs
      have hsome : (some r : Option F.L) ∈ (F.unfuse r v hpv).legs z :=
        (F.mem_unfuse_legs hpv).mpr (Or.inl ⟨r, hr, rfl⟩)
      have hnone : (none : Option F.L) ∈ (F.unfuse r v hpv).legs z :=
        (F.mem_unfuse_legs hpv).mpr (Or.inr ⟨rfl, hr⟩)
      have hcard : Fintype.card (HalfEdge {u : F.V // u ≠ v} (Option F.L)) < n := by
        have h1 : Fintype.card {u : F.V // u ≠ v} = Fintype.card F.V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have h2 : 0 < Fintype.card F.V := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [card_halfEdge] at hn ⊢
        rw [h1, Fintype.card_option]
        omega
      set col' : Option F.L → ι := fun o => o.elim (col r) col with hcol'_def
      have hcol' : ∀ l', l' ∉ (F.unfuse r v hpv).legs z →
          l' ∈ (F.unfuse r v hpv).legs (c (col' l')) := by
        rintro (_ | l) hl'
        · exact absurd hnone hl'
        · have hl : l ∉ F.legs z := fun h =>
            hl' ((F.mem_unfuse_legs hpv).mpr (Or.inl ⟨l, h, rfl⟩))
          exact (F.mem_unfuse_legs hpv).mpr (Or.inl ⟨l, hcol l hl, rfl⟩)
      have h1 := ih _ hcard (F.unfuse r v hpv) rfl hF' col' hcol'
      have hσ := List.swap_mem_iff hsome hnone
      have hF'' := hF'.permLegs (Equiv.swap (some r) none) hσ
      have hlegs'' : ((F.unfuse r v hpv).permLegs (Equiv.swap (some r) none)).legs z
          = none :: some r :: rest.map some := by
        change ((F.unfuse r v hpv).legs z).map (Equiv.swap (some r) none) = _
        rw [hlegs', List.map_cons, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right,
          List.map_map]
        congr 2
        refine List.map_congr_left fun x hx => ?_
        exact Equiv.swap_apply_of_ne_of_ne
          (fun e => hnd.1 (Option.some_injective _ e ▸ hx)) (Option.some_ne_none x)
      have hcol'' : ∀ l', l' ∉ ((F.unfuse r v hpv).permLegs (Equiv.swap (some r) none)).legs z →
          l' ∈ ((F.unfuse r v hpv).permLegs (Equiv.swap (some r) none)).legs (c (col' l')) := by
        intro l' hl'
        have hl'z : l' ∉ (F.unfuse r v hpv).legs z := fun h =>
          hl' (List.mem_map.mpr ⟨Equiv.swap (some r) none l', (hσ l').mpr h,
            Equiv.swap_apply_self _ _ _⟩)
        refine List.mem_map.mpr ⟨l', hcol' l' hl'z, ?_⟩
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hl'z (e ▸ hsome)) (fun e => hl'z (e ▸ hnone))
      have h2 := ih _ hcard ((F.unfuse r v hpv).permLegs (Equiv.swap (some r) none)) rfl hF''
        col' hcol''
      have hstu : of k κ F = of k κ (F.unfuse r v hpv)
          - of k κ ((F.unfuse r v hpv).permLegs (Equiv.swap (some r) none)) := by
        rw [← of_stu (F.unfuse r v hpv) (Option.some_ne_none r) (Or.inl hz) (l₁ := [])
          (l₂ := rest.map some) hlegs']
        exact of_iso (unfuse_fuse_iso hpv)
      have hw1 : (F.unfuse r v hpv).graph.word k col' (Sum.inr none)
          = F.graph.word k col (Sum.inl (v, 1)) :=
        word_unfuse hpv hF.acyclic k col col' (fun _ => rfl) (Sum.inr none)
          (not_sees_slot_one hpv hF.acyclic)
      have hw2 : (F.unfuse r v hpv).graph.word k col' (Sum.inr (some r))
          = F.graph.word k col (Sum.inl (v, 2)) := by
        have h := word_unfuse hpv hF.acyclic k col col' (fun _ => rfl) (Sum.inr (some r))
          (by rw [unfuseEmb_inr_some_self]; exact not_sees_slot_two hpv hF.acyclic)
        rwa [unfuseEmb_inr_some_self] at h
      have hwx : ∀ x ∈ rest, (F.unfuse r v hpv).graph.word k col' (Sum.inr (some x))
          = F.graph.word k col (Sum.inr x) := by
        intro x hx
        have hxr : x ≠ r := fun e => hnd.1 (e ▸ hx)
        have hxz : x ∈ F.legs z := hlegs ▸ List.mem_cons_of_mem _ hx
        have h := word_unfuse hpv hF.acyclic k col col' (fun _ => rfl) (Sum.inr (some x))
          (by rw [unfuseEmb_inr_some_of_ne hxr]; exact fun hs => hF.notMem_of_sees x hxz r hs hr)
        rwa [unfuseEmb_inr_some_of_ne hxr] at h
      have hwr : F.graph.word k col (Sum.inr r)
          = ⁅F.graph.word k col (Sum.inl (v, 2)), F.graph.word k col (Sum.inl (v, 1))⁆ :=
        word_of_pair_eq_inl hF.acyclic col hpv
      have hrest : (rest.map some).map (fun r' : Option F.L =>
            strutLie k κ c z hzc ((F.unfuse r v hpv).graph.word k col' (Sum.inr r')))
          = rest.map fun r' => strutLie k κ c z hzc (F.graph.word k col (Sum.inr r')) := by
        rw [List.map_map]
        exact List.map_congr_left fun x hx => congrArg _ (hwx x hx)
      have e1 : of k κ (F.unfuse r v hpv)
          = strutLie k κ c z hzc (F.graph.word k col (Sum.inl (v, 2)))
            * (strutLie k κ c z hzc (F.graph.word k col (Sum.inl (v, 1)))
              * (rest.map fun r' =>
                  strutLie k κ c z hzc (F.graph.word k col (Sum.inr r'))).prod) := by
        rw [hlegs'] at h1
        refine h1.trans ?_
        rw [← hrest, ← hw1, ← hw2]
        rfl
      have e2 : of k κ ((F.unfuse r v hpv).permLegs (Equiv.swap (some r) none))
          = strutLie k κ c z hzc (F.graph.word k col (Sum.inl (v, 1)))
            * (strutLie k κ c z hzc (F.graph.word k col (Sum.inl (v, 2)))
              * (rest.map fun r' =>
                  strutLie k κ c z hzc (F.graph.word k col (Sum.inr r'))).prod) := by
        rw [hlegs''] at h2
        refine h2.trans ?_
        rw [← hrest, ← hw1, ← hw2]
        rfl
      rw [hstu, e1, e2, hlegs, List.map_cons, List.prod_cons, hwr, strutLie_lie, sub_mul,
        mul_assoc, mul_assoc]
    intro F hn hF col hcol
    rcases hlegs : F.legs z with _ | ⟨r, rest⟩
    · -- no root: the diagram is empty
      have hL : IsEmpty F.L := ⟨fun l => by
        rcases hF.mem_or_sees l with h | ⟨r, hr, -⟩
        · rw [hlegs] at h
          exact List.not_mem_nil h
        · rw [hlegs] at hr
          exact List.not_mem_nil hr⟩
      have hV : IsEmpty F.V := ⟨fun v => by
        obtain ⟨l, -⟩ := F.linked_leg v
        exact hL.elim l⟩
      rw [List.map_nil, List.prod_nil, stack_one_def]
      exact of_iso (iso_empty_of_isEmpty F)
    · have hr : r ∈ F.legs z := hlegs ▸ List.mem_cons_self
      rcases hp : F.graph.pair (Sum.inr r) with ⟨v, i⟩ | l
      · -- the first root is joined to a trivalent vertex: turn it to slot `0`
        obtain ⟨lst, hlst⟩ := F.exists_turn_pair_eq hp
        have h0 := step0 (F.turn lst) hn (hF.turn lst) col hcol r rest hlegs v hlst
        rw [of_turn] at h0
        have e : (F.turn lst).legs z = r :: rest := hlegs
        refine h0.trans (congrArg List.prod ?_)
        refine (congrArg (List.map _) e).trans (List.map_congr_left fun r' _ => ?_)
        exact congrArg _ (F.word_turn_inr hF.acyclic lst k col r')
      · -- the first root is one end of a strut
        have hlz : l ∉ F.legs z := hF.notMem_of_sees r hr l (sees_of_pair_eq_inr hp)
        have hls : l ∈ F.legs (c (col l)) := hcol l hlz
        have hnd := F.legs_nodup z
        rw [hlegs, List.nodup_cons] at hnd
        have hmap := F.isReadingMap_partIncl (F.OffStrut r l) (isPart_offStrut hp)
        have hcard : Fintype.card (HalfEdge {u : F.V // F.OffStrut r l (Sum.inl u)}
            {a : F.L // F.OffStrut r l (Sum.inr a)}) < n := by
          have h1 : Fintype.card {u : F.V // F.OffStrut r l (Sum.inl u)} ≤ Fintype.card F.V :=
            Fintype.card_subtype_le _
          have h2 : Fintype.card {a : F.L // F.OffStrut r l (Sum.inr a)} < Fintype.card F.L :=
            Fintype.card_subtype_lt (x := r) fun h => h.1 rfl
          rw [card_halfEdge] at hn ⊢
          omega
        have hcol₁ : ∀ l' : {a : F.L // F.OffStrut r l (Sum.inr a)},
            l' ∉ (F.restrict (F.OffStrut r l) (isPart_offStrut hp)).legs z →
            l' ∈ (F.restrict (F.OffStrut r l) (isPart_offStrut hp)).legs
              (c ((col ∘ Subtype.val) l')) := fun l' hl' =>
          (F.mem_restrict_legs _ _).mpr
            (hcol l'.1 fun h => hl' ((F.mem_restrict_legs _ _).mpr h))
        have h1 := ih _ hcard (F.restrict (F.OffStrut r l) (isPart_offStrut hp)) rfl
          (hF.restrict_offStrut hr hp) (col ∘ Subtype.val) hcol₁
        have hiso := iso_stack_struts_restrict (κ := κ) (hzc (col l)) hlegs hls (hc (col l)) hp
        have hfil : (F.legs z).filter (fun a => F.OffStrut r l (Sum.inr a)) = rest := by
          rw [hlegs, List.filter_cons_of_neg
            (by simpa using fun h : F.OffStrut r l (Sum.inr r) => h.1 rfl)]
          refine List.filter_eq_self.mpr fun a ha => ?_
          have h1 : a ≠ r := fun e => hnd.1 (e ▸ ha)
          have h2 : a ≠ l := fun e => hlz (hlegs ▸ List.mem_cons_of_mem _ (e ▸ ha))
          exact decide_eq_true (⟨fun e => h1 (Sum.inr_injective e),
            fun e => h2 (Sum.inr_injective e)⟩ : F.OffStrut r l (Sum.inr a))
        have hrest : ((F.restrict (F.OffStrut r l) (isPart_offStrut hp)).legs z).map
            (fun r' => strutLie k κ c z hzc
              ((F.restrict (F.OffStrut r l) (isPart_offStrut hp)).graph.word k
                (col ∘ Subtype.val) (Sum.inr r')))
            = rest.map fun r' => strutLie k κ c z hzc (F.graph.word k col (Sum.inr r')) := by
          have e : rest
              = ((F.restrict (F.OffStrut r l) (isPart_offStrut hp)).legs z).map Subtype.val :=
            hfil.symm.trans
              (F.map_val_restrict_legs (F.OffStrut r l) (isPart_offStrut hp) z).symm
          rw [e]
          refine (List.map_congr_left fun x _ => ?_).trans (List.map_map ..).symm
          exact congrArg _ (hmap.word hF.acyclic k col (Sum.inr x)).symm
        rw [of_iso hiso, ← of_mul_of, h1, hrest, List.map_cons, List.prod_cons,
          word_of_pair_eq_inr F.graph col hp, strutLie_of]

/-- **The class of a rooted forest.** Let `F` be a rooted forest at the strand `z` whose other
legs carry plain colours, the leg `l` the colour `c (col l)`. In the stacking algebra the class
of `F` is the product, over the roots in their order along the strand, of the Lie words read
from the roots, evaluated at the struts from `z` to the colours with the commutator as
bracket. -/
theorem of_eq_prod_strutLie (c : ι → S) {z : S} (hz : κ z = SiteKind.interval)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hzc : ∀ i, z ≠ c i) (F : TangleDiagram S)
    (hF : F.IsRootedForest z) (col : F.L → ι)
    (hcol : ∀ l, l ∉ F.legs z → l ∈ F.legs (c (col l))) :
    of k κ F = ((F.legs z).map fun r =>
      strutLie k κ c z hzc (F.graph.word k col (Sum.inr r))).prod :=
  of_eq_prod_strutLie_aux c hz hc hzc _ F rfl hF col hcol

end TangleSpace

/-! ### A tree with one leg on a strand -/

namespace TangleDiagram

variable {S : Type}

/-- In a tree, the reading from a leg meets every other leg. -/
theorem IsTree.eq_or_sees {D : TangleDiagram S} (hD : D.IsTree) (l a : D.L) :
    a = l ∨ D.graph.Sees (Sum.inr l) a := by
  have ha : a ∈ D.graph.edgeLeaves (Sum.inr l) := by
    rw [edgeLeaves_eq_univ hD.1 hD.2 (Sum.inr l)]
    exact Finset.mem_univ a
  rcases Multiset.mem_add.mp ha with ha | ha
  · exact Or.inr (exists_walk_of_mem_leaves D.graph ha)
  · rw [card_halfEdge_eq_succ (Sum.inr l),
      leaves_succ_of_inr D.graph _ (D.graph.pair_pair (Sum.inr l)), Multiset.mem_singleton] at ha
    exact Or.inl ha

/-- A tree with one of its legs moved to a strand is a rooted forest at the strand. -/
theorem IsTree.isRootedForest_rootAt {D : TangleDiagram S} (hD : D.IsTree) (l : D.L) :
    (D.rootAt l).IsRootedForest none where
  acyclic := hD.2
  notMem_of_sees r hr a hs ha := by
    have hr' : r = l := List.mem_singleton.mp hr
    have ha' : a = l := List.mem_singleton.mp ha
    obtain ⟨z, hz, hz'⟩ := hs
    rw [hr'] at hz
    rw [ha'] at hz'
    exact hD.2 (HasCycle.of_reflTransGen_of_pair_eq D.graph hz hz')
  mem_or_sees a := (hD.eq_or_sees l a).imp (fun h => List.mem_singleton.mpr h)
    fun h => ⟨l, List.mem_singleton.mpr rfl, h⟩

end TangleDiagram

namespace Forest

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S]

/-- **A tree with a leg on a strand.** The class of a tree whose leg `l` has been moved to a
strand is the Lie word, in the colours of the other legs, read from `l`, evaluated at the struts
from the strand to the colours with the commutator as bracket. -/
theorem of_rootAt {D : TangleDiagram S} (hD : D.IsTree) (l : D.L) :
    TangleSpace.of k (strandRootKinds fun _ : S => SiteKind.asterisk) (D.rootAt l)
      = strutLie k S (D.graph.word k D.site (Sum.inr l)) := by
  have hcol : ∀ a : D.L, a ∉ [l] → a ∈ (D.legs (D.site a)).filter (· ≠ l) := fun a ha =>
    List.mem_filter.mpr ⟨Classical.choose_spec (D.legs_cover a), by simpa using ha⟩
  have h := TangleSpace.of_eq_prod_strutLie (k := k)
    (κ := strandRootKinds fun _ : S => SiteKind.asterisk) (some : S → Option S) (z := none) rfl
    (fun _ => rfl) (fun s => (Option.some_ne_none s).symm) (D.rootAt l)
    (hD.isRootedForest_rootAt l) D.site hcol
  exact h.trans (mul_one _)

end Forest

end Jacobi

end
