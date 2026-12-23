/-
Stacks of diagrams whose closures are given.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.Forest.SelfChords
import Canon.Lemmas.Jacobi.SlideApart
import Canon.Lemmas.Jacobi.Wheeling.Recolour
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# Stacks of two diagrams that have one circle in common

On circles, two diagrams that have legs in common at one circle only can be stacked without
regard to the points at which their circles are cut: a leg of the one diagram moves across the
block of legs of the other on the common circle, because by the Kirchhoff law the terms of this
move add up to the terms of moving the leg round whole circles, which are zero. Hence the closure
of the stack of two diagrams on strands that share one strand depends only on the two closures.

## Main results

* `Jacobi.TangleSpace.of_stack_iso_of_circles`: identified first factors give the same stack.
* `Jacobi.TangleSpace.closeStrands_mul_comm`: closing forgets the order of the factors.
* `Jacobi.TangleSpace.closeStrands_embedSites_mul_congr`: the closure of a stack depends only on
  the closure of a factor.
-/

noncomputable section

namespace Jacobi

open Function

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- Dropping one leg from lists in which it alone was moved gives the lists before the move. -/
theorem filterMap_movedLegs_singleton {L : Type} [DecidableEq L] (b c : Prop) [Decidable b]
    [Decidable c] (a : L) (l m : List L) :
    (movedLegs b c {a} l m).filterMap
        (fun x => if h : x ≠ a then some (⟨x, h⟩ : {x : L // x ≠ a}) else none) =
      l.filterMap (fun x => if h : x ≠ a then some (⟨x, h⟩ : {x : L // x ≠ a}) else none) := by
  have h2 : (if c then m.filter (fun x => x ∈ ({a} : Finset L)) else []).filterMap
      (fun x => if h : x ≠ a then some (⟨x, h⟩ : {x : L // x ≠ a}) else none) = [] := by
    split_ifs
    · simp [List.filterMap_eq_nil_iff]
    · rfl
  rw [movedLegs, List.filterMap_append, h2, List.append_nil, List.filterMap_filter]
  refine List.filterMap_congr fun x _ => ?_
  by_cases hx : x = a
  · subst hx
    simp
  · simp [hx]

/-- Merging a leg into another one forgets where it stood: the diagram in which the leg was moved
to another site gives the same diagram. -/
theorem recolour_singleton_fuse (F : TangleDiagram S) (c q : S) (a v : F.L) (hva : v ≠ a) :
    (F.recolour c q {a}).fuse v a hva = F.fuse v a hva :=
  mk_legs_congr _
    (funext fun s => filterMap_movedLegs_singleton (s = c) (s = q) a (F.legs s) (F.legs c)) ..

/-- Merging two legs after listing the legs of a site in their own order. -/
theorem fuse_setLegs_legs (D : TangleDiagram S) (s : S) {l : List D.L} (hl : D.legs s = l)
    (p q : D.L) (hpq : p ≠ q) : (D.setLegs s l).fuse p q hpq = D.fuse p q hpq := by
  subst hl
  refine mk_legs_congr _ (funext fun t => ?_) ..
  refine congrArg (List.filterMap fun x => if h : x ≠ q then some (⟨x, h⟩ : {x : D.L // x ≠ q})
    else none) ?_
  change Function.update D.legs s (D.reorder s (D.legs s)) t = D.legs t
  rw [reorder_of_perm D (List.Perm.refl _), Function.update_eq_self]

/-- The legs at the site to which one leg was moved. -/
theorem recolour_singleton_legs (F : TangleDiagram S) {c q : S} (hqc : q ≠ c) {a : F.L}
    (ha : a ∈ F.legs c) : (F.recolour c q {a}).legs q = F.legs q ++ [a] := by
  change movedLegs (q = c) (q = q) {a} (F.legs q) (F.legs c) = _
  have h1 : (F.legs c).filter (fun x => x ∈ ({a} : Finset F.L)) = [a] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (F.legs_nodup c) ha]
    rfl
  rw [movedLegs, if_pos rfl, h1]
  simp [hqc]

end TangleDiagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S]

/-- The terms of moving the last leg of a circle once round that circle add up to zero. -/
theorem sum_fuse_eq_zero_of_legs_eq {κ : S → SiteKind} (G : TangleDiagram S) {q : S}
    (hq : κ q = SiteKind.circle) (a : G.L) (l : List G.L) (hl : G.legs q = l ++ [a]) :
    (l.map fun v => if h : v ≠ a then of k κ (G.fuse v a h) else 0).sum = 0 := by
  have hp : ([] ++ a :: (l ++ [])).Perm (G.legs q) := by
    rw [hl, List.nil_append, List.append_nil]
    exact (List.perm_append_singleton a l).symm
  have hslide := of_setLegs_slide (k := k) (κ := κ) G (Or.inr hq) a l [] [] hp
  simp only [List.nil_append, List.append_nil] at hp hslide
  rw [of_iso (Iso.setLegs_rotate G hq hp), sub_self] at hslide
  refine Eq.trans ?_ (neg_eq_zero.mp hslide.symm)
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  unfold slideTerm
  split_ifs with hva
  · have hset : (G.setLegs q (l ++ [a])).fuse v a hva =
        G.fuseSetLegs q v a hva (l.filterMap (G.keepLeg a)) := by
      rw [setLegs_fuse G q (List.Perm.of_eq hl.symm)]
      congr 1
      simp [keepLeg_self]
    exact (congrArg (of k κ) (fuse_setLegs_legs G q hl v a hva).symm).trans
      (congrArg (of k κ) hset)
  · rfl

/-- The terms of merging a leg into all the legs of a circle that does not carry it add up to
zero: they are the terms of moving the leg once round that circle. -/
theorem sum_fuse_legs_eq_zero_of_circle {κ : S → SiteKind} (F : TangleDiagram S) {c q : S}
    (hq : κ q = SiteKind.circle) (hqc : q ≠ c) {a : F.L} (ha : a ∈ F.legs c) :
    ((F.legs q).map fun v => if h : v ≠ a then of k κ (F.fuse v a h) else 0).sum = 0 := by
  refine Eq.trans (congrArg List.sum (List.map_congr_left fun v _ => ?_))
    (sum_fuse_eq_zero_of_legs_eq (k := k) (F.recolour c q {a}) hq a (F.legs q)
      (recolour_singleton_legs F hqc ha))
  exact congrArg (fun φ : v ≠ a → TangleSpace k κ => if h : v ≠ a then φ h else 0)
    (funext fun h => (congrArg (of k κ) (recolour_singleton_fuse F c q a v h)).symm)

variable {κ : S → SiteKind}

/-- On circles, the terms of merging a leg `a` into the legs `r` that a union `P` of components,
not containing `a`, has on its circle add up to zero, if on every other circle the legs are all in
`P` or all outside: by the Kirchhoff law they are the terms of moving `a` round whole circles. -/
theorem sum_fuse_block_eq_zero (hκ : ∀ s, κ s = SiteKind.circle) (G : TangleDiagram S) {c : S}
    (a : G.L) (l₁ r : List G.L) (hGc : G.legs c = l₁ ++ r ++ [a]) (P : Set (G.V ⊕ G.L))
    (hP : ∀ x y, G.graph.Adj x y → x ∈ P → y ∈ P) (hr : ∀ v ∈ r, Sum.inr v ∈ P)
    (hl : ∀ v ∈ l₁, Sum.inr v ∉ P) (ha : Sum.inr a ∉ P)
    (hother : ∀ q, q ≠ c → (∀ v ∈ G.legs q, Sum.inr v ∈ P) ∨ ∀ v ∈ G.legs q, Sum.inr v ∉ P) :
    (r.map fun v => if h : v ≠ a then of k κ (G.fuse v a h) else 0).sum = 0 := by
  classical
  have haG : a ∈ G.legs c := by
    rw [hGc]
    exact List.mem_append_right _ (List.mem_singleton_self a)
  set g : G.L → TangleSpace k κ :=
    fun v => if h : v ≠ a then of k κ (G.fuse v a h) else 0 with hg
  have hK : ∑ v : G.L, (if Sum.inr v ∈ P then g v else 0) = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ a]
    have hga : g a = 0 := dif_neg (not_not.mpr rfl)
    rw [hga, ite_self, zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      (sum_fuse_eq_zero_of_notMem (k := k) (κ := κ) G a P hP ha)
    simp only [hg]
    rw [dif_pos v.2]
  choose site hsite using G.legs_cover
  have hsite' : ∀ v t, v ∈ G.legs t ↔ site v = t := fun v t =>
    ⟨fun hv => by_contra fun hne => G.legs_disjoint (site v) t hne (hsite v) hv,
      fun e => e ▸ hsite v⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image site)
    (g := site) (fun v _ => Finset.mem_image_of_mem site (Finset.mem_univ v))
    (fun v => if Sum.inr v ∈ P then g v else 0)
  rw [hK] at hfib
  have hinner : ∀ q ∈ Finset.univ.image site,
      (∑ v ∈ Finset.univ.filter (fun v => site v = q), if Sum.inr v ∈ P then g v else 0)
        = if q = c then (r.map g).sum else 0 := by
    intro q _
    have e1 : Finset.univ.filter (fun v => site v = q) = (G.legs q).toFinset := by
      ext v
      simp [hsite']
    rw [e1, List.sum_toFinset _ (G.legs_nodup q)]
    by_cases hq : q = c
    · subst hq
      rw [if_pos rfl, hGc, List.map_append, List.map_append, List.sum_append, List.sum_append]
      have z1 : (l₁.map fun v => if Sum.inr v ∈ P then g v else 0).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          exact if_neg (hl v hv)
      rw [z1, zero_add, List.map_singleton, List.sum_singleton, if_neg ha, add_zero]
      exact congrArg List.sum (List.map_congr_left fun v hv => if_pos (hr v hv))
    · rw [if_neg hq]
      rcases hother q hq with hall | hnone
      · rw [List.map_congr_left (g := g) fun v hv => if_pos (hall v hv)]
        exact sum_fuse_legs_eq_zero_of_circle G (hκ q) hq haG
      · exact List.sum_eq_zero fun x hx => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          exact if_neg (hnone v hv)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ c, if_pos] at hfib
  · exact hfib
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (hsite' a c).mp haG⟩

/-- On circles, a leg moves across the legs `r` of a union `P` of components that does not
contain it, if on every other circle the legs are all in `P` or all outside. -/
theorem of_setLegs_slide_of_circles (hκ : ∀ s, κ s = SiteKind.circle) (F : TangleDiagram S)
    {c : S} (a : F.L) (l₁ r : List F.L) (hperm : (l₁ ++ a :: r).Perm (F.legs c))
    (P : Set (F.V ⊕ F.L)) (hP : ∀ x y, F.graph.Adj x y → x ∈ P → y ∈ P)
    (hr : ∀ v ∈ r, Sum.inr v ∈ P) (hl : ∀ v ∈ l₁, Sum.inr v ∉ P) (ha : Sum.inr a ∉ P)
    (hother : ∀ q, q ≠ c → (∀ v ∈ F.legs q, Sum.inr v ∈ P) ∨ ∀ v ∈ F.legs q, Sum.inr v ∉ P) :
    of k κ (F.setLegs c (l₁ ++ a :: r)) = of k κ (F.setLegs c (l₁ ++ r ++ [a])) := by
  have hperm0 : (l₁ ++ a :: (r ++ [])).Perm (F.legs c) := by rwa [List.append_nil]
  have hslide := of_setLegs_slide (k := k) (κ := κ) F (Or.inr (hκ c)) a r [] l₁ hperm0
  rw [List.append_nil, List.append_nil] at hslide
  have hperm' : (l₁ ++ r ++ [a]).Perm (F.legs c) := by
    refine List.Perm.trans ?_ hperm
    rw [List.append_assoc]
    exact List.Perm.append_left l₁ (List.perm_append_singleton a r)
  have hzero := sum_fuse_block_eq_zero (k := k) hκ (F.setLegs c (l₁ ++ r ++ [a])) (c := c) a l₁ r
    (setLegs_legs_self F hperm') P hP hr hl ha
    (fun q hq => setLegs_legs_of_ne F (l₁ ++ r ++ [a]) hq ▸ hother q hq)
  refine sub_eq_zero.mp (hslide.trans ?_)
  refine neg_eq_zero.mpr (Eq.trans (congrArg List.sum (List.map_congr_left fun v _ => ?_)) hzero)
  exact congrArg (fun φ : v ≠ a → TangleSpace k κ => if h : v ≠ a then φ h else 0)
    (funext fun h => congrArg (of k κ) (by
      rw [setLegs_fuse F c hperm']
      congr 1
      simp [keepLeg_self]))

/-- **The cutting points of the first factor do not matter**: on circles, two diagrams that are
identified give, stacked with a diagram that meets them at one circle at most, the same class. -/
theorem of_stack_iso_of_circles (hκ : ∀ s, κ s = SiteKind.circle) (c : S)
    {D D' : TangleDiagram S} (E : TangleDiagram S)
    (hdisj : ∀ s, s ≠ c → D.legs s = [] ∨ E.legs s = []) (h : Iso κ D D') :
    of k κ (D'.stack E) = of k κ (D.stack E) := by
  obtain ⟨f, g, hg, hl⟩ := h
  have hrot : ∀ s, (D'.legs s).IsRotated ((D.legs s).map g) := fun s => by
    have h1 := hl s
    rw [hκ] at h1
    exact h1
  set ρ : List D.L := (D'.legs c).map g.symm with hρ
  have hρrot : ρ.IsRotated (D.legs c) := by
    have h1 := (hrot c).map g.symm
    simpa [hρ, List.map_map] using h1
  have hperm : ∀ l : List D.L, l.Perm (D.legs c) →
      (l.map Sum.inl ++ (E.legs c).map Sum.inr).Perm ((D.stack E).legs c) := fun l hl' =>
    List.Perm.append_right _ (hl'.map Sum.inl)
  let P : Set ((D.stack E).V ⊕ (D.stack E).L) :=
    Set.range (Sum.map Sum.inr Sum.inr : E.V ⊕ E.L → (D.V ⊕ E.V) ⊕ (D.L ⊕ E.L))
  have hmem : ∀ w : D.L ⊕ E.L,
      (Sum.inr w : (D.stack E).V ⊕ (D.stack E).L) ∈ P ↔ ∃ e, w = Sum.inr e := by
    intro w
    constructor
    · rintro ⟨x | x, hx⟩
      · exact absurd hx (by simp)
      · exact ⟨x, (Sum.inr_injective hx).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨Sum.inr e, rfl⟩
  have hP : ∀ x y, (D.stack E).graph.Adj x y → x ∈ P → y ∈ P := by
    intro x y hxy hx
    obtain ⟨z, rfl, rfl⟩ := hxy
    obtain ⟨w, rfl⟩ := (sumEquiv D.V E.V D.L E.L).surjective z
    rcases w with u | u
    · exfalso
      obtain ⟨e, he⟩ := hx
      rcases u with ⟨v, i⟩ | u <;> rcases e with e | e <;>
        simp [vertexOf] at he <;>
        first
        | exact Sum.inr_ne_inl (Sum.inl_injective he)
        | exact Sum.inr_ne_inl (Sum.inr_injective he)
    · refine ⟨vertexOf (E.graph.pair u), ?_⟩
      have h1 : (D.stack E).graph.pair (sumEquiv D.V E.V D.L E.L (Sum.inr u)) =
          sumEquiv D.V E.V D.L E.L (Sum.inr (E.graph.pair u)) := stack_pair_inr D E u
      rw [h1]
      rcases E.graph.pair u with ⟨v, i⟩ | v <;> rfl
  -- the first factor's list at the common circle may be rotated
  have key := eq_of_isRotated
    (fun l => of k κ ((D.stack E).setLegs c (l.map Sum.inl ++ (E.legs c).map Sum.inr)))
    (D.legs c) (fun x m hm => by
      have hp : (Sum.inl x :: (m.map Sum.inl ++ (E.legs c).map Sum.inr)).Perm
          ((D.stack E).legs c) := hperm (x :: m) hm
      have hp' : (m.map Sum.inl ++ (Sum.inl x : D.L ⊕ E.L) :: (E.legs c).map Sum.inr).Perm
          ((D.stack E).legs c) := List.perm_middle.trans hp
      have h1 := of_setLegs_slide_of_circles (k := k) hκ (D.stack E) (c := c) (Sum.inl x)
        (m.map Sum.inl) ((E.legs c).map Sum.inr) hp' P hP
        (fun v hv => by
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hv
          exact (hmem _).mpr ⟨e, rfl⟩)
        (fun v hv hvP => by
          obtain ⟨d, -, rfl⟩ := List.mem_map.mp hv
          obtain ⟨e, he⟩ := (hmem _).mp hvP
          exact Sum.inl_ne_inr he)
        (fun hvP => by
          obtain ⟨e, he⟩ := (hmem _).mp hvP
          exact Sum.inl_ne_inr he)
        (fun q hq => by
          rcases hdisj q hq with hD | hE
          · refine Or.inl fun v hv => ?_
            change v ∈ (D.legs q).map Sum.inl ++ (E.legs q).map Sum.inr at hv
            obtain ⟨e, -, rfl⟩ : ∃ e ∈ E.legs q, (Sum.inr e : D.L ⊕ E.L) = v := by
              rcases List.mem_append.mp hv with h | h
              · rw [hD] at h
                exact absurd h List.not_mem_nil
              · exact List.mem_map.mp h
            exact (hmem _).mpr ⟨e, rfl⟩
          · refine Or.inr fun v hv hvP => ?_
            change v ∈ (D.legs q).map Sum.inl ++ (E.legs q).map Sum.inr at hv
            obtain ⟨d, -, rfl⟩ : ∃ d ∈ D.legs q, (Sum.inl d : D.L ⊕ E.L) = v := by
              rcases List.mem_append.mp hv with h | h
              · exact List.mem_map.mp h
              · rw [hE] at h
                exact absurd h List.not_mem_nil
            obtain ⟨e, he⟩ := (hmem _).mp hvP
            exact Sum.inl_ne_inr he)
      have h2 := of_iso (k := k) (Iso.setLegs_rotate (κ := κ) (D.stack E) (hκ c) hp)
      have e1 : (m ++ [x]).map Sum.inl ++ (E.legs c).map Sum.inr =
          m.map Sum.inl ++ (Sum.inl x : D.L ⊕ E.L) :: (E.legs c).map Sum.inr := by simp
      exact (congrArg (fun l => of k κ ((D.stack E).setLegs c l)) e1).trans (h1.trans h2))
    (List.Perm.refl _) hρrot.symm
  refine Eq.trans ?_ (key.trans (congrArg (of k κ) (setLegs_self (D.stack E) c)))
  -- renaming and rotating away from the common circle
  have hρperm : (ρ.map Sum.inl ++ (E.legs c).map Sum.inr).Perm ((D.stack E).legs c) :=
    hperm ρ hρrot.perm
  refine (of_iso (iso_stack_left_of (D := D.setLegs c ρ) E f g hg fun t => ?_)).trans
    (congrArg (of k κ) (mk_legs_congr _ (funext fun t => ?_) ..))
  · rw [hκ]
    by_cases ht : t = c
    · subst ht
      refine Eq.subst (motive := fun l => List.IsRotated _ l) ?_ (List.IsRotated.refl _)
      have hm : ρ.map g = D'.legs t := by
        rw [hρ, List.map_map]
        simp
      exact congrArg (fun l => l.map Sum.inl ++ (E.legs t).map Sum.inr)
        (hm.symm.trans (congrArg (List.map g) (setLegs_legs_self D hρrot.perm).symm))
    · rw [setLegs_legs_of_ne D ρ ht]
      rcases hdisj t ht with hD | hE
      · have hD' : D'.legs t = [] := by
          have h1 := (hrot t).perm
          rw [hD, List.map_nil, List.perm_nil] at h1
          exact h1
        rw [hD', hD]
        exact List.IsRotated.refl _
      · rw [hE, List.map_nil, List.append_nil, List.append_nil]
        exact (hrot t).map _
  · by_cases ht : t = c
    · subst ht
      exact (congrArg (fun l => l.map Sum.inl ++ (E.legs t).map Sum.inr)
          (setLegs_legs_self D hρrot.perm)).trans
        (setLegs_legs_self (D.stack E) hρperm).symm
    · exact (congrArg (fun l => l.map Sum.inl ++ (E.legs t).map Sum.inr)
          (setLegs_legs_of_ne D ρ ht)).trans
        (setLegs_legs_of_ne (D.stack E) _ ht).symm

omit [DecidableEq S] in
/-- Stacks of diagrams in either order close to the same diagram: on every circle the two blocks
of legs may be exchanged. -/
theorem of_stack_comm_of_circles (hκ : ∀ s, κ s = SiteKind.circle) (D E : TangleDiagram S) :
    of k κ (D.stack E) = of k κ (E.stack D) := by
  refine (of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, sum_comm D.graph E.graph,
    fun t => ?_⟩).symm
  rw [hκ]
  change List.IsRotated ((E.legs t).map Sum.inl ++ (D.legs t).map Sum.inr)
    (((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map (Equiv.sumComm D.L E.L))
  rw [legs_sumComm]
  exact List.isRotated_append

end TangleSpace

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S T : Type}

/-- Closing all the strands. -/
theorem closeAll (S : Type) : ∀ s : S, (fun _ : S => SiteKind.circle) s = SiteKind.interval ∨
    ((fun _ : S => SiteKind.interval) s = SiteKind.interval ∧
      (fun _ : S => SiteKind.circle) s = SiteKind.circle) :=
  fun _ => Or.inr ⟨rfl, rfl⟩

/-- **Closing all the strands forgets the order of a product.** -/
theorem closeStrands_mul_comm (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    closeStrands k _ (fun _ => SiteKind.circle) (closeAll S) (x * y) =
      closeStrands k _ (fun _ => SiteKind.circle) (closeAll S) (y * x) := by
  induction x using induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [add_mul, mul_add, map_add, hx, hx']
  | hsmul r x hx => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx]
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [add_mul, mul_add, map_add, hy, hy']
    | hsmul r y hy => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hy]
    | hof E =>
      rw [of_mul_of_eq_of_stack, of_mul_of_eq_of_stack, closeStrands_of, closeStrands_of]
      exact of_stack_comm_of_circles (fun _ => rfl) D E

variable [DecidableEq S]

omit [DecidableEq S] in
/-- Diagrams identified on strands are identified on circles. -/
theorem iso_circles {D E : TangleDiagram S} (h : Iso (fun _ : S => SiteKind.interval) D E) :
    Iso (fun _ : S => SiteKind.circle) D E := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact ⟨f, g, hg, fun t => (hl t) ▸ List.IsRotated.refl _⟩

/-- The stack of the diagrams on some of the circles with a fixed diagram that meets them at one
circle at most. -/
def stackOnCircles {e : T → S} {r : S → Option T} (he : IsPartialInv e r) (c : T)
    (E : TangleDiagram S) (hE : ∀ t, t ≠ c → E.legs (e t) = []) :
    TangleSpace k (fun _ : T => SiteKind.circle) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.circle) :=
  lift (fun D => of k _ ((D.embedSites he).stack E))
    (fun D D' h => of_stack_iso_of_circles (fun _ => rfl) (e c) E
      (fun s hs => by
        cases hr : r s with
        | none => exact Or.inl (embedSites_legs_of_eq_none D he hr)
        | some t =>
          obtain rfl := (he t s).mp hr
          exact Or.inr (hE t fun h => hs (h ▸ rfl)))
      (h.embedSites he (κ := fun _ : S => SiteKind.circle) fun _ => rfl))
    (fun D v _ _ hij => of_stack_swapSlots_left (D.embedSites he) E v hij)
    (fun D _ _ hD hvw => of_stack_ihx_left (D.embedSites he) E hD hvw)
    (fun D t _ _ _ _ hpq _ hl => by
      have hfuse := of_stack_stu_left (k := k) (κ := fun _ : S => SiteKind.circle)
        (D.embedSites he) E hpq (t := e t) (Or.inr rfl)
        ((D.embedSites_legs_apply he t).trans hl)
      refine Eq.trans ?_ (hfuse.trans ?_)
      · exact of_iso (iso_circles (iso_stack_left E
          (iso_embedSites_fuse (fun _ : S => SiteKind.interval) D he hpq) fun _ h => by cases h))
      · exact congrArg (fun z => _ - z) (of_iso (iso_circles (iso_stack_left E
          (iso_embedSites_permLegs (fun _ : S => SiteKind.interval) D he _)
          fun _ h => by cases h))).symm)
    (fun _ t _ ht _ => SiteKind.noConfusion ht)

/-- The stack with a fixed diagram of the class of a diagram. -/
theorem stackOnCircles_of {e : T → S} {r : S → Option T} (he : IsPartialInv e r) (c : T)
    (E : TangleDiagram S) (hE : ∀ t, t ≠ c → E.legs (e t) = []) (D : TangleDiagram T) :
    stackOnCircles (k := k) he c E hE (of k _ D) = of k _ ((D.embedSites he).stack E) :=
  lift_of _ _ _ _ _ _ D

/-- **The closure of a stack with a diagram that shares one strand depends only on the closure of
the factor**, for a factor on some of the strands and another one that meets them at one strand
at most. -/
theorem closeStrands_embedSites_mul_congr {U : Type} [DecidableEq U] {e : T → S}
    {r : S → Option T} (he : IsPartialInv e r) {e' : U → S} {r' : S → Option U}
    (he' : IsPartialInv e' r') (c : T) (hmeet : ∀ t u, e t = e' u → t = c)
    {x x' : TangleSpace k (fun _ : T => SiteKind.interval)}
    (hx : closeStrands k _ (fun _ => SiteKind.circle) (closeAll T) x =
      closeStrands k _ (fun _ => SiteKind.circle) (closeAll T) x')
    (y : TangleSpace k (fun _ : U => SiteKind.interval)) :
    closeStrands k _ (fun _ => SiteKind.circle) (closeAll S)
        (embedSites k _ (fun _ => SiteKind.interval) he (fun _ => rfl) x *
          embedSites k _ (fun _ => SiteKind.interval) he' (fun _ => rfl) y) =
      closeStrands k _ (fun _ => SiteKind.circle) (closeAll S)
        (embedSites k _ (fun _ => SiteKind.interval) he (fun _ => rfl) x' *
          embedSites k _ (fun _ => SiteKind.interval) he' (fun _ => rfl) y) := by
  induction y using induction_on with
  | h0 => simp
  | hadd y y' hy hy' => simp only [map_add, mul_add, hy, hy']
  | hsmul a y hy => simp only [map_smul, mul_smul_comm, hy]
  | hof E =>
    have hE : ∀ t, t ≠ c → (E.embedSites he').legs (e t) = [] := fun t ht => by
      cases hr : r' (e t) with
      | none => exact embedSites_legs_of_eq_none E he' hr
      | some u => exact absurd (hmeet t u ((he' u (e t)).mp hr).symm) ht
    have key : ∀ z : TangleSpace k (fun _ : T => SiteKind.interval),
        closeStrands k _ (fun _ => SiteKind.circle) (closeAll S)
            (embedSites k _ (fun _ => SiteKind.interval) he (fun _ => rfl) z *
              embedSites k _ (fun _ => SiteKind.interval) he' (fun _ => rfl) (of k _ E)) =
          stackOnCircles he c (E.embedSites he') hE
            (closeStrands k _ (fun _ => SiteKind.circle) (closeAll T) z) := by
      intro z
      induction z using induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
      | hsmul a z hz => simp only [map_smul, smul_mul_assoc, hz]
      | hof D =>
        rw [embedSites_of, embedSites_of, of_mul_of_eq_of_stack, closeStrands_of, closeStrands_of]
        exact (stackOnCircles_of he c (E.embedSites he') hE D).symm
    exact ((key x).trans (congrArg _ hx)).trans (key x').symm

end TangleSpace

end Jacobi

end
