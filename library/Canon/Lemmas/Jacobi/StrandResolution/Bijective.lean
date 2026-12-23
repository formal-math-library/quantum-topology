/-
Chord diagrams on intervals and Jacobi diagrams on intervals give the same space.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.ChordDegree
import Canon.Lemmas.Jacobi.StrandResolution.IHX
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.TangleIso
import Mathlib.Data.List.FinRange

/-!
# Chord diagrams and Jacobi diagrams on intervals give the same space

A Jacobi diagram on finitely many oriented intervals has the class of chord diagrams on strands
obtained by resolving all its trivalent vertices by STU relations
(`Jacobi.StrandResolution.chordClass`).  This respects the identification of diagrams, AS, IHX
and STU, and undoes `FiniteTypeFoundations.chordsToJacobi`.  Hence the algebra of chord diagrams
on strands modulo the four-term relations is the space of Jacobi diagrams on intervals.

## Main results

* `Jacobi.StrandResolution.exists_leftInverse_chordsToJacobi`
* `Jacobi.StrandResolution.chordsToJacobi_bijective`
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord FiniteTypeFoundations

variable {X : Type} [Fintype X] [DecidableEq X]

/-- All legs of a diagram, site after site. -/
def allLegs (D : TangleDiagram X) : List D.L :=
  (Finset.univ : Finset X).toList.flatMap D.legs

omit [DecidableEq X] in
/-- Every leg is in the list of all legs. -/
theorem mem_allLegs (D : TangleDiagram X) (l : D.L) : l ∈ allLegs D := by
  obtain ⟨t, ht⟩ := D.legs_cover l
  exact List.mem_flatMap.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), ht⟩

omit [DecidableEq X] in
/-- Every leg is in the list of all legs once. -/
theorem nodup_allLegs (D : TangleDiagram X) : (allLegs D).Nodup :=
  List.nodup_flatMap.mpr ⟨fun t _ => D.legs_nodup t,
    (Finset.nodup_toList _).imp fun {a b} h => D.legs_disjoint a b h⟩

/-- The site of a leg. -/
def siteOf (D : TangleDiagram X) (l : D.L) : X :=
  (D.legs_cover l).choose

omit [Fintype X] [DecidableEq X] in
/-- A leg lies on its site. -/
theorem mem_legs_siteOf (D : TangleDiagram X) (l : D.L) : l ∈ D.legs (siteOf D l) :=
  (D.legs_cover l).choose_spec

omit [Fintype X] [DecidableEq X] in
/-- A leg has only one site. -/
theorem siteOf_eq {D : TangleDiagram X} {l : D.L} {x : X} (h : l ∈ D.legs x) : siteOf D l = x :=
  by_contra fun hne => D.legs_disjoint _ _ hne (mem_legs_siteOf D l) h

/-- The strands of the half-edges of a diagram: a leg is on its site, and a slot on the site of
some leg of its component. -/
def strandCol (D : TangleDiagram X) : HalfEdge D.V D.L → X :=
  Sum.elim (fun t => siteOf D (D.linked_leg t.1).choose) (siteOf D)

omit [Fintype X] [DecidableEq X] in
/-- A leg is on the strand of its site. -/
@[simp]
theorem strandCol_inr (D : TangleDiagram X) (l : D.L) : strandCol D (Sum.inr l) = siteOf D l :=
  rfl

omit [DecidableEq X] in
/-- A diagram with all its vertices and legs is a state. -/
theorem isState (D : TangleDiagram X) :
    D.graph.IsState Finset.univ ((allLegs D).map Sum.inr) := by
  refine ⟨(nodup_allLegs D).map Sum.inr_injective, fun s _ h => ?_, fun x _ => ?_⟩
  · obtain ⟨l, -, e⟩ := List.mem_map.mp h
    exact Sum.inr_ne_inl e
  · rcases D.graph.pair x with s | l
    · exact Or.inr ⟨s, Finset.mem_univ _, rfl⟩
    · exact Or.inl (List.mem_map_of_mem (mem_allLegs D l))

variable (k : Type*) [CommRing k]

/-- The combination of chord diagrams on strands obtained from a diagram on intervals by
resolving all its trivalent vertices by STU relations. -/
def chordClass (D : TangleDiagram X) : ChordAlgebra k X :=
  value D.graph k (strandCol D) Finset.univ ((allLegs D).map Sum.inr)

variable {k}

/-- Identified diagrams have the same class. -/
theorem chordClass_iso {κ : X → SiteKind} (hκ : ∀ x, κ x = SiteKind.interval)
    {D E : TangleDiagram X} (h : TangleDiagram.Iso κ D E) :
    chordClass k E = chordClass k D := by
  obtain ⟨f, g, hg, hl⟩ := h
  have hl' : ∀ x, E.legs x = (D.legs x).map g := fun x => by
    simpa [hκ x, SiteKind.SameLegs] using hl x
  have e : ((allLegs D).map Sum.inr).map (TangleDiagram.halfEdgeEquiv f g) =
      (allLegs E).map Sum.inr := by
    rw [List.map_map, allLegs, allLegs, funext hl', ← List.map_flatMap, List.map_map]
    rfl
  have key := value_map (k := k) (φ := TangleDiagram.halfEdgeEquiv f g) (f := f) (G' := E.graph)
    (fun _ => 1) (isState D) (TangleDiagram.halfEdgeEquiv f g).injective f.injective.injOn
    (TangleDiagram.Iso.pair_eq hg) (fun u _ i => rfl) (col := strandCol D) (col' := strandCol E)
    (fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
      change siteOf E (g l) = siteOf D l
      exact siteOf_eq (by rw [hl']; exact List.mem_map_of_mem (mem_legs_siteOf D l)))
  simp only [Equiv.Perm.sign_one, Finset.prod_const_one, Units.val_one, one_smul,
    Finset.image_univ_of_surjective f.surjective, e] at key
  exact key

/-- Reversing the cyclic order at a vertex changes the sign of the class. -/
theorem chordClass_swapSlots (D : TangleDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    chordClass k (D.swapSlots v i j) = -chordClass k D := by
  have key := value_map (k := k) (G' := (D.swapSlots v i j).graph)
    (φ := Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) (f := id)
    (fun u => if u = v then Equiv.swap i j else 1) (isState D)
    (Equiv.injective _) (Set.injOn_id _)
    (fun x => Diagram.map_pair_apply _ D.graph x)
    (fun u _ a => by
      change Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (u, a)) =
        Sum.inl (u, (if u = v then Equiv.swap i j else 1 : Equiv.Perm (Fin 3)) a)
      by_cases e : u = v
      · subst e
        rw [if_pos rfl]
        exact (Equiv.swap_apply_def _ _ _).trans (by
          rw [Equiv.swap_apply_def]; split_ifs <;> simp_all)
      · rw [if_neg e]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => e (Prod.ext_iff.mp (Sum.inl_injective h)).1)
          fun h => e (Prod.ext_iff.mp (Sum.inl_injective h)).1)
    (col := strandCol D) (col' := strandCol (D.swapSlots v i j)) (fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
      refine (congrArg (strandCol (D.swapSlots v i j))
        (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl)).trans ?_
      exact siteOf_eq (D := D.swapSlots v i j) (mem_legs_siteOf D l))
  have e : ((allLegs D).map Sum.inr).map
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) : Equiv.Perm (HalfEdge D.V D.L)) =
      (allLegs D).map Sum.inr := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hprod : (∏ u : D.V, Equiv.Perm.sign (if u = v then Equiv.swap i j else 1) : ℤˣ) = -1 := by
    rw [Finset.prod_eq_single v (fun u _ hu => by rw [if_neg hu, Equiv.Perm.sign_one])
      (fun h => absurd (Finset.mem_univ v) h), if_pos rfl, Equiv.Perm.sign_swap hij]
  rw [hprod, Units.val_neg, Units.val_one, neg_smul, one_smul] at key
  exact (congrArg₂ (value (D.swapSlots v i j).graph k (strandCol (D.swapSlots v i j)))
    (Finset.image_id (s := Finset.univ)).symm e.symm).trans key

/-- IHX. -/
theorem chordClass_ihx (D : TangleDiagram X) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    chordClass k D = chordClass k (D.ihxSwap v w 1 hD (by decide)) +
      chordClass k (D.ihxSwap v w 2 hD (by decide)) := by
  have same : ∀ (j : Fin 3) (hj : j ≠ 0), chordClass k (D.ihxSwap v w j hD hj) =
      value (D.graph.conj (Diagram.ihxExchange v w j)) k (strandCol D) Finset.univ
        ((allLegs D).map Sum.inr) := fun j hj => by
    refine value_congr _ k (isState (D.ihxSwap v w j hD hj)) fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
    exact siteOf_eq (D := D.ihxSwap v w j hD hj) (mem_legs_siteOf D l)
  rw [same, same, chordClass,
    value_ihx hD hvw _ _ _ (isState D) (Finset.mem_univ v) (Finset.mem_univ w)]

/-- STU: merging two neighbouring legs gives the difference of the two orders. -/
theorem chordClass_fuse (D : TangleDiagram X) {s : X} {m₁ m₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hm : D.legs s = m₁ ++ p :: q :: m₂) :
    chordClass k (D.fuse p q hpq) =
      chordClass k D - chordClass k (D.permLegs (Equiv.swap p q)) := by
  obtain ⟨S₁, S₂, hS⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ s))
  set l₁ := S₁.flatMap D.legs ++ m₁ with hl₁
  set l₂ := m₂ ++ S₂.flatMap D.legs with hl₂
  have hl : allLegs D = l₁ ++ p :: q :: l₂ := by
    rw [allLegs, hS, List.flatMap_append, List.flatMap_cons, hm, hl₁, hl₂]
    simp
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ nodup_allLegs D
  obtain ⟨hn₂, hd⟩ := (List.nodup_append'.mp hnd).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn₂
  obtain ⟨⟨-, hp₂⟩, hq₂, -⟩ := hn₂
  have hp₁ : p ∉ l₁ := fun h => hd h List.mem_cons_self
  have hq₁ : q ∉ l₁ := fun h => hd h (List.mem_cons_of_mem _ List.mem_cons_self)
  have sp : siteOf D p = s := siteOf_eq (by rw [hm]; simp)
  have sq : siteOf D q = s := siteOf_eq (by rw [hm]; simp)
  let G' : Diagram (Option D.V) {l : D.L // l ≠ q} := (D.fuse p q hpq).graph
  let φ : HalfEdge D.V D.L → HalfEdge (Option D.V) {l : D.L // l ≠ q} := fun x =>
    Diagram.fuseEquiv p q hpq (Sum.inl x)
  have hφ : Function.Injective φ := (Diagram.fuseEquiv p q hpq).injective.comp Sum.inl_injective
  have hpair : ∀ x, G'.pair (φ x) = φ (D.graph.pair x) := TangleDiagram.fuse_pair_emb D hpq
  have hN : G'.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ :=
    TangleDiagram.fuse_pair_none_zero D hpq
  let K : D.L → Option {l : D.L // l ≠ q} := fun l => if h : l ≠ q then some ⟨l, h⟩ else none
  have hKof : ∀ (l : D.L) (h : l ≠ q), siteOf (D.fuse p q hpq) ⟨l, h⟩ = siteOf D l := fun l h =>
    siteOf_eq (D := D.fuse p q hpq)
      (List.mem_filterMap.mpr ⟨l, mem_legs_siteOf D l, dif_pos h⟩)
  have hlegs : allLegs (D.fuse p q hpq) =
      l₁.filterMap K ++ (⟨p, hpq⟩ : {l : D.L // l ≠ q}) :: l₂.filterMap K := by
    have e : allLegs (D.fuse p q hpq) = (allLegs D).filterMap K := (List.filterMap_flatMap).symm
    rw [e, hl, List.filterMap_append, List.filterMap_cons_some (dif_pos hpq),
      List.filterMap_cons_none (dif_neg (not_not.mpr rfl))]
  have hmap : ∀ l : List D.L, p ∉ l → q ∉ l →
      (l.filterMap K).map Sum.inr = (l.map fun x => φ (Sum.inr x)) ∧
        (Sum.inr ⟨p, hpq⟩ : HalfEdge (Option D.V) {l : D.L // l ≠ q}) ∉
          (l.filterMap K).map Sum.inr := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hp hq
      simp only [List.mem_cons, not_or] at hp hq
      obtain ⟨e, e'⟩ := ih hp.2 hq.2
      have ea : φ (Sum.inr a) = Sum.inr ⟨a, Ne.symm hq.1⟩ :=
        Diagram.fuseEquiv_inl_inr_of_ne p q hpq (Ne.symm hq.1) (Ne.symm hp.1)
      rw [List.filterMap_cons_some (dif_pos (Ne.symm hq.1))]
      refine ⟨?_, fun h => ?_⟩
      · simp only [List.map_cons, e, ea]
      · rcases List.mem_cons.mp h with h | h
        · exact hp.1 (congrArg Subtype.val (Sum.inr_injective h))
        · exact e' h
  obtain ⟨n₁, o₁⟩ := hmap l₁ hp₁ hq₁
  obtain ⟨n₂, o₂⟩ := hmap l₂ hp₂ hq₂
  let ls : List (HalfEdge (Option D.V) {l : D.L // l ≠ q}) :=
    (l₁.filterMap K ++ ⟨p, hpq⟩ :: l₂.filterMap K).map Sum.inr
  have rep : ∀ l, replaceEnd (G'.pair (Sum.inl (none, 0))) l ls =
      (l₁.map fun x => φ (Sum.inr x)) ++ l ++ l₂.map fun x => φ (Sum.inr x) := fun l => by
    rw [hN, ← n₁, ← n₂, show ls = (l₁.filterMap K).map Sum.inr ++
      Sum.inr ⟨p, hpq⟩ :: (l₂.filterMap K).map Sum.inr from List.map_append,
      replaceEnd_eq_append l o₁ o₂]
  have hst : G'.IsState Finset.univ ls := by
    have h := isState (D.fuse p q hpq)
    rw [hlegs] at h
    exact h
  have hs : G'.IsSite Finset.univ ls (none, 0) := by
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hN]
    exact List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
  have hR : (Finset.univ : Finset (Option D.V)).erase none =
      (Finset.univ : Finset D.V).image some := by
    ext (_ | u) <;> simp
  set col := strandCol D with hcol
  set col' : HalfEdge (Option D.V) {l : D.L // l ≠ q} → X := strandCol (D.fuse p q hpq) with hcol'
  have hφp : φ (Sum.inr p) = Sum.inl (none, 2) := Diagram.fuseEquiv_inl_inr_left p q hpq
  have hφq : φ (Sum.inr q) = Sum.inl (none, 1) := Diagram.fuseEquiv_inl_inr_right p q hpq
  have hstep : ∀ l : D.L, stepCol G' col' (none, 0) (φ (Sum.inr l)) = col (Sum.inr l) := by
    intro l
    have hc : ∀ (a : D.L) (ha : a ≠ q), col' (Sum.inr ⟨a, ha⟩) = siteOf D a := hKof
    rw [stepCol, hN]
    by_cases hlp : l = p
    · rw [hlp, hφp, vertexCol_slot, hc]
      exact rfl
    by_cases hlq : l = q
    · rw [hlq, hφq, vertexCol_slot, hc, sp, ← sq]
      exact rfl
    · rw [show φ (Sum.inr l) = Sum.inr ⟨l, hlq⟩ from
        Diagram.fuseEquiv_inl_inr_of_ne p q hpq hlq hlp]
      exact hc l hlq
  have key : ∀ (E : List D.L), E.Perm (allLegs D) →
      value G' k (stepCol G' col' (none, 0)) ((Finset.univ : Finset D.V).image some)
          ((E.map Sum.inr).map φ) =
        value D.graph k col Finset.univ (E.map Sum.inr) := by
    intro E hE
    rw [value_map (k := k) (G := D.graph) (fun _ => 1)
      ((isState D).perm (hE.symm.map _)) hφ (Option.some_injective _).injOn hpair
      (fun u _ i => rfl) (col := col) (col' := stepCol G' col' (none, 0)) (fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
        exact hstep l)]
    simp
  have swapped : allLegs (D.permLegs (Equiv.swap p q)) = l₁ ++ q :: p :: l₂ := by
    have e : allLegs (D.permLegs (Equiv.swap p q)) = (allLegs D).map (Equiv.swap p q) :=
      (List.map_flatMap).symm
    have fixl : ∀ l : List D.L, p ∉ l → q ∉ l → l.map (Equiv.swap p q) = l := fun l hp hq =>
      (List.map_congr_left fun x hx => Equiv.swap_apply_of_ne_of_ne (fun e : x = p => hp (e ▸ hx))
        fun e : x = q => hq (e ▸ hx)).trans (List.map_id _)
    rw [e, hl, List.map_append, List.map_cons, List.map_cons, fixl _ hp₁ hq₁, fixl _ hp₂ hq₂,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have image : ∀ (x y : D.L), ((l₁ ++ x :: y :: l₂).map Sum.inr).map φ =
      (l₁.map fun x => φ (Sum.inr x)) ++ [φ (Sum.inr x), φ (Sum.inr y)] ++
        l₂.map fun x => φ (Sum.inr x) := fun x y => by simp [List.map_map, Function.comp_def]
  have main : value G' k col' Finset.univ ls =
      value D.graph k col Finset.univ ((l₁ ++ p :: q :: l₂).map Sum.inr) -
        value D.graph k col Finset.univ ((l₁ ++ q :: p :: l₂).map Sum.inr) := by
    rw [value_eq_valueAt hst hs, valueAt, rep, rep, hR,
      ← key (l₁ ++ p :: q :: l₂) (hl ▸ List.Perm.refl _),
      ← key (l₁ ++ q :: p :: l₂) (hl ▸ (List.Perm.swap p q l₂).append_left l₁), image, image,
      hφp, hφq]
    rfl
  have hperm : chordClass k (D.permLegs (Equiv.swap p q)) =
      value D.graph k col Finset.univ ((l₁ ++ q :: p :: l₂).map Sum.inr) := by
    rw [← swapped]
    refine value_congr _ k (isState (D.permLegs (Equiv.swap p q))) fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
    refine siteOf_eq (D := D.permLegs (Equiv.swap p q)) ?_
    by_cases hlp : l = p
    · refine List.mem_map.mpr ⟨q, ?_, (Equiv.swap_apply_right p q).trans hlp.symm⟩
      change q ∈ D.legs (siteOf D l)
      rw [hlp, sp, hm]
      simp
    by_cases hlq : l = q
    · refine List.mem_map.mpr ⟨p, ?_, (Equiv.swap_apply_left p q).trans hlq.symm⟩
      change p ∈ D.legs (siteOf D l)
      rw [hlq, sq, hm]
      simp
    · exact List.mem_map.mpr ⟨l, mem_legs_siteOf D l, Equiv.swap_apply_of_ne_of_ne hlp hlq⟩
  rw [hperm, chordClass, chordClass, hlegs, hl]
  exact main

/-- The class of the diagram of a chord diagram is the class of the chord diagram. -/
theorem chordClass_chordTangle (D : StrandChord.Diagram X) :
    chordClass k (FiniteTypeFoundations.chordTangle D) = ChordAlgebra.of k X D := by
  set E := FiniteTypeFoundations.chordTangle D
  have hsite : ∀ z : {z // z ∈ Raw.points D.chords}, siteOf E z = z.1.1 := fun z =>
    siteOf_eq (D := E) ((mem_sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1)).mpr rfl)
  have hu : (Finset.univ : Finset E.V) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x _ => Fin.elim0 x
  have hS := isState E
  rw [chordClass, hu, value_empty]
  rw [hu] at hS
  set ls := (allLegs E).map Sum.inr
  have hf : ∀ x ∈ ls, ∃ z : {z // z ∈ Raw.points D.chords}, x = Sum.inr z := fun x hx => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨l, rfl⟩
  let g : HalfEdge E.V E.L → ℕ := Sum.elim (fun _ => 0) fun z => z.1.2
  have hg : ls.Pairwise fun a b => strandCol E a = strandCol E b → g a < g b := by
    rw [List.pairwise_map, allLegs, List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, (Finset.nodup_toList _).imp fun {x y} hxy a ha b hb e => ?_⟩
    · refine List.Pairwise.imp ?_ (pairwise_sortByHeight
        (key := fun z : {z // z ∈ Raw.points D.chords} => z.1) Subtype.val_injective x)
      intro a b h _
      exact h
    · exact absurd e (by
        rw [strandCol_inr, strandCol_inr, siteOf_eq ha, siteOf_eq hb]; exact hxy)
  rw [word_eq hS.nodup (pairs_of_isState hS) hg]
  have : placed E.graph.pair ls.toFinset (fun x => (strandCol E x, g x)) = D.chords := by
    ext c
    simp only [placed, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := hf x hx
      change s((siteOf E z, z.1.2), (siteOf E (partner z), (partner z).1.2)) ∈ D.chords
      rw [hsite, hsite]
      exact mk_partner_mem z
    · intro hc
      induction c using Sym2.ind with
      | _ a b =>
        have ha : a ∈ Raw.points D.chords := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left a b⟩
        have hb : b ∈ Raw.points D.chords := Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right a b⟩
        refine ⟨Sum.inr ⟨a, ha⟩, List.mem_map_of_mem (mem_allLegs E ⟨a, ha⟩), ?_⟩
        have hpar := partner_eq D.isValid_chords (z := ⟨a, ha⟩) (w := ⟨b, hb⟩) hc
        change s((siteOf E ⟨a, ha⟩, a.2), (siteOf E (partner ⟨a, ha⟩), (partner ⟨a, ha⟩).1.2)) = _
        rw [hpar, hsite, hsite]
  rw [this, StrandChord.Diagram.ofRaw_chords]

variable (k)

/-- The map from chord diagrams on strands to Jacobi diagrams on intervals has a linear left
inverse: the resolution of all trivalent vertices by STU relations. -/
theorem exists_leftInverse_chordsToJacobi :
    ∃ ρ : TangleSpace k (skeletonKinds fun _ : X => false) →ₗ[k] ChordAlgebra k X,
      ∀ a, ρ (chordsToJacobi k (fun _ => false) a) = a := by
  have hκ : ∀ x : X, skeletonKinds (fun _ : X => false) x = SiteKind.interval := fun x => by
    simp [skeletonKinds]
  let ρ : TangleSpace k (skeletonKinds fun _ : X => false) →ₗ[k] ChordAlgebra k X :=
    TangleSpace.lift (chordClass k) (fun D E h => chordClass_iso hκ h)
      (fun D v i j hij => chordClass_swapSlots D v hij) (fun D v w hD hvw => chordClass_ihx D hD hvw)
      (fun D s l₁ l₂ p q hpq _ hl => chordClass_fuse D hpq hl)
      (fun D s ℓ hs => absurd ((hκ s).symm.trans hs) (by decide))
  have hρ : ∀ D, ρ (TangleSpace.of k _ D) = chordClass k D := fun D => by
    change Submodule.liftQ _ _ _ (Submodule.Quotient.mk (Finsupp.single D 1)) = _
    rw [Submodule.liftQ_apply, Finsupp.lift_apply, Finsupp.sum_single_index] <;> simp
  refine ⟨ρ, fun a => ?_⟩
  suffices h : ρ.comp (chordsToJacobi k fun _ : X => false) = LinearMap.id from
    LinearMap.congr_fun h a
  refine LinearMap.ext_on_range (ChordAlgebra.span_range_of k (ι := X)) fun D => ?_
  rw [LinearMap.comp_apply, chordsToJacobi_of, hρ, chordClass_chordTangle, LinearMap.id_apply]

/-- The map from chord diagrams on strands to Jacobi diagrams on intervals is injective. -/
theorem chordsToJacobi_injective :
    Function.Injective (chordsToJacobi k fun _ : X => false) := by
  obtain ⟨ρ, hρ⟩ := exists_leftInverse_chordsToJacobi (X := X) k
  exact Function.LeftInverse.injective hρ

omit [Fintype X] in
/-- A diagram without trivalent vertices is the diagram of a chord diagram of the same degree. -/
theorem exists_chordTangle_iso (E : TangleDiagram X) [IsEmpty E.V] (κ : X → SiteKind) :
    ∃ D : StrandChord.Diagram X, D.degree = E.degree ∧
      TangleDiagram.Iso κ (FiniteTypeFoundations.chordTangle D) E := by
  have hleg : ∀ l : E.L, ∃ l', E.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
    rcases e : E.graph.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  choose τ hτ using hleg
  have hinv : Function.Involutive τ := fun l => Sum.inr_injective
    (β := E.L) (by rw [← hτ, ← hτ, E.graph.pair_pair])
  have hne : ∀ l, τ l ≠ l := fun l h => E.graph.pair_ne (Sum.inr l) (by rw [hτ, h])
  let key : E.L → X × ℕ := fun l => (siteOf E l, (E.legs (siteOf E l)).idxOf l)
  have hkey : Function.Injective key := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    dsimp only [key] at h₁ h₂
    rw [← h₁] at h₂
    exact (List.idxOf_inj (mem_legs_siteOf E a)).mp h₂
  have hlegs : ∀ x, sortByHeight key x = E.legs x := fun x => by
    refine eq_of_increasing (key := key) (pairwise_sortByHeight hkey x) ?_ fun a => ?_
    · refine (pairwise_idxOf (E.legs_nodup x)).imp_of_mem fun {a b} ha hb h => ?_
      simp only [key, siteOf_eq ha, siteOf_eq hb]
      exact h
    · rw [mem_sortByHeight]
      exact ⟨fun h => h ▸ mem_legs_siteOf E a, siteOf_eq⟩
  have hpairs : Pairs τ (Finset.univ : Finset E.L) := fun l _ =>
    ⟨Finset.mem_univ _, hinv l, hne l⟩
  have hT := isValid_placed hpairs (f := key) hkey.injOn
  have h := (chordTangle_ofRaw_iso hinv hne hkey hT
    (fun a => Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    (fun z hz => by
      rw [points_placed hpairs, Finset.mem_image] at hz
      obtain ⟨a, -, rfl⟩ := hz
      exact ⟨a, rfl⟩) κ).symm.trans
    (TangleDiagram.Iso.of_pair (D := placedTangle key τ hinv hne) (E := E)
      (Equiv.equivOfIsEmpty (Fin 0) E.V) (Equiv.refl E.L)
      (by
        rintro (⟨v, _⟩ | l)
        · exact v.elim0
        · exact hτ l)
      fun x => SiteKind.SameLegs.of_eq _ (by
        change E.legs x = (sortByHeight key x).map id
        rw [List.map_id, hlegs]))
  exact ⟨_, (degree_chordTangle _).symm.trans (TangleDiagram.degree_eq_of_iso h).symm, h⟩

omit [Fintype X] in
/-- In every degree the chord diagrams on strands span the Jacobi diagrams on intervals. -/
theorem map_degreePart_chordsToJacobi (d : ℕ) :
    (ChordAlgebra.degreePart k X d).map (chordsToJacobi k fun _ : X => false) =
      TangleSpace.degreePart k (skeletonKinds fun _ : X => false) d := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact chordsToJacobi_mem_degreePart k _ d ha
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, rfl, rfl⟩
  refine Submodule.span_le.mpr ?_
    (TangleSpace.of_mem_span_isEmpty_degree (skeletonKinds_interval_or_circle _) D)
  rintro _ ⟨E, hE, hdeg, rfl⟩
  obtain ⟨C, hC, hiso⟩ := exists_chordTangle_iso E (skeletonKinds fun _ : X => false)
  refine ⟨ChordAlgebra.of k X C, Submodule.subset_span ⟨C, hC.trans hdeg, rfl⟩, ?_⟩
  rw [chordsToJacobi_of, TangleSpace.of_iso hiso]

/-- **Chord diagrams on strands modulo the four-term relations are the Jacobi diagrams on
intervals.** -/
theorem chordsToJacobi_bijective :
    Function.Bijective (chordsToJacobi k fun _ : X => false) := by
  refine ⟨chordsToJacobi_injective k, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single D r =>
    rw [← mul_one r, ← Finsupp.smul_single', map_smul]
    refine Submodule.smul_mem _ r ?_
    have h : TangleSpace.of k _ D ∈
        (ChordAlgebra.degreePart k X D.degree).map (chordsToJacobi k fun _ : X => false) :=
      (map_degreePart_chordsToJacobi (X := X) k D.degree).symm ▸ Submodule.subset_span ⟨D, rfl, rfl⟩
    exact LinearMap.map_le_range h

end Jacobi.StrandResolution

end
