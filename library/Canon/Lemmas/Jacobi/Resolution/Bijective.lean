import Canon.Lemmas.Jacobi.ChordSpan
import Canon.Lemmas.Jacobi.Resolution.IHX
import Canon.Lemmas.Jacobi.Fuse

/-!
# Chord diagrams and closed Jacobi diagrams give the same space

A closed diagram has the class of chord diagrams obtained by resolving all its trivalent vertices
by STU relations (`Jacobi.TangleDiagram.chordClass`). This respects the identification of
diagrams, AS, IHX and STU, and undoes `Jacobi.ofChordSpace`. Hence the space of chord diagrams
modulo the four-term relations is the space of closed Jacobi diagrams, over every commutative
ring: this is the theorem of Bar-Natan.

## Main statements

* `Jacobi.exists_leftInverse_ofChordSpace`: the map from chord diagrams to closed diagrams has a
  linear left inverse.
* `Jacobi.ofChordSpace_injective`, `Jacobi.ofChordSpace_bijective`.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace TangleDiagram

variable (k : Type*) [CommRing k]

/-- The combination of chord diagrams obtained from a closed diagram by resolving all its
trivalent vertices by STU relations. -/
def chordClass (D : TangleDiagram Unit) : ChordDiagram.Space k 1 :=
  D.graph.resolve k Finset.univ ((D.legs ()).map Sum.inr)

/-- A diagram with all its vertices and legs is a state. -/
theorem isState (D : TangleDiagram Unit) :
    D.graph.IsState Finset.univ ((D.legs ()).map Sum.inr) := by
  refine ⟨(D.legs_nodup ()).map Sum.inr_injective, fun s _ h => ?_, fun x _ => ?_⟩
  · obtain ⟨l, -, e⟩ := List.mem_map.mp h
    exact Sum.inr_ne_inl e
  · rcases D.graph.pair x with s | l
    · exact Or.inr ⟨s, Finset.mem_univ _, rfl⟩
    · obtain ⟨t, ht⟩ := D.legs_cover l
      exact Or.inl (List.mem_map_of_mem ht)

variable {k}

/-- Identified diagrams have the same class. -/
theorem chordClass_iso {D E : TangleDiagram Unit}
    (h : Iso (fun _ : Unit => SiteKind.circle) D E) : chordClass k E = chordClass k D := by
  obtain ⟨f, g, hg, hl⟩ := h
  have key := Diagram.resolve_map (k := k) (φ := halfEdgeEquiv f g) (f := f) (G' := E.graph)
    (fun _ => 1) D.isState (halfEdgeEquiv f g).injective f.injective.injOn
    (Iso.pair_eq hg) (fun u _ i => rfl)
  have e : ((D.legs ()).map Sum.inr).map (halfEdgeEquiv f g) =
      ((D.legs ()).map g).map Sum.inr := by
    rw [List.map_map, List.map_map]; rfl
  simp only [Equiv.Perm.sign_one, Finset.prod_const_one, Units.val_one, one_smul,
    Finset.image_univ_of_surjective f.surjective, e] at key
  rw [chordClass, chordClass, ← key]
  exact (Diagram.resolve_of_isRotated (Diagram.independentUpTo _) le_rfl E.isState
    ((hl ()).map Sum.inr)).symm

/-- Reversing the cyclic order at a vertex changes the sign of the class. -/
theorem chordClass_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    chordClass k (D.swapSlots v i j) = -chordClass k D := by
  have key := Diagram.resolve_map (k := k) (G' := (D.swapSlots v i j).graph)
    (φ := Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) (f := id)
    (fun u => if u = v then Equiv.swap i j else 1) D.isState
    (Equiv.injective _) (Set.injOn_id _)
    (fun x => Diagram.map_pair_apply _ D.graph x) (fun u _ a => ?_)
  swap
  · change Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (u, a)) =
      Sum.inl (u, (if u = v then Equiv.swap i j else 1 : Equiv.Perm (Fin 3)) a)
    by_cases e : u = v
    · subst e
      rw [if_pos rfl]
      by_cases e1 : a = i
      · subst e1
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases e2 : a = j
        · subst e2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
          exact Equiv.swap_apply_of_ne_of_ne (fun h => e1 (Prod.ext_iff.mp (Sum.inl_injective h)).2)
            fun h => e2 (Prod.ext_iff.mp (Sum.inl_injective h)).2
    · rw [if_neg e]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => e (Prod.ext_iff.mp (Sum.inl_injective h)).1)
        fun h => e (Prod.ext_iff.mp (Sum.inl_injective h)).1
  have e : ((D.legs ()).map Sum.inr).map
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) : Equiv.Perm (HalfEdge D.V D.L)) =
      (D.legs ()).map Sum.inr := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hprod : (∏ u : D.V, Equiv.Perm.sign (if u = v then Equiv.swap i j else 1) : ℤˣ) = -1 := by
    rw [Finset.prod_eq_single v (fun u _ hu => by rw [if_neg hu, Equiv.Perm.sign_one])
      (fun h => absurd (Finset.mem_univ v) h), if_pos rfl, Equiv.Perm.sign_swap hij]
  rw [hprod, Units.val_neg, Units.val_one, neg_smul, one_smul] at key
  exact (congrArg₂ ((D.swapSlots v i j).graph.resolve k)
    (Finset.image_id (s := Finset.univ)).symm e.symm).trans key

/-- STU: merging two neighbouring legs gives the difference of the two orders. -/
theorem chordClass_fuse (D : TangleDiagram Unit) {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs () = l₁ ++ p :: q :: l₂) :
    chordClass k (D.fuse p q hpq) =
      chordClass k D - chordClass k (D.permLegs (Equiv.swap p q)) := by
  have hnd : (l₁ ++ p :: q :: l₂).Nodup := hl ▸ D.legs_nodup ()
  obtain ⟨hn₂, hd⟩ := (List.nodup_append'.mp hnd).2
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn₂
  obtain ⟨⟨-, hp₂⟩, hq₂, -⟩ := hn₂
  have hp₁ : p ∉ l₁ := fun h => hd h List.mem_cons_self
  have hq₁ : q ∉ l₁ := fun h => hd h (List.mem_cons_of_mem _ List.mem_cons_self)
  let G' : Diagram (Option D.V) {l : D.L // l ≠ q} := (D.fuse p q hpq).graph
  let φ : HalfEdge D.V D.L → HalfEdge (Option D.V) {l : D.L // l ≠ q} := fun x =>
    Diagram.fuseEquiv p q hpq (Sum.inl x)
  have hφ : Function.Injective φ := (Diagram.fuseEquiv p q hpq).injective.comp Sum.inl_injective
  have hpair : ∀ x, G'.pair (φ x) = φ (D.graph.pair x) := fuse_pair_emb D hpq
  have hN : G'.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := fuse_pair_none_zero D hpq
  let K : D.L → Option {l : D.L // l ≠ q} := fun l => if h : l ≠ q then some ⟨l, h⟩ else none
  have hlegs : (D.fuse p q hpq).legs () =
      l₁.filterMap K ++ (⟨p, hpq⟩ : {l : D.L // l ≠ q}) :: l₂.filterMap K := by
    change (D.legs ()).filterMap K = _
    rw [hl, List.filterMap_append, List.filterMap_cons_some (dif_pos hpq),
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
  obtain ⟨m₁, n₁⟩ := hmap l₁ hp₁ hq₁
  obtain ⟨m₂, n₂⟩ := hmap l₂ hp₂ hq₂
  let ls : List (HalfEdge (Option D.V) {l : D.L // l ≠ q}) :=
    (l₁.filterMap K ++ ⟨p, hpq⟩ :: l₂.filterMap K).map Sum.inr
  have rep : ∀ l, replaceEnd (G'.pair (Sum.inl (none, 0))) l ls =
      (l₁.map fun x => φ (Sum.inr x)) ++ l ++ l₂.map fun x => φ (Sum.inr x) := fun l => by
    rw [hN, ← m₁, ← m₂, show ls = (l₁.filterMap K).map Sum.inr ++
      Sum.inr ⟨p, hpq⟩ :: (l₂.filterMap K).map Sum.inr from List.map_append,
      replaceEnd_eq_append l n₁ n₂]
  have hst : G'.IsState Finset.univ ls := by
    have h := (D.fuse p q hpq).isState
    rw [hlegs] at h
    exact h
  have hs : G'.IsSite Finset.univ ls (none, 0) := by
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hN]
    exact List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
  have hR : (Finset.univ : Finset (Option D.V)).erase none =
      (Finset.univ : Finset D.V).image some := by
    ext (_ | u) <;> simp
  have key : ∀ (E : List D.L), E.Perm (D.legs ()) →
      G'.resolve k ((Finset.univ : Finset D.V).image some) ((E.map Sum.inr).map φ) =
        D.graph.resolve k Finset.univ (E.map Sum.inr) := by
    intro E hE
    rw [Diagram.resolve_map (k := k) (G := D.graph) (fun _ => 1)
      (D.isState.perm (hE.symm.map _)) hφ (Option.some_injective _).injOn hpair
      (fun u _ i => rfl)]
    simp
  have swapped : (D.permLegs (Equiv.swap p q)).legs () = l₁ ++ q :: p :: l₂ := by
    change (D.legs ()).map (Equiv.swap p q) = _
    have fixl : ∀ l : List D.L, p ∉ l → q ∉ l → l.map (Equiv.swap p q) = l := fun l hp hq =>
      (List.map_congr_left fun x hx => Equiv.swap_apply_of_ne_of_ne (fun e : x = p => hp (e ▸ hx))
        fun e : x = q => hq (e ▸ hx)).trans (List.map_id _)
    rw [hl, List.map_append, List.map_cons, List.map_cons, fixl _ hp₁ hq₁, fixl _ hp₂ hq₂,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hφp : φ (Sum.inr p) = Sum.inl (none, 2) := Diagram.fuseEquiv_inl_inr_left p q hpq
  have hφq : φ (Sum.inr q) = Sum.inl (none, 1) := Diagram.fuseEquiv_inl_inr_right p q hpq
  have image : ∀ (x y : D.L), ((l₁ ++ x :: y :: l₂).map Sum.inr).map φ =
      (l₁.map fun x => φ (Sum.inr x)) ++ [φ (Sum.inr x), φ (Sum.inr y)] ++
        l₂.map fun x => φ (Sum.inr x) := fun x y => by simp [List.map_map, Function.comp_def]
  have main : G'.resolve k Finset.univ ls =
      D.graph.resolve k Finset.univ ((l₁ ++ p :: q :: l₂).map Sum.inr) -
        D.graph.resolve k Finset.univ ((l₁ ++ q :: p :: l₂).map Sum.inr) := by
    rw [Diagram.resolve_eq_resolveAt hst hs, Diagram.resolveAt, rep, rep, hR,
      ← key (l₁ ++ p :: q :: l₂) (hl ▸ List.Perm.refl _),
      ← key (l₁ ++ q :: p :: l₂) (hl ▸ (List.Perm.swap p q l₂).append_left l₁), image, image,
      hφp, hφq]
    rfl
  rw [chordClass, chordClass, chordClass, hlegs, hl, swapped]
  exact main

/-- IHX. -/
theorem chordClass_ihx (D : TangleDiagram Unit) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    chordClass k D = chordClass k (D.ihxSwap v w 1 hD (by decide)) +
      chordClass k (D.ihxSwap v w 2 hD (by decide)) :=
  Diagram.resolve_ihx hD hvw _ _ D.isState (Finset.mem_univ v) (Finset.mem_univ w)

/-- The class of the diagram of a Gauss code is the class of its chord diagram. -/
theorem chordClass_chordTangle {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) :
    chordClass k (chordTangle w h) = ChordDiagram.Space.ofWords k fun _ => w := by
  have hu : (Finset.univ : Finset (chordTangle w h).V) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x _ => Fin.elim0 x
  rw [chordClass, hu, Diagram.resolve_empty]
  let c : HalfEdge (Fin 0) (Fin w.length) → ℕ := Sum.elim (fun s => s.1.elim0) w.get
  rw [← Diagram.chordWord_eq (chordTangle w h).graph k (c := c)]
  · congr 1
    funext _
    change ((List.finRange w.length).map Sum.inr).map c = w
    rw [List.map_map]
    exact List.map_get_finRange w
  · rintro (⟨v, _⟩ | i) _ (⟨u, _⟩ | j) _
    · exact v.elim0
    · exact v.elim0
    · exact u.elim0
    · change w.get i = w.get j ↔ _ ∨ Sum.inr j = Sum.inr (chordPartner w i)
      constructor
      · intro e
        by_cases hij : j = i
        · exact Or.inl (congrArg Sum.inr hij)
        · exact Or.inr (congrArg Sum.inr
            ((chordPartner_spec h i j).mpr ⟨hij, e.symm⟩).symm)
      · rintro (e | e)
        · rw [Sum.inr_injective e]
        · rw [Sum.inr_injective e]
          exact ((chordPartner_spec h i _).mp rfl).2.symm

end TangleDiagram

variable (k : Type*) [CommRing k]

/-- The map from chord diagrams modulo the four-term relations to closed diagrams has a linear
left inverse: the resolution of all trivalent vertices by STU relations. -/
theorem exists_leftInverse_ofChordSpace :
    ∃ ρ : ClosedSpace k →ₗ[k] ChordDiagram.Space k 1, ∀ x, ρ (ofChordSpace k x) = x := by
  have hle : Submodule.span k (TangleSpace.relators k fun _ : Unit => SiteKind.circle) ≤
      LinearMap.ker (Finsupp.linearCombination k
        fun D : TangleDiagram Unit => TangleDiagram.chordClass k D) := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hx with (((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hD, hvw, rfl⟩) |
      ⟨D, s, l₁, l₂, p, q, hpq, -, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, -, -, rfl⟩
    · simp [TangleDiagram.chordClass_iso h]
    · simp [TangleDiagram.chordClass_swapSlots D v hij]
    · simp [TangleDiagram.chordClass_ihx D hD hvw]
    · simp [TangleDiagram.chordClass_fuse D hpq hl]
    · exact absurd hs (by simp)
  refine ⟨Submodule.liftQ _ _ hle, fun x => ?_⟩
  suffices h : (Submodule.liftQ _ _ hle).comp (ofChordSpace k) = LinearMap.id from
    LinearMap.congr_fun h x
  refine ChordDiagram.Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  change Submodule.liftQ _ _ hle (ofChordSpace k (ChordDiagram.Space.of k _)) =
    ChordDiagram.Space.of k _
  rw [ofChordSpace_of_mk k hw]
  change Submodule.liftQ _ _ hle (Submodule.Quotient.mk (Finsupp.single _ 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul,
    TangleDiagram.chordClass_chordTangle, ← ChordDiagram.Space.ofWords_of_isCode k hw]
  congr 1
  funext c
  rw [Subsingleton.elim c 0]

/-- The map from chord diagrams modulo the four-term relations to closed Jacobi diagrams is
injective. -/
theorem ofChordSpace_injective : Function.Injective (ofChordSpace k) := by
  obtain ⟨ρ, hρ⟩ := exists_leftInverse_ofChordSpace k
  exact Function.LeftInverse.injective hρ

/-- The space of chord diagrams modulo the four-term relations is the space of closed Jacobi
diagrams. -/
theorem ofChordSpace_bijective : Function.Bijective (ofChordSpace k) := by
  refine ⟨ofChordSpace_injective k, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_ofChordDiagram k, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact ⟨ChordDiagram.Space.of k D, ofChordSpace_of k D⟩

end Jacobi
