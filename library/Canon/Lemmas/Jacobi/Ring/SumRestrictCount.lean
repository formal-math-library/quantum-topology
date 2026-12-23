/-
The numbers of the parts at the clusters of a pattern.
-/
import Canon.Lemmas.Jacobi.Ring.SumRestrict
import Mathlib.Data.Finset.Sort

/-!
# The numbers of the parts

Restricted along injective names of some vertices and legs, with all half-edges at them paired
among themselves, a diagram gives exactly one diagram.  So a cluster with laps is a placed piece,
and the lone vertices a placed diagram of one line, in as many ways as their trivalent vertices
can be numbered.

## Main results

* `Jacobi.ThinRing.finite_isClusterPiece_and_ncard`
* `Jacobi.ThinRing.finite_isLoneRest_and_ncard`

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace Jacobi.ThinRing

open Strands Diagram

section Restrict

variable {V L W M : Type*} {D : Diagram W M} {f : V → W} {g : L → M}

/-- Half-edges at named vertices are named. -/
theorem exists_halfEdge_of_vertexOf_mem {h : HalfEdge W M}
    (hh : vertexOf h ∈ range (Sum.map f g)) : h ∈ range (Sum.map (Prod.map f (id : Fin 3 → Fin 3)) g) := by
  obtain ⟨v, hv⟩ := hh
  rcases h with ⟨w, j⟩ | m <;> rcases v with v | l <;> simp [vertexOf] at hv
  · exact ⟨Sum.inl (v, j), by simp [hv]⟩
  · exact ⟨Sum.inr l, by simp [hv]⟩

/-- The vertex of a named half-edge is the name of its vertex. -/
theorem vertexOf_sumMap (x : HalfEdge V L) :
    vertexOf (Sum.map (Prod.map f (id : Fin 3 → Fin 3)) g x) = Sum.map f g (vertexOf x) := by
  rcases x with ⟨v, j⟩ | l <;> rfl

variable [Finite V] [Finite L] in
/-- The restriction of a diagram along names closed under the pairing. -/
theorem existsUnique_isPart (hf : Function.Injective f) (hg : Function.Injective g)
    (hclosed : ∀ h, vertexOf h ∈ range (Sum.map f g) →
      vertexOf (D.pair h) ∈ range (Sum.map f g)) :
    ∃! E : Diagram V L, IsPart D E f g := by
  set φ := Sum.map (Prod.map f (id : Fin 3 → Fin 3)) g
  have hφ : Function.Injective φ := (hf.prodMap Function.injective_id).sumMap hg
  have hmem : ∀ x, D.pair (φ x) ∈ range φ := fun x =>
    exists_halfEdge_of_vertexOf_mem (hclosed _ ⟨vertexOf x, (vertexOf_sumMap x).symm⟩)
  choose ψ hψ using hmem
  have hinv : Function.Involutive ψ := fun x => hφ (by rw [hψ, hψ, D.pair_pair])
  have hne : ∀ x, ψ x ≠ x := fun x e => D.pair_ne (φ x) ((hψ x).symm.trans (congrArg φ e))
  refine ⟨⟨Function.Involutive.toPerm ψ hinv, hinv, hne⟩,
    fun x => (hψ x).symm, fun E hE => Diagram.ext fun x => hφ ?_⟩
  · exact (hE x).symm.trans (hψ x).symm

/-- Chains of edges from a named vertex stay among the named ones. -/
theorem exists_linked_of_isPart {E : Diagram V L} (hE : IsPart D E f g)
    (hf : Function.Injective f) (hg : Function.Injective g) {v : V ⊕ L} {w : W ⊕ M}
    (h : D.Linked (Sum.map f g v) w) : ∃ v', w = Sum.map f g v' ∧ E.Linked v v' := by
  induction h with
  | refl => exact ⟨v, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    obtain ⟨v', hv', hl⟩ := ih
    obtain ⟨h, hh, rfl⟩ := hbc
    obtain ⟨x, rfl⟩ := exists_halfEdge_of_vertexOf_mem (f := f) (g := g) ⟨v', (hh.trans hv').symm⟩
    refine ⟨vertexOf (E.pair x), by rw [hE x, vertexOf_sumMap], hl.tail ⟨x, ?_, rfl⟩⟩
    exact hf.sumMap hg ((vertexOf_sumMap x).symm.trans (hh.trans hv'))

/-- A restriction of a diagram without small loop has none. -/
theorem isLoopFree_of_isPart {E : Diagram V L} (hE : IsPart D E f g) (hD : D.IsLoopFree) :
    E.IsLoopFree := fun x e => hD (Sum.map (Prod.map f (id : Fin 3 → Fin 3)) g x)
  (by rw [hE x, vertexOf_sumMap, vertexOf_sumMap, e])

end Restrict

variable {R : RingData} {t s : ℕ} {P : Pattern t s R.laps} {col : Fin s → Fin R.laps}
  {D : Diagram (Fin t) (Fin s)}

/-- No edge leaves a cluster of several vertices. -/
theorem anchor_pair_of_not_isLone (hC : P.Clustered D)
    {h : HalfEdge (Fin t) (Fin s)} (hh : ¬P.IsLone (vertexOf h)) :
    P.anchor (vertexOf (D.pair h)) = P.anchor (vertexOf h) := by
  obtain ⟨u, hu, huv⟩ : ∃ u, ¬P.IsAnchor u ∧ P.anchor u = P.anchor (vertexOf h) := by
    by_cases h' : P.IsAnchor (vertexOf h)
    · unfold Pattern.IsLone at hh
      push Not at hh
      obtain ⟨w, hw, hne⟩ := hh
      exact ⟨w, fun h'' => hne (h''.symm.trans (hw.trans h')), hw⟩
    · exact ⟨_, h', rfl⟩
  exact (hC.closed h u hu huv.symm).trans huv

/-- A vertex with the anchor of a second one is not lone. -/
theorem not_isLone_of_anchor_eq_leg {a : Fin s} (ha : P.IsAnchor (Sum.inr a))
    (hla : ¬P.IsLone (Sum.inr a)) {v : Fin t ⊕ Fin s} (hv : P.anchor v = Sum.inr a) :
    ¬P.IsLone v := fun h => hla (by
  obtain rfl := h (Sum.inr a) (ha.trans hv.symm)
  exact h)

/-- **A cluster is a placed piece in as many ways as its trivalent vertices can be numbered.** -/
theorem finite_isClusterPiece_and_ncard (hP : P.Valid) (hC : P.Clustered D) (hD : D.IsLoopFree)
    {a : Fin s} (ha : P.IsAnchor (Sum.inr a)) (hla : ¬P.IsLone (Sum.inr a))
    (hmono : ∀ l l', P.anchor (Sum.inr l) = Sum.inr a → P.anchor (Sum.inr l') = Sum.inr a →
      l ≤ l' → col l ≤ col l') :
    {p | IsClusterPiece P col D a p}.Finite ∧ {p | IsClusterPiece P col D a p}.ncard =
      (Nat.card {i // P.anchor (Sum.inl i) = Sum.inr a}).factorial := by
  classical
  set C := {i // P.anchor (Sum.inl i) = Sum.inr a}
  set k := Fintype.card C
  set A := Finset.univ.filter fun l => P.anchor (Sum.inr l) = Sum.inr a with hA
  have hmemA : ∀ {l}, l ∈ A ↔ P.anchor (Sum.inr l) = Sum.inr a := fun {l} => by simp [hA]
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (Finset.card_ne_zero.2 ⟨a, hmemA.2 ha⟩)
  set g : Fin (m + 1) → Fin s := ⇑(A.orderEmbOfFin hm) with hgdef
  have hg : StrictMono g := (A.orderEmbOfFin hm).strictMono
  have hgr : ∀ l, P.anchor (Sum.inr l) = Sum.inr a ↔ l ∈ range g := fun l => by
    rw [hgdef, Finset.range_orderEmbOfFin, Finset.mem_coe, hmemA]
  have hg0 : g 0 = a := by
    obtain ⟨i, hi⟩ := (hgr a).1 ha
    refine le_antisymm (hi ▸ hg.monotone (Fin.zero_le i)) ?_
    have h := hP.first (Sum.inr (g 0))
    rw [(hgr (g 0)).2 ⟨0, rfl⟩] at h
    exact Fin.le_def.2 h
  have hrange : ∀ (v : Fin k ≃ C) (w : Fin t ⊕ Fin s),
      w ∈ range (Sum.map (fun i => (v i : Fin t)) g) ↔ P.anchor w = Sum.inr a := fun v w => by
    constructor
    · rintro ⟨x | x, rfl⟩
      exacts [(v x).2, (hgr _).2 ⟨x, rfl⟩]
    · rcases w with i | l <;> intro h
      · exact ⟨Sum.inl (v.symm ⟨i, h⟩), by simp⟩
      · obtain ⟨x, rfl⟩ := (hgr l).1 h
        exact ⟨Sum.inr x, rfl⟩
  have hex : ∀ v : Fin k ≃ C, ∃ E, IsPart D E (fun i => (v i : Fin t)) g := fun v =>
    (existsUnique_isPart (Subtype.val_injective.comp v.injective) hg.injective fun h hh =>
      (hrange v _).2 ((anchor_pair_of_not_isLone hC
        (not_isLone_of_anchor_eq_leg ha hla ((hrange v _).1 hh))).trans
          ((hrange v _).1 hh))).exists
  choose E hE using hex
  have hconn : ∀ v x, (E v).Linked x (Sum.inr 0) := fun v x => by
    have hx := (hrange v _).1 ⟨x, rfl⟩
    have h : D.Linked (Sum.map (fun i => (v i : Fin t)) g x) (Sum.inr a) := by
      have := hC.linked (Sum.map (fun i => (v i : Fin t)) g x)
      rw [hx] at this
      exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ this
    obtain ⟨x', hx', hl⟩ := exists_linked_of_isPart (hE v)
      (Subtype.val_injective.comp v.injective) hg.injective h
    rcases x' with x' | x'
    · exact absurd hx' Sum.inr_ne_inl
    · obtain rfl : x' = 0 := hg.injective ((Sum.inr_injective hx').symm.trans hg0.symm)
      exact hl
  let mk : (Fin k ≃ C) → PlacedPiece R.laps t s := fun v =>
    ⟨⟨k, m, col ∘ g, E v,
      fun i j h => hmono _ _ ((hgr _).2 ⟨i, rfl⟩) ((hgr _).2 ⟨j, rfl⟩) (hg.monotone h),
      isLoopFree_of_isPart (hE v) hD, hconn v⟩, fun i => (v i : Fin t), g⟩
  have hinj : Function.Injective mk := fun v v' h => by
    injection h with h1 h2 h3
    exact Equiv.ext fun i => Subtype.ext (congrFun h2 i)
  have himg : {p | IsClusterPiece P col D a p} = range mk := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨⟨t', m', c', G, hmon, hlf, hcon⟩, f', g'⟩ ⟨h0, h1, h2, h3, h4, h5, h6⟩
      dsimp only at h0 h1 h2 h3 h4 h5 h6
      obtain rfl : t' = k := by
        rw [← Fintype.card_fin t']
        exact Fintype.card_congr ((Equiv.ofInjective f' h2).trans
          (Equiv.subtypeEquivRight fun i => (h4 i).symm))
      have hA' : A.card = m' + 1 := by
        rw [show A = Finset.univ.image g' from Finset.ext fun l => by simp [hmemA, h3],
          Finset.card_image_of_injective _ h1.injective, Finset.card_fin]
      obtain rfl : m' = m := by omega
      have hgg : g' = ⇑(A.orderEmbOfFin hm) :=
        Finset.orderEmbOfFin_unique hm (fun x => hmemA.2 ((h3 _).2 ⟨x, rfl⟩)) h1
      subst hgg
      obtain ⟨v, rfl⟩ : ∃ v : Fin k ≃ C, f' = fun i => (v i : Fin t) :=
        ⟨Equiv.ofBijective (fun i => ⟨f' i, (h4 _).2 ⟨i, rfl⟩⟩)
          ⟨fun i j e => h2 (congrArg Subtype.val e), fun c => by
            obtain ⟨i, hi⟩ := (h4 c.1).1 c.2
            exact ⟨i, Subtype.ext hi⟩⟩, rfl⟩
      have hc : c' = col ∘ ⇑(A.orderEmbOfFin hm) := funext h5
      subst hc
      obtain rfl : G = E v := (existsUnique_isPart h2 h1.injective fun h hh => by
          rw [hrange] at hh ⊢
          rw [anchor_pair_of_not_isLone hC (not_isLone_of_anchor_eq_leg ha hla hh), hh]).unique
        h6 (hE v)
      exact ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨hg0, hg, Subtype.val_injective.comp v.injective, hgr,
        fun i => ⟨fun h => ⟨v.symm ⟨i, h⟩, by simp [mk]⟩, fun ⟨x, hx⟩ => hx ▸ (v x).2⟩,
        fun l => rfl, hE v⟩
  rw [himg]
  refine ⟨finite_range _, ?_⟩
  rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivFin C).symm, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- **The lone vertices are a placed diagram of one line in as many ways as their trivalent
vertices can be numbered.** -/
theorem finite_isLoneRest_and_ncard (hC : P.Clustered D) (hl : D.IsLegLinked)
    {u : Fin s → ℝ}
    (hu : ∀ l l', P.IsLone (Sum.inr l) → P.IsLone (Sum.inr l') → u l = u l' → l = l') :
    {q | IsLoneRest P D u q}.Finite ∧ {q | IsLoneRest P D u q}.ncard =
      (Nat.card {i // P.IsLone (Sum.inl i)}).factorial := by
  classical
  set C := {i // P.IsLone (Sum.inl i)}
  set k := Fintype.card C
  set A := (Finset.univ.filter fun l => P.IsLone (Sum.inr l)).image u with hA
  set m := A.card with hm
  have hpre : ∀ x : Fin m, ∃ l, P.IsLone (Sum.inr l) ∧ u l = A.orderEmbOfFin rfl x := fun x => by
    have := Finset.orderEmbOfFin_mem A rfl x
    simp only [hA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  choose g hglone hgu using hpre
  have hgs : StrictMono (u ∘ g) := fun i j h => by
    simp only [Function.comp_apply, hgu]
    exact (A.orderEmbOfFin rfl).strictMono h
  have hgr : ∀ l, P.IsLone (Sum.inr l) ↔ l ∈ range g := fun l => by
    refine ⟨fun h => ?_, fun ⟨x, hx⟩ => hx ▸ hglone x⟩
    have : u l ∈ range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hu _ _ (hglone x) h ((hgu x).trans hx)⟩
  have hrange : ∀ (v : Fin k ≃ C) (w : Fin t ⊕ Fin s),
      w ∈ range (Sum.map (fun i => (v i : Fin t)) g) ↔ P.IsLone w := fun v w => by
    constructor
    · rintro ⟨x | x, rfl⟩
      exacts [(v x).2, hglone x]
    · rcases w with i | l <;> intro h
      · exact ⟨Sum.inl (v.symm ⟨i, h⟩), by simp⟩
      · obtain ⟨x, rfl⟩ := (hgr l).1 h
        exact ⟨Sum.inr x, rfl⟩
  have hclosed : ∀ h, P.IsLone (vertexOf h) → P.IsLone (vertexOf (D.pair h)) := fun h hh => by
    by_contra hn
    have e := anchor_pair_of_not_isLone hC hn
    rw [D.pair_pair] at e
    exact hn ((hh _ e.symm) ▸ hh)
  have hex : ∀ v : Fin k ≃ C, ∃ E, IsPart D E (fun i => (v i : Fin t)) g := fun v =>
    (existsUnique_isPart (Subtype.val_injective.comp v.injective) hgs.injective.of_comp
      fun h hh => (hrange v _).2 (hclosed h ((hrange v _).1 hh))).exists
  choose E hE using hex
  have hlinked : ∀ v, (E v).IsLegLinked := fun v i => by
    obtain ⟨l, hl'⟩ := hl (v i : Fin t)
    obtain ⟨x, hx, hlk⟩ := exists_linked_of_isPart (hE v)
      (Subtype.val_injective.comp v.injective) hgs.injective.of_comp (v := Sum.inl i) hl'
    rcases x with x | x
    · exact absurd hx Sum.inr_ne_inl
    · exact ⟨x, hlk⟩
  let mk : (Fin k ≃ C) → PlacedRest t s := fun v =>
    ⟨k, m, E v, hlinked v, fun i => (v i : Fin t), g⟩
  have hinj : Function.Injective mk := fun v v' h => by
    injection h with h1 h2 h3 h4
    exact Equiv.ext fun i => Subtype.ext (congrFun h4 i)
  have himg : {q | IsLoneRest P D u q} = range mk := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨t', m', G, hG, f', g'⟩ ⟨h1, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h3 h4 h5
      obtain rfl : t' = k := by
        rw [← Fintype.card_fin t']
        exact Fintype.card_congr ((Equiv.ofInjective f' h2).trans
          (Equiv.subtypeEquivRight fun i => (h4 i).symm))
      have hA' : A = Finset.univ.image (u ∘ g') := Finset.ext fun x => by
        simp only [hA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply, h3, mem_range]
        exact ⟨fun ⟨l, ⟨y, hy⟩, hl'⟩ => ⟨y, hy ▸ hl'⟩, fun ⟨y, hy⟩ => ⟨g' y, ⟨y, rfl⟩, hy⟩⟩
      obtain rfl : m' = m := by
        rw [hm, hA', Finset.card_image_of_injective _ h1.injective, Finset.card_fin]
      have hgg : ∀ x, u (g' x) = A.orderEmbOfFin rfl x := congrFun
        (Finset.orderEmbOfFin_unique rfl (fun x => by
          rw [hA']
          exact Finset.mem_image_of_mem _ (Finset.mem_univ x)) h1)
      obtain rfl : g' = g := funext fun x =>
        hu _ _ ((h3 _).2 ⟨x, rfl⟩) (hglone x) ((hgg x).trans (hgu x).symm)
      obtain ⟨v, rfl⟩ : ∃ v : Fin k ≃ C, f' = fun i => (v i : Fin t) :=
        ⟨Equiv.ofBijective (fun i => ⟨f' i, (h4 _).2 ⟨i, rfl⟩⟩)
          ⟨fun i j e => h2 (congrArg Subtype.val e), fun c => by
            obtain ⟨i, hi⟩ := (h4 c.1).1 c.2
            exact ⟨i, Subtype.ext hi⟩⟩, rfl⟩
      obtain rfl : G = E v := (existsUnique_isPart h2 h1.injective.of_comp fun h hh => by
          rw [hrange] at hh ⊢
          exact hclosed h hh).unique h5 (hE v)
      exact ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨hgs, Subtype.val_injective.comp v.injective, hgr,
        fun i => ⟨fun h => ⟨v.symm ⟨i, h⟩, by simp [mk]⟩, fun ⟨x, hx⟩ => hx ▸ (v x).2⟩, hE v⟩
  rw [himg]
  refine ⟨finite_range _, ?_⟩
  rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivFin C).symm, Fintype.card_fin, Nat.card_eq_fintype_card]

end Jacobi.ThinRing

end
