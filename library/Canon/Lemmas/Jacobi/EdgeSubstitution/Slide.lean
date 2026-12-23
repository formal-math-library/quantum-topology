/-
A cut moved over a trivalent vertex.
-/
import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.Unfuse

/-!
# A cut moved over a trivalent vertex

Let a colour with link relations have just two legs `a` and `b`, and let `b` be joined to a
trivalent vertex.  By the link relation the class of the diagram changes its sign when `a`
exchanges its partner with another half-edge of that vertex.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The link relation at a colour with three legs. -/
theorem of_fuse_add_of_fuse (H : TangleDiagram S) {s : S} (hs : κ s = SiteKind.circledAsterisk)
    {p q ℓ : H.L} (hpq : p ≠ q) (hp : p ≠ ℓ) (hq : q ≠ ℓ)
    (hlegs : ∀ z, z ∈ H.legs s ↔ z = p ∨ z = q ∨ z = ℓ) :
    of k κ (H.fuse p ℓ hp) + of k κ (H.fuse q ℓ hq) = 0 := by
  have hlink := of_link (k := k) (κ := κ) H hs ((hlegs ℓ).mpr (Or.inr (Or.inr rfl)))
  rwa [Fintype.sum_eq_add ⟨p, hp⟩ ⟨q, hq⟩ (fun e => hpq (congrArg Subtype.val e))
    (fun z hz => if_neg fun hm => ?_), if_pos ((hlegs p).mpr (Or.inl rfl)),
    if_pos ((hlegs q).mpr (Or.inr (Or.inl rfl)))] at hlink
  rcases (hlegs _).mp hm with e | e | e
  · exact hz.1 (Subtype.ext e)
  · exact hz.2 (Subtype.ext e)
  · exact z.2 e

/-- The exchange at slot `2` of the vertex. -/
theorem of_withGraph_conj_swap_two (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.circledAsterisk) {a b : F.L} (hab : a ≠ b)
    (hlegs : ∀ l, l ∈ F.legs s ↔ l = a ∨ l = b) {v : F.V}
    (hb : F.graph.pair (Sum.inr b) = Sum.inl (v, 0))
    (h : (F.graph.conj (Equiv.swap (Sum.inr a) (Sum.inl (v, 2)))).LegLinked) :
    of k κ (F.withGraph _ h) = - of k κ F := by
  let H := F.unfuse b v hb
  have hmem : ∀ z : Option F.L, z ∈ (F.legs s).flatMap (F.unfuseLegs b) ↔
      z = some a ∨ z = some b ∨ z = none := fun z => by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hz⟩
      rw [mem_unfuseLegs] at hz
      rcases hz with rfl | ⟨rfl, rfl⟩
      · rcases (hlegs l).mp hl with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, (hlegs a).mpr (Or.inl rfl), (mem_unfuseLegs F).mpr (Or.inl rfl)⟩
      · exact ⟨b, (hlegs b).mpr (Or.inr rfl), (mem_unfuseLegs F).mpr (Or.inl rfl)⟩
      · exact ⟨b, (hlegs b).mpr (Or.inr rfl), (mem_unfuseLegs F).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have h1 := of_fuse_add_of_fuse (k := k) (κ := κ) H hs (p := some a) (q := some b) (ℓ := none)
    (fun e => hab (Option.some_injective _ e)) (Option.some_ne_none a) (Option.some_ne_none b) hmem
  rw [← of_iso (k := k) (unfuse_fuse_iso (κ := κ) hb)] at h1
  refine Eq.trans (of_iso ?_) (eq_neg_of_add_eq_zero_left h1)
  let g : {l : Option F.L // l ≠ none} ≃ F.L := (unfuseLegEquiv F).trans (Equiv.swap a b)
  have hj : ∀ x : HalfEdge {u : F.V // u ≠ v} (Option F.L),
      halfEdgeEquiv (Equiv.optionSubtypeNe v) g
        (fuseEquiv (some a) none (Option.some_ne_none a) (Sum.inl x)) =
          Equiv.swap (Sum.inr a) (Sum.inl (v, 2)) (unfuseEmb v b x) := by
    rintro (⟨u, i⟩ | _ | l)
    · rw [fuseEquiv_inl_inl]
      refine (Equiv.swap_apply_of_ne_of_ne (by simp) ?_).symm
      intro e
      exact u.2 (congrArg Prod.fst (Sum.inl_injective e))
    · rw [fuseEquiv_inl_inr_right]
      refine Eq.trans ?_ (Equiv.swap_apply_of_ne_of_ne (by simp [unfuseEmb])
        (by simp [unfuseEmb])).symm
      change Sum.inl (Equiv.optionSubtypeNe v none, (1 : Fin 3)) = Sum.inl (v, 1)
      rw [Equiv.optionSubtypeNe_none]
    · by_cases hl : l = a
      · subst hl
        rw [fuseEquiv_inl_inr_left]
        change Sum.inl (Equiv.optionSubtypeNe v none, (2 : Fin 3)) = _
        rw [Equiv.optionSubtypeNe_none]
        simp [unfuseEmb, hab]
      · rw [fuseEquiv_inl_inr_of_ne (some a) none (Option.some_ne_none a) (Option.some_ne_none l)
          (fun e => hl (Option.some_injective _ e))]
        by_cases hl' : l = b
        · subst hl'
          simp [unfuseEmb, halfEdgeEquiv, g, unfuseLegEquiv]
        · rw [unfuseEmb, if_neg hl', Equiv.swap_apply_of_ne_of_ne
            (fun e => hl (Sum.inr_injective e)) (by simp)]
          exact congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne hl hl')
  refine Iso.of_fuse (D := H) (E := F.withGraph _ h) (Option.some_ne_none a)
    (Equiv.optionSubtypeNe v) g (fun x => ?_) ?_ (fun t => ?_)
  · refine (congrArg (F.graph.conj _).pair (hj x)).trans ((map_pair_apply _ _ _).trans ?_)
    refine Eq.trans ?_ (hj (H.graph.pair x)).symm
    exact congrArg _ (F.graph.unfuseEmb_unfuse_pair hb x).symm
  · have e : (F.graph.conj (Equiv.swap (Sum.inr a) (Sum.inl (v, 2)))).pair (Sum.inl (v, 0)) =
        Sum.inr b := by
      have e1 := map_pair_apply (Equiv.swap (Sum.inr a) (Sum.inl (v, 2))) F.graph (Sum.inl (v, 0))
      rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), ← (F.graph.pair_eq_iff.mp hb),
        Equiv.swap_apply_of_ne_of_ne (by simp [hab.symm]) (by simp)] at e1
    refine (congrArg (fun u => (F.graph.conj _).pair (Sum.inl (u, 0)))
      (Equiv.optionSubtypeNe_none v)).trans (e.trans ?_)
    exact congrArg Sum.inr (Equiv.swap_apply_left a b).symm
  · have e : (((H.fuse (some a) none (Option.some_ne_none a)).legs t).map g) =
        (F.legs t).map (Equiv.swap a b) := by
      conv_rhs => rw [← map_filterMap_flatMap_unfuseLegs (D := F) b (F.legs t)]
      rw [List.map_map]
      rfl
    refine Eq.mp (congrArg ((κ t).SameLegs (F.legs t)) e.symm) ?_
    by_cases ht : t = s
    · subst ht
      rw [hs]
      change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup (F.legs_nodup t)
        ((F.legs_nodup t).map (Equiv.swap a b).injective)).mpr fun l => ?_
      rw [List.mem_map, hlegs]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨b, (hlegs b).mpr (Or.inr rfl), Equiv.swap_apply_right _ _⟩
        · exact ⟨a, (hlegs a).mpr (Or.inl rfl), Equiv.swap_apply_left _ _⟩
      · rintro ⟨m, hm, rfl⟩
        rcases (hlegs m).mp hm with rfl | rfl
        · exact Or.inr (Equiv.swap_apply_left _ _)
        · exact Or.inl (Equiv.swap_apply_right _ _)
    · refine SiteKind.SameLegs.of_eq _ ?_
      refine ((List.map_congr_left fun l hl => ?_).trans (List.map_id _)).symm
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => F.legs_disjoint t s ht hl ((hlegs l).mpr (Or.inl e)))
        fun e => F.legs_disjoint t s ht hl ((hlegs l).mpr (Or.inr e))

section slots

variable (D : TangleDiagram S) {V : Type} [Fintype V] [DecidableEq V] {s : S}
  (hs : κ s = SiteKind.circledAsterisk) {a b : D.L} (hab : a ≠ b)
  (hlegs : ∀ l, l ∈ D.legs s ↔ l = a ∨ l = b)

include hs hab hlegs

/-- A cut moved from slot `0` to slot `2`. -/
theorem of_withGraph_cut_two {G : Diagram V D.L} (hG : G.pair (Sum.inr a) = Sum.inr b) {v : V}
    (h₀ : (G.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inr a))).LegLinked)
    (h₂ : (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inr a))).LegLinked) :
    of k κ (D.withGraph _ h₂) = of k κ (D.withGraph _ h₀) := by
  set F := D.withGraph _ h₀ with hF
  have hb : F.graph.pair (Sum.inr b) = Sum.inl (v, 0) := by
    have e := map_pair_apply (Equiv.swap (Sum.inl (v, 0)) (Sum.inr a)) G (Sum.inr a)
    rw [Equiv.swap_apply_right, hG,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hab.symm])] at e
    exact ((G.conj _).pair_eq_iff.mp e).symm
  have e : F.graph.conj (Equiv.swap (Sum.inr a) (Sum.inl (v, 2))) =
      (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inr a))).conj
        (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 2))) := by
    change (G.conj _).conj _ = _
    rw [← conj_mul, ← conj_mul]
    congr 1
    have h := Equiv.mul_swap_eq_swap_mul (Equiv.swap (Sum.inr a) (Sum.inl (v, 2)))
      (Sum.inl (v, 0) : HalfEdge V D.L) (Sum.inr a)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
    rw [h, Equiv.swap_comm (Sum.inr a)]
  have h : (F.graph.conj (Equiv.swap (Sum.inr a) (Sum.inl (v, 2)))).LegLinked := by
    rw [e]
    exact (legLinked_conj_swap_slots_iff v 0 2).mpr h₂
  have h1 := of_withGraph_conj_swap_two (k := k) F hs hab hlegs hb h
  have h2 : of k κ (F.withGraph _ h) = - of k κ (D.withGraph _ h₂) := by
    rw [← of_swapSlots (D.withGraph _ h₂) v (show (0 : Fin 3) ≠ 2 by decide)]
    exact congrArg (of k κ) (D.withGraph_congr e _ _)
  exact (neg_injective (h1.symm.trans h2)).symm

/-- A cut moved from slot `0` to another slot of the vertex. -/
theorem of_withGraph_cut_slot {G : Diagram V D.L} (hG : G.pair (Sum.inr a) = Sum.inr b) {v : V}
    (i : Fin 3) (h₀ : (G.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inr a))).LegLinked)
    (h₁ : (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inr a))).LegLinked) :
    of k κ (D.withGraph _ h₁) = of k κ (D.withGraph _ h₀) := by
  fin_cases i
  · rfl
  · have key : ∀ j j' : Fin 3,
        Equiv.swap (Sum.inl (v, (1 : Fin 3))) (Sum.inl (v, 2)) (Sum.inl (v, j)) =
          (Sum.inl (v, j') : HalfEdge V D.L) →
        ((G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).conj
          (Equiv.swap (Sum.inl (v, j')) (Sum.inr a))) =
        (G.conj (Equiv.swap (Sum.inl (v, j)) (Sum.inr a))).conj
          (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) := fun j j' hj => by
      rw [← conj_mul, ← conj_mul]
      congr 1
      have h := Equiv.mul_swap_eq_swap_mul (Equiv.swap (Sum.inl (v, (1 : Fin 3))) (Sum.inl (v, 2)))
        (Sum.inl (v, j) : HalfEdge V D.L) (Sum.inr a)
      rw [hj, Equiv.swap_apply_of_ne_of_ne (x := Sum.inr a) (by simp) (by simp)] at h
      exact h.symm
    have e0 := key 0 0 (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
    have e2 := key 1 2 (Equiv.swap_apply_left _ _)
    have hG' : (G.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).pair (Sum.inr a) =
        Sum.inr b := by
      have e := map_pair_apply (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) G (Sum.inr a)
      rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), hG,
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at e
    have h0' := e0 ▸ (legLinked_conj_swap_slots_iff v 1 2).mpr h₀
    have h2' := e2 ▸ (legLinked_conj_swap_slots_iff v 1 2).mpr h₁
    have h := of_withGraph_cut_two (k := k) D hs hab hlegs hG' h0' h2'
    have f0 : of k κ (D.withGraph _ h0') = - of k κ (D.withGraph _ h₀) := by
      rw [← of_swapSlots (D.withGraph _ h₀) v (show (1 : Fin 3) ≠ 2 by decide)]
      exact congrArg (of k κ) (D.withGraph_congr e0 _ _)
    have f2 : of k κ (D.withGraph _ h2') = - of k κ (D.withGraph _ h₁) := by
      rw [← of_swapSlots (D.withGraph _ h₁) v (show (1 : Fin 3) ≠ 2 by decide)]
      exact congrArg (of k κ) (D.withGraph_congr e2 _ _)
    exact neg_injective (f2.symm.trans (h.trans f0))
  · exact of_withGraph_cut_two D hs hab hlegs hG h₀ h₁

end slots

end TangleSpace

end Jacobi

end
