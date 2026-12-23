/-
Chord diagrams across the components of a skeleton are not one-term relations.
-/
import Canon.Kontsevich.SliceSpace
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Counting the chord diagrams across the components

A Jacobi diagram on a skeleton is a chord diagram across the components when it has no trivalent
vertex and none of its edges joins two legs of one component. Giving such a diagram a weight that
depends only on the numbers of its legs on the components, and every other diagram the weight
zero, respects the relations of the space of diagrams and kills the diagrams with an isolated
chord. So the classes of these diagrams are not combinations of one-term relations.

* `Kontsevich.exists_linearMap_across`: the linear form counting the chord diagrams across the
  components with a weight.
* `Kontsevich.of_notMem_oneTerm`: the class of a chord diagram across the components is not a
  combination of one-term relations.
* `Kontsevich.SliceSpace.of_ne_zero_of_across`: such a diagram on a slice of a knot is not zero
  in the space of the slice.
-/

noncomputable section

namespace Kontsevich

open SliceSpace (HasIsolatedChord oneTerm)

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace

variable {S : Type}

/-- Exchanging two legs of one component does not change which legs lie on a component. -/
theorem mem_map_swap_iff (D : TangleDiagram S) {s : S} {p q : D.L} (hp : p ∈ D.legs s)
    (hq : q ∈ D.legs s) (t : S) (x : D.L) :
    x ∈ (D.legs t).map (Equiv.swap p q) ↔ x ∈ D.legs t := by
  have hpq : p ∈ D.legs t ↔ q ∈ D.legs t := by
    by_cases hst : s = t
    · subst hst
      exact ⟨fun _ => hq, fun _ => hp⟩
    · exact ⟨fun h => absurd h (D.legs_disjoint s t hst hp),
        fun h => absurd h (D.legs_disjoint s t hst hq)⟩
  constructor
  · rintro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    by_cases hyp : y = p
    · subst hyp
      rw [Equiv.swap_apply_left]
      exact hpq.1 hy
    · by_cases hyq : y = q
      · subst hyq
        rw [Equiv.swap_apply_right]
        exact hpq.2 hy
      · rwa [Equiv.swap_apply_of_ne_of_ne hyp hyq]
  · intro h
    refine List.mem_map.2 ⟨Equiv.swap p q x, ?_, Equiv.swap_apply_self p q x⟩
    by_cases hxp : x = p
    · subst hxp
      rw [Equiv.swap_apply_left]
      exact hpq.1 h
    · by_cases hxq : x = q
      · subst hxq
        rw [Equiv.swap_apply_right]
        exact hpq.2 h
      · rwa [Equiv.swap_apply_of_ne_of_ne hxp hxq]

/-- Lists that place the legs in the same way at a site have the same length. -/
theorem _root_.Jacobi.SiteKind.SameLegs.length_eq {α : Type*} {c : SiteKind} {l l' : List α}
    (h : c.SameLegs l l') : l.length = l'.length := by
  cases c
  · exact (show l = l' from h) ▸ rfl
  · exact (List.IsRotated.perm h).length_eq
  · exact List.Perm.length_eq h
  · exact List.Perm.length_eq h

open Classical in
/-- The linear form on the space of Jacobi diagrams on a skeleton that gives a chord diagram
across the components, with no trivalent vertex and no edge joining two legs of one component,
the weight `w` of the numbers of its legs on the components, and every other diagram the weight
zero. It vanishes on the one-term relations. -/
theorem exists_linearMap_across (κ : S → SiteKind) (w : (S → ℕ) → ℂ) :
    ∃ f : TangleSpace ℂ κ →ₗ[ℂ] ℂ, (∀ x ∈ oneTerm κ, f x = 0) ∧
      ∀ D : TangleDiagram S, f (TangleSpace.of ℂ κ D) =
        if IsEmpty D.V ∧ ∀ s, ∀ p ∈ D.legs s, ∀ q ∈ D.legs s,
          D.graph.pair (Sum.inr p) ≠ Sum.inr q then w D.numLegs else 0 := by
  set g : TangleDiagram S → ℂ := fun D =>
    if IsEmpty D.V ∧ ∀ s, ∀ p ∈ D.legs s, ∀ q ∈ D.legs s,
      D.graph.pair (Sum.inr p) ≠ Sum.inr q then w D.numLegs else 0 with hg
  have hV : ∀ D : TangleDiagram S, ¬ IsEmpty D.V → g D = 0 := fun D h => if_neg fun h' => h h'.1
  have hiso : ∀ D E : TangleDiagram S, TangleDiagram.Iso κ D E → g E = g D := by
    rintro D E ⟨f, e, hgraph, hlegs⟩
    have h1 : IsEmpty E.V ↔ IsEmpty D.V := Equiv.isEmpty_congr f.symm
    have h2 : E.numLegs = D.numLegs := funext fun s => by
      change (E.legs s).length = (D.legs s).length
      rw [(hlegs s).length_eq, List.length_map]
    have h3 : (∀ s, ∀ p ∈ E.legs s, ∀ q ∈ E.legs s, E.graph.pair (Sum.inr p) ≠ Sum.inr q) ↔
        ∀ s, ∀ p ∈ D.legs s, ∀ q ∈ D.legs s, D.graph.pair (Sum.inr p) ≠ Sum.inr q := by
      have hpair : ∀ p q : D.L, E.graph.pair (Sum.inr (e p)) = Sum.inr (e q) ↔
          D.graph.pair (Sum.inr p) = Sum.inr q := by
        intro p q
        have h := Iso.pair_eq hgraph (Sum.inr p)
        change E.graph.pair (Sum.inr (e p)) = _ at h
        rw [h]
        constructor
        · intro h'
          exact (halfEdgeEquiv f e).injective h'
        · intro h'
          rw [h']
          rfl
      constructor
      · intro h s p hp q hq hpq
        exact h s (e p) (((hlegs s).mem_iff _).2 (List.mem_map_of_mem hp)) (e q)
          (((hlegs s).mem_iff _).2 (List.mem_map_of_mem hq)) ((hpair p q).2 hpq)
      · intro h s p hp q hq hpq
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 (((hlegs s).mem_iff _).1 hp)
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 (((hlegs s).mem_iff _).1 hq)
        exact h s p' hp' q' hq' ((hpair p' q').1 hpq)
    simp only [hg, h1, h2, h3]
  refine ⟨TangleSpace.lift g hiso ?_ ?_ ?_ ?_, ?_, fun D => TangleSpace.lift_of ..⟩
  · intro D v i j _
    rw [hV _ fun h => h.false (show (D.swapSlots v i j).V from v),
      hV D fun h => h.false v, neg_zero]
  · intro D v w hD _
    rw [hV D fun h => h.false v, hV _ fun h => h.false (show (D.ihxSwap v w 1 hD _).V from v),
      hV _ fun h => h.false (show (D.ihxSwap v w 2 hD _).V from v), add_zero]
  · intro D s l₁ l₂ p q hpq _ hl
    have hp : p ∈ D.legs s := by rw [hl]; simp
    have hq : q ∈ D.legs s := by rw [hl]; simp
    rw [hV _ fun h => h.false (show (D.fuse p q hpq).V from none), eq_comm, sub_eq_zero]
    have h2 : (D.permLegs (Equiv.swap p q)).numLegs = D.numLegs := funext fun t => by
      change ((D.legs t).map (Equiv.swap p q)).length = (D.legs t).length
      rw [List.length_map]
    have h3 : (∀ t, ∀ x ∈ (D.permLegs (Equiv.swap p q)).legs t,
        ∀ y ∈ (D.permLegs (Equiv.swap p q)).legs t,
          (D.permLegs (Equiv.swap p q)).graph.pair (Sum.inr x) ≠ Sum.inr y) ↔
        ∀ t, ∀ x ∈ D.legs t, ∀ y ∈ D.legs t, D.graph.pair (Sum.inr x) ≠ Sum.inr y := by
      refine forall_congr' fun t => ?_
      change (∀ x ∈ (D.legs t).map (Equiv.swap p q), ∀ y ∈ (D.legs t).map (Equiv.swap p q),
        D.graph.pair (Sum.inr x) ≠ Sum.inr y) ↔ _
      simp only [mem_map_swap_iff D hp hq]
    have h1 : IsEmpty (D.permLegs (Equiv.swap p q)).V ↔ IsEmpty D.V := Iff.rfl
    simp only [hg, h1, h2, h3]
  · intro D s ℓ _ _
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs
    · exact hV _ fun h => h.false (show (D.fuse v.1 ℓ v.2).V from none)
    · rfl
  · intro x hx
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => ?_)
      (fun r x _ hx => ?_) hx
    · rintro _ ⟨D, ⟨s, l₁, u, l₂, p, q, hlegs, hpair, -⟩, rfl⟩
      rw [TangleSpace.lift_of]
      refine if_neg fun h => h.2 s p ?_ q ?_ hpair
      · rw [hlegs]; simp
      · rw [hlegs]; simp
    · rw [map_add, hx, hy, add_zero]
    · rw [map_smul, hx, smul_zero]

/-- The class of a chord diagram across the components of a skeleton, with no trivalent vertex
and no edge joining two legs of one component, is not a combination of one-term relations. -/
theorem of_notMem_oneTerm (κ : S → SiteKind) {D : TangleDiagram S} (hV : IsEmpty D.V)
    (hD : ∀ s, ∀ p ∈ D.legs s, ∀ q ∈ D.legs s, D.graph.pair (Sum.inr p) ≠ Sum.inr q) :
    TangleSpace.of ℂ κ D ∉ oneTerm κ := by
  obtain ⟨f, hf, hval⟩ := exists_linearMap_across κ fun _ => 1
  intro h
  have h1 := hf _ h
  rw [hval, if_pos ⟨hV, hD⟩] at h1
  exact one_ne_zero h1

/-! ### Classes of diagrams on a slice -/

section Slice

open scoped Manifold

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}

/-- Diagrams on a slice that differ by a renaming of their vertices and legs have the same
class in the space of the slice. -/
theorem SliceSpace.of_eq_of_iso {D E : TangleDiagram (SliceSpace.Site K a b)}
    (h : TangleDiagram.Iso (SliceSpace.kind K a b) D E) :
    SliceSpace.of K a b E = SliceSpace.of K a b D :=
  congrArg (SliceSpace.mk K a b) (TangleSpace.of_iso h)

/-- A chord diagram across the arcs of a slice, with no trivalent vertex and no chord with both
ends on one arc, is not zero in the space of the slice. -/
theorem SliceSpace.of_ne_zero_of_across {D : TangleDiagram (SliceSpace.Site K a b)}
    (hV : IsEmpty D.V)
    (hD : ∀ s, ∀ p ∈ D.legs s, ∀ q ∈ D.legs s, D.graph.pair (Sum.inr p) ≠ Sum.inr q) :
    SliceSpace.of K a b D ≠ 0 := fun h =>
  of_notMem_oneTerm (SliceSpace.kind K a b) hV hD ((Submodule.Quotient.mk_eq_zero _).1 h)

/-- The empty diagram is not zero in the space of a slice. -/
theorem SliceSpace.of_empty_ne_zero : SliceSpace.of K a b (TangleDiagram.empty _) ≠ 0 :=
  SliceSpace.of_ne_zero_of_across (inferInstanceAs (IsEmpty Empty)) fun _ p => p.elim

end Slice

end Kontsevich

end
