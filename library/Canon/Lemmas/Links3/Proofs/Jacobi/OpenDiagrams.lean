/-
Cabling of one interval is the official passage to parallel strands, and two open diagrams side by
side are their official disjoint union.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Jacobi.BoundaryConnectedProjection
import Canon.Jacobi.ParallelStrands
import Canon.Lemmas.FiniteTypeFoundations.Join.Cabling
import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide

/-!
# Cabling and disjoint union of Jacobi diagrams

The lemmas on the LMO functor replace the intervals of a skeleton by copies of them,
`FiniteTypeFoundations.intervalCabling`, and place two open diagrams side by side,
`FiniteTypeFoundations.sideSpace`.

* `Published3.Links.OpenDiagrams.intervalCabling_eq_parallelStrands`: on one interval, the first is
  the official `Jacobi.parallelStrands`.
* `Published3.Links.OpenDiagrams.ofOpenSpace_injective`: the open diagrams, which have a leg in
  every component, form a subspace of the official diagrams with coloured legs.
* `Published3.Links.OpenDiagrams.sideSpace_eq_iff`: on this subspace, the second is the official
  disjoint union `FiniteTypeFoundations.DiagramSpace.mulHom`, the colours of the two diagrams being
  kept apart.
-/

namespace Published3.Links.OpenDiagrams

open Jacobi FiniteTypeFoundations

/-- Cabling on one site which is an interval is the official passage to parallel strands. -/
theorem cableSpace_eq_parallelStrands (n : ℕ)
    (u : TangleSpace ℚ (fun _ : Unit => SiteKind.interval)) :
    cableSpace (κ' := fun _ => SiteKind.interval) (fun _ : Fin n => some ()) (fun _ _ _ => rfl)
      (fun _ => .inl rfl) u = parallelStrands ℚ n u := by
  induction u using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]
  | hof D =>
    refine (cableSpace_of _ _ _ D).trans (Eq.trans ?_ (TangleSpace.lift_of _ _ _ _ _ _ D).symm)
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [cableTerm_eq _ _ D (g := g) fun l => rfl]
    rfl

/-- **Cabling one interval is the official passage to parallel strands.**  For one interval and `n`
copies of it, the cabling is the map that replaces a strand by `n` parallel strands. -/
theorem intervalCabling_eq_parallelStrands (n : ℕ)
    (u : TangleSpace ℚ (fun _ : Unit => SiteKind.interval)) :
    intervalCabling (fun _ : Fin n => some ()) u = parallelStrands ℚ n u :=
  cableSpace_eq_parallelStrands n u

/-- The diagram with coloured legs of a graph every component of which has a leg. -/
def leggedDiagram {X : Type} (D : ListedDiagram (Empty ⊕ X)) (h : D.IsBoundaryConnected) :
    TangleDiagram X where
  V := D.V
  L := D.L
  graph := D.graph
  legs x := D.legs (Sum.inr x)
  legs_nodup x := D.legs_nodup _
  legs_disjoint x y hxy := D.legs_disjoint _ _ fun e => hxy (Sum.inr_injective e)
  legs_cover l := by
    obtain ⟨e | x, hx⟩ := D.legs_cover l
    · exact e.elim
    · exact ⟨x, hx⟩
  linked_leg := h

open Classical in
/-- The map that forgets the diagrams with a component without legs: it sends every other diagram
with coloured legs to the same open diagram. -/
noncomputable def leggedPart (X : Type) :
    DiagramSpace ℚ X →ₗ[ℚ] TangleSpace ℚ (fun _ : X => SiteKind.asterisk) :=
  BasedSpace.lift ℚ (Empty.elim : Empty → Bool) X
    (fun D => if h : D.IsBoundaryConnected then TangleSpace.of ℚ _ (leggedDiagram D h) else 0)
    (fun D E h => by
      obtain ⟨f, g, hG, -, hl⟩ := h
      have h1 : E.IsBoundaryConnected ↔ D.IsBoundaryConnected := by
        unfold ListedDiagram.IsBoundaryConnected
        rw [hG]
        exact Diagram.forall_exists_linked_map_iff D.graph f g
      by_cases hD : D.IsBoundaryConnected
      · rw [dif_pos hD, dif_pos (h1.2 hD)]
        exact TangleSpace.of_iso ⟨f, g, hG, fun x => hl x⟩
      · rw [dif_neg hD, dif_neg (mt h1.1 hD)])
    (fun D v i j hij => by
      have h1 : (D.swapSlots v i j).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_swapSlots_iff D v i j
      by_cases hD : D.IsBoundaryConnected
      · rw [dif_pos hD, dif_pos (h1.2 hD)]
        exact TangleSpace.of_swapSlots (leggedDiagram D hD) v hij
      · rw [dif_neg hD, dif_neg (mt h1.1 hD), neg_zero])
    (fun D v w hvw hD => by
      have h1 : (D.ihxH v w).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_ihxH_iff D hD
      have h2 : (D.ihxX v w).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_ihxX_iff D hD
      by_cases h : D.IsBoundaryConnected
      · rw [dif_pos h, dif_pos (h1.2 h), dif_pos (h2.2 h)]
        let T := leggedDiagram D h
        have e1 : TangleSpace.of ℚ (fun _ : X => SiteKind.asterisk)
            (leggedDiagram (D.ihxH v w) (h1.2 h)) =
              TangleSpace.of ℚ _ (T.ihxSwap v w 2 hD (by decide)) :=
          (TangleSpace.of_swapSlots ((T.ihxSwap v w 2 hD (by decide)).swapSlots v 1 2) w
            (by decide)).trans ((congrArg Neg.neg (TangleSpace.of_swapSlots
              (T.ihxSwap v w 2 hD (by decide)) v (by decide))).trans (neg_neg _))
        have e2 : TangleSpace.of ℚ (fun _ : X => SiteKind.asterisk)
            (leggedDiagram (D.ihxX v w) (h2.2 h)) =
              -TangleSpace.of ℚ _ (T.ihxSwap v w 1 hD (by decide)) :=
          TangleSpace.of_swapSlots (T.ihxSwap v w 1 hD (by decide)) w (by decide)
        rw [e1, e2, sub_neg_eq_add, add_comm]
        exact TangleSpace.of_ihx T hD hvw
      · rw [dif_neg h, dif_neg (mt h1.1 h), dif_neg (mt h2.1 h), sub_zero])
    (fun _ x => Empty.elim x)

/-- The map that forgets the diagrams with a component without legs fixes the open diagrams. -/
theorem leggedPart_ofOpenSpace {X : Type} (x : TangleSpace ℚ (fun _ : X => SiteKind.asterisk)) :
    leggedPart X (ofOpenSpace X x) = x := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]
  | hof D =>
    rw [ofOpenSpace_of, DiagramSpace.of_eq]
    refine (BasedSpace.lift_of _ _ _ _ _ _).trans ((dif_pos D.linked_leg).trans ?_)
    refine TangleSpace.of_iso (D := D) ⟨Equiv.refl _, Equiv.refl _, ?_, fun x => ?_⟩
    · exact (Diagram.map_refl D.graph).symm.trans (congrArg (fun e => D.graph.map e) (by
        ext a; rcases a with ⟨v, i⟩ | l <;> rfl))
    · change List.Perm _ ((D.legs x).map (Equiv.refl D.L))
      rw [show (D.legs x).map (Equiv.refl D.L) = D.legs x from List.map_id _]
      refine (List.perm_ext_iff_of_nodup
        ((DiagramSpace.ofColoured D.graph D.site).legs_nodup (Sum.inr x))
        (D.legs_nodup x)).mpr fun l => ?_
      exact (DiagramSpace.mem_ofColoured_legs D.graph D.site l x).trans
        ⟨fun h => h ▸ D.mem_legs_site l, fun h => D.site_eq_of_mem h⟩

/-- **The open diagrams are a subspace of the diagrams with coloured legs.** -/
theorem ofOpenSpace_injective (X : Type) : Function.Injective (ofOpenSpace X) :=
  Function.LeftInverse.injective leggedPart_ofOpenSpace

/-- **Side by side is the official disjoint union.**  Two open diagrams side by side are the open
diagram which, among the diagrams with coloured legs, is the official disjoint union of the two, the
colours of the first and of the second being kept apart. -/
theorem sideSpace_eq_iff {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk))
    (y : TangleSpace ℚ (fun _ : Z => SiteKind.asterisk))
    (z : TangleSpace ℚ (fun _ : Y ⊕ Z => SiteKind.asterisk)) :
    sideSpace x y = z ↔ ofOpenSpace (Y ⊕ Z) z = DiagramSpace.mulHom ℚ (Y ⊕ Z)
      (DiagramSpace.recolour ℚ Sum.inl (ofOpenSpace Y x))
      (DiagramSpace.recolour ℚ Sum.inr (ofOpenSpace Z y)) := by
  rw [← (ofOpenSpace_injective (Y ⊕ Z)).eq_iff, ofOpenSpace_sideSpace, eq_comm]
  rfl

end Published3.Links.OpenDiagrams
