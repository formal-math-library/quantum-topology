import Canon.Lemmas.Jacobi.Forest.Away
import Canon.Lemmas.Jacobi.Forest.WordRelations
import Canon.Lemmas.Jacobi.TreeAS

/-!
# The polarised tree map

For a colour `j`, the polarised tree map sends a Jacobi diagram `D` with free legs of `m`
colours and without cycles to

  `∑_l T_l ⊗ [D without the tree of l]`,

the sum over the legs `l` of the colour `j`: `T_l` is the Lie word, in the colours of the other
legs of its tree, read from `l`, and the second factor is the class of the other trees of `D`
modulo the diagrams with a cycle. A diagram with a cycle goes to zero. The antisymmetry and IHX
relations go to the antisymmetry of the bracket and to the Jacobi identity when they are applied
in the tree of `l`, and to themselves otherwise.

## Main definitions

* `Jacobi.TangleDiagram.without D l`: the diagram `D` without the connected component of its
  leg `l`.
* `Jacobi.Forest.polarTreeMap k m j`: the polarised tree map at the colour `j`.
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The diagram without the connected component of the leg `l`. -/
def without (D : TangleDiagram S) (l : D.L) : TangleDiagram S :=
  D.away (· = l)

end TangleDiagram

namespace Forest

open TangleDiagram TangleSpace Diagram

variable (k : Type*) [CommRing k] {m : ℕ}

/-- The term of the leg `l` in the polarised tree map: the word read from `l`, tensor the class
of the diagram without the component of `l`. -/
def polarTerm (D : TangleDiagram (Fin m)) (l : D.L) :
    FreeLieAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :=
  D.graph.word k D.site (Sum.inr l) ⊗ₜ[k]
    (cyclePart k (fun _ : Fin m => SiteKind.asterisk)).mkQ
      (of k (fun _ : Fin m => SiteKind.asterisk) (D.without l))

variable {k}

/-- Identified diagrams have the same terms at legs that correspond to each other. -/
theorem polarTerm_of_iso {D E : TangleDiagram (Fin m)} {f : D.V ≃ E.V} {g : D.L ≃ E.L}
    (hE : E.graph = D.graph.map (halfEdgeEquiv f g))
    (hl : ∀ s, ((fun _ : Fin m => SiteKind.asterisk) s).SameLegs (E.legs s) ((D.legs s).map g))
    (l : D.L) : polarTerm k E (g l) = polarTerm k D l := by
  have hcard : Fintype.card (HalfEdge E.V E.L) = Fintype.card (HalfEdge D.V D.L) :=
    Fintype.card_congr (Diagram.isoEquiv f g).symm
  have hw : E.graph.word k E.site (Sum.inr (g l)) = D.graph.word k D.site (Sum.inr l) := by
    unfold Diagram.word
    rw [hcard, hE]
    exact D.graph.lieWord_map_isoEquiv k f g D.site E.site (site_of_iso g hl) _ (Sum.inr l)
  have ha : of k (fun _ : Fin m => SiteKind.asterisk) (E.without (g l))
      = of k (fun _ : Fin m => SiteKind.asterisk) (D.without l) :=
    of_iso (iso_away_of_graph_eq hE hl (· = l) (· = g l) fun _ => g.injective.eq_iff.symm)
  unfold polarTerm
  rw [hw, ha]

/-- AS: exchanging two slots of a trivalent vertex changes the sign of the term of every
leg. -/
theorem polarTerm_swapSlots (D : TangleDiagram (Fin m)) (hD : ¬ D.graph.HasCycle) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) (l : D.L) :
    polarTerm k (D.swapSlots v i j) l = - polarTerm k D l := by
  unfold polarTerm
  by_cases h : D.graph.Linked (Sum.inl v) (Sum.inr l)
  · have hw : (D.swapSlots v i j).graph.word k (D.swapSlots v i j).site (Sum.inr l)
        = - D.graph.word k D.site (Sum.inr l) :=
      word_conj_swap_slots_of_linked hD D.site v hij h
    have ha : of k (fun _ : Fin m => SiteKind.asterisk) ((D.swapSlots v i j).without l)
        = of k (fun _ : Fin m => SiteKind.asterisk) (D.without l) :=
      of_iso (iso_away_swapSlots_of_touches D v i j ⟨l, rfl, h⟩)
    rw [hw, ha, neg_tmul]
  · have hw : (D.swapSlots v i j).graph.word k (D.swapSlots v i j).site (Sum.inr l)
        = D.graph.word k D.site (Sum.inr l) :=
      word_conj_swap_slots_of_not_linked D.graph D.site v i j h
    have ht : D.Touches (· = l) (Sum.inl v) = False :=
      eq_false fun ⟨l', hl', h'⟩ => h (hl' ▸ h')
    have ha : of k (fun _ : Fin m => SiteKind.asterisk) ((D.swapSlots v i j).without l)
        = - of k (fun _ : Fin m => SiteKind.asterisk) (D.without l) :=
      (of_iso (iso_away_swapSlots_of_not_touches D v i j ht)).trans
        (of_swapSlots (D.away (· = l)) ⟨v, ht⟩ hij)
    rw [hw, ha, map_neg, tmul_neg]

/-- IHX: the term of every leg satisfies the relation. -/
theorem polarTerm_ihx (D : TangleDiagram (Fin m)) (hD : ¬ D.graph.HasCycle) {v w : D.V}
    (hp : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) (l : D.L) :
    polarTerm k D l = polarTerm k (D.ihxSwap v w 1 hp (by decide)) l
      + polarTerm k (D.ihxSwap v w 2 hp (by decide)) l := by
  unfold polarTerm
  by_cases h : D.graph.Linked (Sum.inl v) (Sum.inr l)
  · have hw : D.graph.word k D.site (Sum.inr l)
        = (D.ihxSwap v w 1 hp (by decide)).graph.word k D.site (Sum.inr l)
          + (D.ihxSwap v w 2 hp (by decide)).graph.word k D.site (Sum.inr l) :=
      word_conj_swap_ihx_of_linked hD D.site hvw hp h
    have ha : ∀ (j : Fin 3) (hj : j ≠ 0),
        of k (fun _ : Fin m => SiteKind.asterisk) ((D.ihxSwap v w j hp hj).without l)
          = of k (fun _ : Fin m => SiteKind.asterisk) (D.without l) := fun j hj =>
      of_iso (iso_away_ihxSwap_of_touches D v w j hp hj ⟨l, rfl, h⟩)
    rw [ha 1 (by decide), ha 2 (by decide), ← add_tmul]
    exact congrArg (· ⊗ₜ[k] _) hw
  · have hw : ∀ (j : Fin 3) (hj : j ≠ 0),
        (D.ihxSwap v w j hp hj).graph.word k D.site (Sum.inr l)
          = D.graph.word k D.site (Sum.inr l) := fun j _ =>
      word_conj_swap_ihx_of_not_linked D.graph D.site hp j h
    have htv : D.Touches (· = l) (Sum.inl v) = False :=
      eq_false fun ⟨l', hl', h'⟩ => h (hl' ▸ h')
    have htw : D.Touches (· = l) (Sum.inl w) = False :=
      (touches_of_pair_eq D hp _).trans htv
    have ha : of k (fun _ : Fin m => SiteKind.asterisk) (D.without l)
        = of k (fun _ : Fin m => SiteKind.asterisk) ((D.ihxSwap v w 1 hp (by decide)).without l)
          + of k (fun _ : Fin m => SiteKind.asterisk)
            ((D.ihxSwap v w 2 hp (by decide)).without l) := by
      refine (of_ihx (D.away (· = l)) (D.away_pair_zero v w hp htv htw)
        fun e => hvw (congrArg Subtype.val e)).trans ?_
      exact congrArg₂ (· + ·)
        (of_iso (iso_away_ihxSwap_of_not_touches D v w 1 hp (by decide) htv htw)).symm
        (of_iso (iso_away_ihxSwap_of_not_touches D v w 2 hp (by decide) htv htw)).symm
    have e1 : (D.ihxSwap v w 1 hp (by decide)).graph.word k
        (D.ihxSwap v w 1 hp (by decide)).site (Sum.inr l)
          = D.graph.word k D.site (Sum.inr l) := hw 1 (by decide)
    have e2 : (D.ihxSwap v w 2 hp (by decide)).graph.word k
        (D.ihxSwap v w 2 hp (by decide)).site (Sum.inr l)
          = D.graph.word k D.site (Sum.inr l) := hw 2 (by decide)
    rw [e1, e2, ← tmul_add, ← map_add, ← ha]

variable (k)

open Classical in
/-- The polarised tree map at the colour `j`, from the space of Jacobi diagrams with free legs
of `m` colours to `L ⊗ Q`, where `L` is the free Lie algebra on the colours and `Q` the space of
diagrams modulo the diagrams with a cycle: a diagram `D` without cycles goes to the sum, over
its legs `l` of the colour `j`, of the Lie word read from `l` in the tree of `l`, tensor the
class of the other trees of `D`; a diagram with a cycle goes to zero. -/
def polarTreeMap (m : ℕ) (j : Fin m) :
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
      FreeLieAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
        cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :=
  TangleSpace.lift
    (fun D => if D.graph.HasCycle then 0 else ((D.legs j).map (polarTerm k D)).sum)
    (fun D E h => by
      obtain ⟨f, g, hE, hl⟩ := h
      have hc : E.graph.HasCycle ↔ D.graph.HasCycle := by
        rw [hE]
        exact D.graph.hasCycle_map_isoEquiv_iff f g
      by_cases hD : D.graph.HasCycle
      · rw [if_pos hD, if_pos (hc.mpr hD)]
      · rw [if_neg hD, if_neg fun h => hD (hc.mp h)]
        have hperm : (E.legs j).Perm ((D.legs j).map g) := hl j
        rw [(hperm.map _).sum_eq, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun l _ => polarTerm_of_iso hE hl l))
    (fun D v i i' hii' => by
      have hc : (D.swapSlots v i i').graph.HasCycle ↔ D.graph.HasCycle :=
        hasCycle_conj_swap_slots_iff D.graph v i i'
      by_cases hD : D.graph.HasCycle
      · rw [if_pos hD, if_pos (hc.mpr hD), neg_zero]
      · rw [if_neg hD, if_neg fun h => hD (hc.mp h), List.sum_neg, List.map_map]
        exact congrArg List.sum
          (List.map_congr_left fun l _ => polarTerm_swapSlots D hD v hii' l))
    (fun D v w hp hvw => by
      have hc : ∀ (i : Fin 3) (hi : i ≠ 0),
          (D.ihxSwap v w i hp hi).graph.HasCycle ↔ D.graph.HasCycle := fun i hi =>
        hasCycle_conj_swap_ihx_iff D.graph hvw hp hi
      by_cases hD : D.graph.HasCycle
      · rw [if_pos hD, if_pos ((hc 1 (by decide)).mpr hD), if_pos ((hc 2 (by decide)).mpr hD),
          add_zero]
      · rw [if_neg hD, if_neg fun h => hD ((hc 1 (by decide)).mp h),
          if_neg fun h => hD ((hc 2 (by decide)).mp h)]
        refine Eq.trans ?_ List.sum_map_add
        exact congrArg List.sum (List.map_congr_left fun l _ => polarTerm_ihx D hD hp hvw l))
    (fun D s l₁ l₂ p q hpq hs hl => by
      rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun D s ℓ hs hℓ => absurd hs (by decide))

variable {k}

open Classical in
/-- The value of the polarised tree map on the class of a diagram. -/
theorem polarTreeMap_of (j : Fin m) (D : TangleDiagram (Fin m)) :
    polarTreeMap k m j (of k (fun _ : Fin m => SiteKind.asterisk) D)
      = if D.graph.HasCycle then 0
        else ((D.legs j).map fun l => D.graph.word k D.site (Sum.inr l) ⊗ₜ[k]
          (cyclePart k (fun _ : Fin m => SiteKind.asterisk)).mkQ
            (of k (fun _ : Fin m => SiteKind.asterisk) (D.without l))).sum :=
  lift_of _ _ _ _ _ _ D

end Forest

end Jacobi

end
