import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict

/-!
# Sites that are components of a skeleton or labels

The sites of a space of mixed Jacobi diagrams form a sum `X ⊕ Y`: the components of the skeleton
and the labels of the free legs. This file gives the partial inverses of the two inclusions, so
that diagrams on `X` or on `Y` can be read as diagrams on `X ⊕ Y`, and shows that the passage to
a larger set of sites is onto when every site is reached. It also shows that the link relations
cost nothing among the open diagrams, and that two chords stacked in either order on three
circles are one diagram.
-/

noncomputable section

namespace Jacobi

open Function

/-- The left projection of a sum is a partial inverse of the left inclusion. -/
theorem isPartialInv_inl (X Y : Type) :
    IsPartialInv (Sum.inl : X → X ⊕ Y) Sum.getLeft? :=
  fun _ _ => Sum.getLeft?_eq_some_iff.trans eq_comm

/-- The right projection of a sum is a partial inverse of the right inclusion. -/
theorem isPartialInv_inr (X Y : Type) :
    IsPartialInv (Sum.inr : Y → X ⊕ Y) Sum.getRight? :=
  fun _ _ => Sum.getRight?_eq_some_iff.trans eq_comm

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S T : Type} (κT : T → SiteKind) (κ : S → SiteKind)
  {e : T → S} {r : S → Option T} (hκ : ∀ t, κ (e t) = κT t)

/-- When every site is reached, the projection onto the diagrams on the smaller set of sites is
also a right inverse of the passage to the larger set. -/
theorem embedSites_restrictSites (h : IsPartialInv e r) (he : Surjective e)
    (x : TangleSpace k κ) :
    embedSites k κT κ h hκ (restrictSites k κT κ h.injective hκ x) = x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    have hD : ∀ l, ∃ t, l ∈ D.legs (e t) := fun l => by
      obtain ⟨s, hs⟩ := D.legs_cover l
      obtain ⟨t, rfl⟩ := he s
      exact ⟨t, hs⟩
    rw [restrictSites_of, dif_pos hD, embedSites_of]
    refine of_iso (k := k) (κ := κ)
      (Iso.of_pair (D := D) (E := (D.restrictSites h.injective hD).embedSites h)
        (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun s => SiteKind.SameLegs.of_eq _ ?_)
    · have hx : ∀ z : HalfEdge D.V D.L,
          halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) z = z := fun z => by
        rcases z with ⟨v, i⟩ | l <;> rfl
      change D.graph.pair (halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) x) =
        halfEdgeEquiv (Equiv.refl D.V) (Equiv.refl D.L) (D.graph.pair x)
      rw [hx, hx]
    · obtain ⟨t, rfl⟩ := he s
      change (r (e t)).elim [] (fun t => D.legs (e t)) = (D.legs (e t)).map (Equiv.refl D.L)
      rw [(h t (e t)).mpr rfl]
      exact (List.map_id _).symm
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

/-- The passage to a set of sites all of which are reached is a bijection. -/
theorem embedSites_bijective (h : IsPartialInv e r) (he : Surjective e) :
    Bijective (embedSites k κT κ h hκ) :=
  ⟨embedSites_injective k κT κ hκ h,
    fun x => ⟨_, embedSites_restrictSites k κT κ hκ h he x⟩⟩

/-- The map from the diagrams with free legs of one colour that carries link relations back to
the open diagrams: it sends the class of each diagram to its class. It is well defined because
the link relations already hold among the open diagrams, where the diagrams in which a leg is
merged into each of the other legs add up to zero. -/
def unlinkOpen [Invertible (2 : k)] :
    TangleSpace k (fun _ : Unit => SiteKind.circledAsterisk) →ₗ[k] OpenSpace k :=
  lift (fun D => of k (fun _ : Unit => SiteKind.asterisk) D)
    (fun _ _ hDE => of_iso (by
      obtain ⟨f, g, hg, hl⟩ := hDE
      exact ⟨f, g, hg, fun s => hl s⟩))
    (fun D v _ _ hij => of_swapSlots D v hij)
    (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> cases hs)
    (fun D _ ℓ _ _ => by
      classical
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        (sum_fuse_eq_zero (k := k) (κ := fun _ : Unit => SiteKind.asterisk) D ℓ Set.univ
          fun _ _ _ _ => Set.mem_univ _)
      rw [if_pos (D.mem_legs_unit v.1), if_pos (Set.mem_univ _)])

/-- The map back to the open diagrams sends the class of a diagram to its class. -/
theorem unlinkOpen_of [Invertible (2 : k)] (D : TangleDiagram Unit) :
    unlinkOpen k (of k _ D) = of k _ D :=
  lift_of _ _ _ _ _ _ D

/-- Imposing the link relations on the open diagrams changes nothing: the quotient map from the
open diagrams to the diagrams with one colour of free legs that carries link relations is a
bijection. -/
theorem toLinked_open_bijective [Invertible (2 : k)] :
    Bijective (toLinked (k := k) (fun _ : Unit => SiteKind.asterisk)
      (fun _ : Unit => SiteKind.circledAsterisk) fun _ => Or.inr ⟨rfl, rfl⟩) := by
  refine ⟨LeftInverse.injective (g := unlinkOpen k) fun x => ?_,
    RightInverse.surjective (g := unlinkOpen k) fun x => ?_⟩
  · induction x using induction_on with
    | h0 => simp
    | hof D => rw [toLinked_of, unlinkOpen_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul a x hx => simp only [map_smul, hx]
  · induction x using induction_on with
    | h0 => simp
    | hof D => rw [unlinkOpen_of, toLinked_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul a x hx => simp only [map_smul, hx]

end TangleSpace

namespace SmallDiagram

open TangleDiagram

/-- On three circles, the chord `0 — 1` followed by the chord `1 — 2` and the same chords in the
other order are identified: the exchange of the two chords carries the first to the second, the
two legs on the middle circle being met in the same cyclic order. -/
theorem iso_stack_chord_circle :
    Iso (fun _ : Fin 3 => SiteKind.circle)
      ((strandChord (0 : Fin 3) 1).stack (strandChord 1 2))
      ((strandChord (1 : Fin 3) 2).stack (strandChord 0 1)) := by
  refine ⟨Equiv.sumComm Empty Empty, Equiv.sumComm (Fin 2) (Fin 2), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v | v, i⟩ | l
    · exact v.elim
    · exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases s
    · exact List.IsRotated.refl _
    · exact ⟨1, rfl⟩
    · exact List.IsRotated.refl _

end SmallDiagram

end Jacobi

end
