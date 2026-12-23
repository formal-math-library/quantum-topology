import Canon.Lemmas.Jacobi.SplitSum
import Canon.Lemmas.Jacobi.PartSumSTU

/-!
# Split sums respect the STU relation

The split sum of a diagram for a bilinear map on the space of diagrams respects the STU
relation: a colouring of the diagram with two neighbouring legs merged is a colouring of the
diagram that gives the two legs the same colour, the part of that colour then obeys the STU
relation while the other part is the same; a colouring that gives the two legs different colours
has the same parts in the diagram and in the diagram with the two legs exchanged.

## Main statement

* `Jacobi.TangleDiagram.splitSum_stu`: split sums respect the STU relation.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind} {M : Type*} [AddCommGroup M]
  [Module k M] (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M)

/-- The summand of a split sum at a colouring: the value of the bilinear map on the classes of
the two parts when the colouring is constant along the edges, and zero otherwise. -/
def splitTerm (D : TangleDiagram S) (c : D.V ⊕ D.L → Fin 2) : M :=
  if h : D.IsNodeColoring c then
    β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) else 0

/-- A split sum is the sum of its summands over all colourings. -/
theorem splitSum_eq_sum_splitTerm (D : TangleDiagram S) :
    splitSum β D = ∑ c : D.V ⊕ D.L → Fin 2, splitTerm β D c :=
  rfl

/-- The summand at a colouring that is constant along the edges. -/
theorem splitTerm_of {D : TangleDiagram S} {c : D.V ⊕ D.L → Fin 2} (h : D.IsNodeColoring c) :
    splitTerm β D c =
      β (TangleSpace.of k κ (D.part c h 0)) (TangleSpace.of k κ (D.part c h 1)) :=
  dif_pos h

/-- The summand at a colouring that is not constant along the edges is zero. -/
theorem splitTerm_of_not {D : TangleDiagram S} {c : D.V ⊕ D.L → Fin 2}
    (h : ¬ D.IsNodeColoring c) : splitTerm β D c = 0 :=
  dif_neg h

/-- The STU relation for the summands of the split sums: a colouring of the diagram with two
legs merged is a colouring of the diagram that gives the two legs the same colour. -/
theorem splitTerm_stu (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) (c : D.V ⊕ D.L → Fin 2) :
    splitTerm β (D.fuse p q hpq) (fun a => c (fuseNode q a)) =
      splitTerm β D c - splitTerm β (D.permLegs (Equiv.swap p q)) c := by
  by_cases hc : D.IsNodeColoring c
  · have t2 : splitTerm β (D.permLegs (Equiv.swap p q)) c =
        β (TangleSpace.of k κ ((D.permLegs (Equiv.swap p q)).part c hc 0))
          (TangleSpace.of k κ ((D.permLegs (Equiv.swap p q)).part c hc 1)) := dif_pos hc
    rw [splitTerm_of β hc, t2]
    by_cases hpq' : c (Sum.inr p) = c (Sum.inr q)
    · have hc' : (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) :=
        (isNodeColoring_fuse_iff D hpq c).2 ⟨hc, hpq'⟩
      rw [splitTerm_of β hc']
      obtain ⟨i₀, hq⟩ : ∃ i₀, c (Sum.inr q) = i₀ := ⟨_, rfl⟩
      have hp : c (Sum.inr p) = i₀ := hpq'.trans hq
      have e1 : ∀ i, i ≠ i₀ →
          TangleSpace.of k κ ((D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i) =
            TangleSpace.of k κ (D.part c hc i) :=
        fun i hi => TangleSpace.of_iso (iso_part_fuse_of_ne D hpq c hc hc' i
          (fun h => hi (h.symm.trans hp)) (fun h => hi (h.symm.trans hq)))
      have e2 : ∀ i, i ≠ i₀ →
          TangleSpace.of k κ ((D.permLegs (Equiv.swap p q)).part c hc i) =
            TangleSpace.of k κ (D.part c hc i) :=
        fun i hi => TangleSpace.of_iso (iso_part_permLegs_of_ne D hl c hc i
          (Or.inl fun h => hi (h.symm.trans hp)))
      have hne : (⟨p, hp⟩ : (D.part c hc i₀).L) ≠ ⟨q, hq⟩ := fun h =>
        hpq (congrArg Subtype.val h)
      have e3 : TangleSpace.of k κ
          ((D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i₀) =
          TangleSpace.of k κ ((D.part c hc i₀).fuse ⟨p, hp⟩ ⟨q, hq⟩ hne) :=
        TangleSpace.of_iso (iso_part_fuse_of_eq D hpq c hc hc' i₀ hp hq hne)
      have e4 : TangleSpace.of k κ ((D.permLegs (Equiv.swap p q)).part c hc i₀) =
          TangleSpace.of k κ ((D.part c hc i₀).permLegs (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩)) :=
        TangleSpace.of_iso (iso_part_permLegs_of_eq D c hc i₀ hp hq)
      have hlegs : (D.part c hc i₀).legs s =
          (l₁.filterMap fun l => if h : c (Sum.inr l) = i₀ then
            some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i₀}) else none) ++
          ⟨p, hp⟩ :: ⟨q, hq⟩ :: (l₂.filterMap fun l => if h : c (Sum.inr l) = i₀ then
            some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i₀}) else none) := by
        show (D.legs s).filterMap _ = _
        rw [hl, List.filterMap_append, List.filterMap_cons_some (dif_pos hp),
          List.filterMap_cons_some (dif_pos hq)]
      have e5 := TangleSpace.of_stu (k := k) (D.part c hc i₀) hne hs hlegs
      have h01 : i₀ = 0 ∨ i₀ = 1 := by
        rcases i₀ with ⟨_ | _ | n, hn⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      rcases h01 with h0 | h0
      · subst h0
        rw [e3, e5, e4, e1 1 (by decide), e2 1 (by decide), map_sub, LinearMap.sub_apply]
      · subst h0
        rw [e3, e5, e4, e1 0 (by decide), e2 0 (by decide), map_sub]
    · have hc' : ¬ (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) := fun h =>
        hpq' ((isNodeColoring_fuse_iff D hpq c).1 h).2
      rw [splitTerm_of_not β hc']
      have e : ∀ i : Fin 2, TangleSpace.of k κ ((D.permLegs (Equiv.swap p q)).part c hc i) =
          TangleSpace.of k κ (D.part c hc i) :=
        fun i => TangleSpace.of_iso (iso_part_permLegs_of_ne D hl c hc i (by
          by_contra h
          rw [not_or, not_not, not_not] at h
          exact hpq' (h.1.trans h.2.symm)))
      rw [e 0, e 1, sub_self]
  · have t2 : splitTerm β (D.permLegs (Equiv.swap p q)) c = 0 := dif_neg hc
    have hc' : ¬ (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) := fun h =>
      hc ((isNodeColoring_fuse_iff D hpq c).1 h).1
    rw [splitTerm_of_not β hc', splitTerm_of_not β hc, t2, sub_zero]

/-- Split sums respect the STU relation. -/
theorem splitSum_stu (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    splitSum β (D.fuse p q hpq) =
      splitSum β D - splitSum β (D.permLegs (Equiv.swap p q)) := by
  have e1 : splitSum β (D.fuse p q hpq) = ∑ c : D.V ⊕ D.L → Fin 2,
      splitTerm β (D.fuse p q hpq) (fun a => c (fuseNode q a)) :=
    (Fintype.sum_equiv (((fuseNode q).arrowCongr (Equiv.refl (Fin 2))).symm) _ _
      (fun c => rfl)).symm
  have e3 : splitSum β (D.permLegs (Equiv.swap p q)) = ∑ c : D.V ⊕ D.L → Fin 2,
      splitTerm β (D.permLegs (Equiv.swap p q)) c := rfl
  rw [e1, e3, splitSum_eq_sum_splitTerm β D]
  exact (Finset.sum_congr rfl fun c _ =>
    splitTerm_stu β D s l₁ l₂ p q hpq hs hl c).trans (Finset.sum_sub_distrib _ _)

end TangleDiagram

end Jacobi

end
