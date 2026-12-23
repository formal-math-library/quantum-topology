/-
The labels of three surfaces which are glued in two orders.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SpherePairs
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Embeddings

/-!
# The labels of three surfaces glued in two orders

Three labelled surfaces are glued in two orders, in a line or in a star.  When the labels
correspond along three of the four glueings, they correspond along the fourth.

## Main results

* `FarTopology.ConformalBlocks.IsPairLabelling.assoc`,
  `FarTopology.ConformalBlocks.IsPairLabelling.assoc_symm`: surfaces in a line.
* `FarTopology.ConformalBlocks.IsPairLabelling.rightComm`: surfaces in a star.
-/

noncomputable section

open BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks.IsPairLabelling

variable {Λ : Type} [LabelSet Λ]

section Line

variable {C A B AB CA Z : Labeled Λ} {p : C.toMarkedSurface.points}
  {j a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
  {a' : CA.toMarkedSurface.points} {j' : AB.toMarkedSurface.points}
  {c₁ : _} {G : (C.toMarkedSurface.union A.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ j) c₁ CA.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface}
  {c₂ : _} {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ j') c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (CA.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a') (sumInr _ _ b) d₁ Z.toMarkedSurface}

/-- The labels of the first glueing of a line correspond when the others do. -/
theorem assoc (h : IsPairLabelling G) (k : IsPairLabelling H) (k' : IsPairLabelling H')
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y : Z.toMarkedSurface.points,
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y)) : IsPairLabelling G' := by
  refine label_eq_of_collapse (L := (C.sum AB).label) G' rfl
    ((k.label_eq j' (sumInl _ _ j) hj').trans h.label_right) fun y x e => ?_
  have hy := hcomm y
  obtain ⟨s | s, hs⟩ := x <;> rw [e] at hy <;>
    rcases k'.point_cases y with ⟨w, -, hw, hl⟩ | ⟨w, -, hw, hl⟩ <;> rw [hw] at hy
  · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
      replace hy := (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hv).symm.trans hy
    · exact hl.trans (hl'.trans (congrArg C.label (Subtype.ext (Sum.inl_injective hy))))
    · exact absurd hy Sum.inr_ne_inl
  · exact absurd hy Sum.inr_ne_inl
  · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
      replace hy := (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hv).symm.trans hy
    · exact absurd hy Sum.inl_ne_inr
    · exact hl.trans (hl'.trans (k.label_eq ⟨s, Finset.inr_mem_disjSum.1 hs⟩ (sumInl _ _ v)
        (Sum.inr_injective hy).symm).symm)
  · exact hl.trans (k.label_eq ⟨s, Finset.inr_mem_disjSum.1 hs⟩ (sumInr _ _ w)
      (Sum.inr_injective hy).symm).symm

/-- The labels of the last glueing of a line correspond when the others do. -/
theorem assoc_symm (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (ha' : G.collapse a' = Sum.inr a.1)
    (hcomm : ∀ y : Z.toMarkedSurface.points,
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y)) : IsPairLabelling H' := by
  refine label_eq_of_collapse (L := (CA.sum B).label) H' rfl
    (k.label_right.trans (congrArg LabelSet.dual (h.label_eq a' (sumInr _ _ a) ha').symm))
    fun y x e => ?_
  have hy := hcomm y
  obtain ⟨s | s, hs⟩ := x <;> rw [e] at hy <;>
    rcases h'.point_cases y with ⟨w, -, hw, hl⟩ | ⟨w, -, hw, hl⟩ <;> rw [hw] at hy
  · rcases h.point_cases ⟨s, Finset.inl_mem_disjSum.1 hs⟩ with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
      replace hy := (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hv).symm.trans hy
    · exact hl.trans ((congrArg C.label (Subtype.ext (Sum.inl_injective hy))).symm.trans hl'.symm)
    · exact absurd hy Sum.inr_ne_inl
  · rcases h.point_cases ⟨s, Finset.inl_mem_disjSum.1 hs⟩ with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
      replace hy := (congrArg (Equiv.sumAssoc _ _ _ ∘ Sum.inl) hv).symm.trans hy
    · exact absurd hy Sum.inl_ne_inr
    · exact hl.trans ((k.label_eq w (sumInl _ _ v) (Sum.inr_injective hy).symm).trans hl'.symm)
  · exact absurd hy Sum.inr_ne_inl
  · exact hl.trans (k.label_eq w (sumInr _ _ ⟨s, Finset.inr_mem_disjSum.1 hs⟩)
      (Sum.inr_injective hy).symm)

end Line

section Star

variable {A B C AB AC Z : Labeled Λ} {p q : A.toMarkedSurface.points}
  {b : B.toMarkedSurface.points} {c : C.toMarkedSurface.points}
  {q' : AB.toMarkedSurface.points} {p' : AC.toMarkedSurface.points}
  {c₁ : _} {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ b) c₁ AB.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union C.toMarkedSurface).Glueing
    (sumInl _ _ q) (sumInr _ _ c) d AC.toMarkedSurface}
  {c₂ : _} {G' : (AC.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p') (sumInr _ _ b) c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (AB.toMarkedSurface.union C.toMarkedSurface).Glueing
    (sumInl _ _ q') (sumInr _ _ c) d₁ Z.toMarkedSurface}

/-- The labels of the last glueing of a star correspond when the others do. -/
theorem rightComm (h : IsPairLabelling G) (k : IsPairLabelling H) (k' : IsPairLabelling H')
    (hp' : H.collapse p' = Sum.inl p.1)
    (hcomm : ∀ y : Z.toMarkedSurface.points,
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
          (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map H.collapse id (G'.collapse y)) : IsPairLabelling G' := by
  refine label_eq_of_collapse (L := (AC.sum B).label) G' rfl
    (h.label_right.trans (congrArg LabelSet.dual (k.label_eq p' (sumInl _ _ p) hp').symm))
    fun y x e => ?_
  have hy := hcomm y
  obtain ⟨s | s, hs⟩ := x <;> rw [e] at hy <;>
    rcases k'.point_cases y with ⟨w, -, hw, hl⟩ | ⟨w, -, hw, hl⟩ <;> rw [hw] at hy
  · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
      replace hy := (congrArg (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) hv).symm.trans hy
    · exact hl.trans (hl'.trans (k.label_eq ⟨s, Finset.inl_mem_disjSum.1 hs⟩ (sumInl _ _ v)
        (Sum.inl_injective hy).symm).symm)
    · exact absurd hy Sum.inr_ne_inl
  · exact hl.trans (k.label_eq ⟨s, Finset.inl_mem_disjSum.1 hs⟩ (sumInr _ _ w)
      (Sum.inl_injective hy).symm).symm
  · rcases h.point_cases w with ⟨v, -, hv, hl'⟩ | ⟨v, -, hv, hl'⟩ <;>
      replace hy := (congrArg (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) hv).symm.trans hy
    · exact absurd hy Sum.inl_ne_inr
    · exact hl.trans (hl'.trans (congrArg B.label (Subtype.ext (Sum.inr_injective hy))))
  · exact absurd hy Sum.inl_ne_inr

end Star

end FarTopology.ConformalBlocks.IsPairLabelling

end
