import Canon.Bridge.Proofs.Clasper.PureBraid.TreeWordMove
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Negligible

/-!
# Links that are equivalent by moves

Moves of links together with isotopies generate an equivalence relation.  In the proofs the moves
are a relation between links with any end points; the official links and isotopies are those of one
pattern of end points.  If the moves keep the end points of the arcs, then both equivalence
relations agree.  All moves of official links are of this kind.

## Main results

* `Published2.Links.ProperLink.isMoveEquivalent_iff`: for moves of the proofs, the two relations
  agree.
* `Published2.Links.ProperLink.moveEquivalent_iff`: for official moves, the two relations agree.
-/

open Clasper
open scoped Manifold ContDiff

namespace Published2.Links.ProperLink

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M} {G : Canon.ProperLink J M c a → Canon.ProperLink J M c a → Prop}

/-- Links that are equivalent by moves which keep the end points have the same end points. -/
theorem arc_fromEnd_eq_of_isMoveEquivalent
    (hG : ∀ ⦃L L'⦄, G L L' → ∀ i b, L.arc i (fromEnd b 0) = L'.arc i (fromEnd b 0))
    {L L' : Canon.ProperLink J M c a} (h : L.IsMoveEquivalent G L') (i : Fin a) (b : Bool) :
    L.arc i (fromEnd b 0) = L'.arc i (fromEnd b 0) := by
  induction h with
  | rel A B h => exact h.elim (fun h => hG h i b) fun h => Link.arc_end_eq_of_isIsotopic h i b
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Equivalence by moves**: for moves `G` of the links of the proofs that keep the end points of
the arcs, two links are equivalent by the moves exactly when the same official links are related by
the equivalence relation that the same moves and the official ambient isotopies generate. -/
theorem isMoveEquivalent_iff
    (hG : ∀ ⦃L L'⦄, G L L' → ∀ i b, L.arc i (fromEnd b 0) = L'.arc i (fromEnd b 0))
    {γ γ' : Link J M P c} {L L' : Canon.ProperLink J M c a} (h : IsSame γ L) (h' : IsSame γ' L') :
    L.IsMoveEquivalent G L' ↔ Relation.EqvGen (fun γ₁ γ₂ =>
      (∃ L₁ L₂, IsSame γ₁ L₁ ∧ IsSame γ₂ L₂ ∧ G L₁ L₂) ∨ γ₁.Equivalent γ₂) γ γ' := by
  constructor
  · intro hL
    induction hL generalizing γ γ' with
    | rel A B hAB =>
      exact .rel _ _ (hAB.imp (fun hAB => ⟨A, B, h, h', hAB⟩) (h.isIsotopic_iff h').1)
    | refl A => exact h.unique h' ▸ .refl _
    | symm A B _ ih => exact .symm _ _ (ih h' h)
    | trans A B C hAB _ ih ih' =>
      have hB : IsSame (γ.ofProperLink B fun i b =>
          (arc_fromEnd_eq_of_isMoveEquivalent hG hAB i b).symm.trans (h.arc_fromEnd i b)) B := by
        refine ⟨fun j t => ?_, fun _ _ => rfl⟩
        change B.circle j t = B.circle j _
        rw [inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      exact .trans _ _ _ (ih h hB) (ih' hB h')
  · have e {A : Canon.ProperLink J M c a} {δ : Link J M P c} (hA : IsSame δ A) :
        A.IsMoveEquivalent G δ.toProperLink := .rel _ _ (Or.inr hA.isIsotopic_toProperLink)
    intro hγ
    refine .trans _ _ _ (e h) (.trans _ _ _ ?_ (.symm _ _ (e h')))
    clear h h'
    induction hγ with
    | rel δ δ' hδ =>
      rcases hδ with ⟨A, B, hA, hB, hAB⟩ | hδ
      · exact .trans _ _ _ (.symm _ _ (e hA)) (.trans _ _ _ (.rel _ _ (Or.inl hAB)) (e hB))
      · exact .rel _ _ (Or.inr hδ.isIsotopic_toProperLink)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Equivalence by moves of official links**: two official links are related by the equivalence
relation that moves `R` and ambient isotopies generate exactly when the same links of the proofs are
equivalent by the same moves. -/
theorem moveEquivalent_iff {R : Link J M P c → Link J M P c → Prop} {γ γ' : Link J M P c}
    {L L' : Canon.ProperLink J M c a} (h : IsSame γ L) (h' : IsSame γ' L') :
    Relation.EqvGen (fun γ₁ γ₂ => R γ₁ γ₂ ∨ γ₁.Equivalent γ₂) γ γ' ↔
      L.IsMoveEquivalent (fun A B => ∃ δ δ', IsSame δ A ∧ IsSame δ' B ∧ R δ δ') L' := by
  rw [isMoveEquivalent_iff (fun A B ⟨δ, δ', hA, hB, _⟩ i b =>
    (hA.arc_fromEnd i b).trans (hB.arc_fromEnd i b).symm) h h']
  refine iff_of_eq (congrArg (fun R => Relation.EqvGen R γ γ') ?_)
  ext δ δ'
  refine or_congr ⟨fun hR => ⟨_, _, isSame_toProperLink δ, isSame_toProperLink δ', _, _,
    isSame_toProperLink δ, isSame_toProperLink δ', hR⟩, ?_⟩ Iff.rfl
  rintro ⟨A, B, hA, hB, ε, ε', hA', hB', hR⟩
  rwa [hA.unique hA', hB.unique hB']

end Published2.Links.ProperLink
