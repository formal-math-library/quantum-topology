import Canon.Jacobi.Algebra

/-!
# Connected sums along the components of a skeleton commute

Closed diagrams act on the diagrams with legs on several sites by connected sum along a component
of the skeleton.  The actions of two closed diagrams along two components, or along the same one,
commute.
-/

namespace Jacobi

namespace Diagram

variable {V W U L M N : Type*}

/-- The bijection that exchanges the first two of three summands. -/
private def leftComm (V W U : Type*) : V ⊕ (W ⊕ U) ≃ W ⊕ (V ⊕ U) :=
  (Equiv.sumAssoc V W U).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm V W) (Equiv.refl U)).trans (Equiv.sumAssoc W V U))

private theorem sum_left_comm (D : Diagram V L) (E : Diagram W M) (F : Diagram U N) :
    E.sum (D.sum F) = (D.sum (E.sum F)).map
      (Equiv.sumCongr (Equiv.prodCongr (leftComm V W U) (Equiv.refl (Fin 3)))
        (leftComm L M N)) := by
  set e := Equiv.sumCongr (Equiv.prodCongr (leftComm V W U) (Equiv.refl (Fin 3)))
    (leftComm L M N) with he
  have h1 (x : HalfEdge V L) : e (sumEquiv _ _ _ _ (Sum.inl x)) =
      sumEquiv _ _ _ _ (Sum.inr (sumEquiv V U L N (Sum.inl x))) := by
    rcases x with ⟨v, i⟩ | l <;> rfl
  have h2 (y : HalfEdge W M) : e (sumEquiv _ _ _ _ (Sum.inr (sumEquiv _ _ _ _ (Sum.inl y)))) =
      sumEquiv _ _ _ _ (Sum.inl y) := by
    rcases y with ⟨v, i⟩ | l <;> rfl
  have h3 (z : HalfEdge U N) : e (sumEquiv _ _ _ _ (Sum.inr (sumEquiv _ _ _ _ (Sum.inr z)))) =
      sumEquiv _ _ _ _ (Sum.inr (sumEquiv _ _ _ _ (Sum.inr z))) := by
    rcases z with ⟨v, i⟩ | l <;> rfl
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv W (V ⊕ U) M (L ⊕ N)).surjective z
  rcases z with y | z
  · rw [sum_pair_inl, ← h2 y, map_pair_apply, sum_pair_inr, sum_pair_inl, h2]
  · obtain ⟨z, rfl⟩ := (sumEquiv V U L N).surjective z
    rcases z with x | z
    · rw [sum_pair_inr, sum_pair_inl, ← h1 x, map_pair_apply, sum_pair_inl, h1]
    · rw [sum_pair_inr, sum_pair_inr, ← h3 z, map_pair_apply, sum_pair_inr, sum_pair_inr, h3]

end Diagram

namespace TangleDiagram

open Diagram in
/-- Diagrams can be inserted at two different sites in either order. -/
theorem iso_unionAt_unionAt {S : Type} [DecidableEq S] {κ : S → SiteKind} {s t : S} (h : s ≠ t)
    (D E : TangleDiagram Unit) (F : TangleDiagram S) :
    Iso κ (unionAt s D (unionAt t E F)) (unionAt t E (unionAt s D F)) := by
  refine ⟨leftComm _ _ _, leftComm _ _ _, sum_left_comm _ _ _, fun u =>
    SiteKind.SameLegs.of_eq _ ?_⟩
  have h1 (A : List D.L) (B : List E.L) (C : List F.L) (hAB : A = [] ∨ B = []) :
      B.map Sum.inl ++ (A.map Sum.inl ++ C.map Sum.inr).map Sum.inr =
        (A.map Sum.inl ++ (B.map Sum.inl ++ C.map Sum.inr).map Sum.inr).map
          (leftComm D.L E.L F.L) := by
    rcases hAB with rfl | rfl <;> simp [leftComm, Function.comp_def]
  have h2 {X Y : Type} (p : Prop) [Decidable p] (A : List X) :
      (if p then A.map Sum.inl else []) = ((if p then A else []).map Sum.inl : List (X ⊕ Y)) := by
    split_ifs <;> rfl
  simp only [unionAt, h2]
  refine h1 _ _ _ ?_
  by_cases hu : u = s
  · exact Or.inr (if_neg fun h' => h (hu ▸ h'))
  · exact Or.inl (if_neg hu)

end TangleDiagram

namespace TangleSpace

/-- **Connected sums along components commute**: the actions of two closed diagrams along two
components of the skeleton, which may be the same, commute. -/
theorem connSum_connSum_comm {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type}
    [DecidableEq S] {κ : S → SiteKind} {s t : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle) (a b : ClosedSpace k)
    (x : TangleSpace k κ) :
    connSum k κ s hs a (connSum k κ t ht b x) = connSum k κ t ht b (connSum k κ s hs a x) := by
  by_cases hst : s = t
  · subst hst
    rw [← connSum_connSum, ← connSum_connSum, connSum_comm]
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      induction x using induction_on with
      | h0 => simp
      | hof F =>
        simp only [connSum_of_of]
        exact (of_iso (TangleDiagram.iso_unionAt_unionAt hst D E F)).symm
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx]
    | hadd b c hb hc => simp only [map_add, LinearMap.add_apply, hb, hc]
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end TangleSpace

end Jacobi
