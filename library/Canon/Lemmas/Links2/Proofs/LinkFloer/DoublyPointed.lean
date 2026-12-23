/-
The doubly pointed diagrams of the proofs as official Heegaard diagrams of knots.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.Links2.Proofs.LinkFloer.Grading

/-!
# Doubly pointed diagrams as Heegaard diagrams of links

A doubly pointed diagram of the proofs is a pointed diagram with one basepoint and a further point,
on which they ask nothing.  When the further point is off the circles and is not the basepoint it is
a Heegaard diagram of a link with one pair of basepoints, so of a knot.  Then the relative gradings
of the proofs are those of the diagram, and the equivalence of complexes up to shifts of the
gradings is the official relation of having the same filtered type.

## Main results

* `Published2.Links.DoublyPointedLink.hasSecondFamily_iff`: the diagrams of knots.
* `Published2.Links.DoublyPointedLink.isRelativeGrading_iff`: the relative gradings.
* `Published2.Links.DoublyPointedLink.areRelativelyEquivalent_iff`: the types of the complexes.
-/

open Set FloerAnalysis FloerAnalysis.Link HeegaardFloer
open Published2.LinkFloer (LinkDiagram HaveSameType)
open Published2.Links.LinkFloerDiagram

namespace Published2.Links.DoublyPointedLink

variable {P Q : DoublyPointed}

/-- With one basepoint the surface without the circles of a family is connected: a point off the
circles lies in the component of every other one. -/
theorem mem_component {D : PointedDiagram} (hk : D.k = 1) {C : Set D.Surface}
    (hC : ∀ p ∉ C, ∃! m, D.w m ∈ connectedComponentIn Cᶜ p) {p q : D.Surface} (hp : p ∉ C)
    (hq : q ∉ C) : q ∈ connectedComponentIn Cᶜ p := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨i, hi, -⟩ := hC p hp
  obtain ⟨j, hj, -⟩ := hC q hq
  rw [connectedComponentIn_eq hi, Subsingleton.elim i j, ← connectedComponentIn_eq hj]
  exact mem_connectedComponentIn hq

/-- The further point of a doubly pointed diagram is a second family of basepoints exactly when it
is off the circles and is not the basepoint. -/
theorem hasSecondFamily_iff : HasSecondFamily (ofDoublyPointed P) ↔
    P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) ∧ P.z ≠ P.D.w P.m := by
  constructor
  · intro h
    have hw := P.D.w_notMem P.m
    obtain ⟨_, h₁, -⟩ := h.lower (P.D.w P.m) fun h => hw (Or.inl h)
    obtain ⟨_, h₂, -⟩ := h.upper (P.D.w P.m) fun h => hw (Or.inr h)
    exact ⟨fun h => h.elim (connectedComponentIn_subset _ _ h₁)
        (connectedComponentIn_subset _ _ h₂),
      fun e => Sum.inl_ne_inr (h.injective (a₁ := .inl 0) (a₂ := .inr 0) e.symm)⟩
  · rintro ⟨hz, hne⟩
    refine ⟨?_, fun p hp => ⟨0, mem_component P.k_eq_one P.D.lower_component hp
      fun h => hz (Or.inl h), fun _ _ => Subsingleton.elim _ _⟩, fun p hp => ⟨0,
      mem_component P.k_eq_one P.D.upper_component hp fun h => hz (Or.inr h),
      fun _ _ => Subsingleton.elim _ _⟩⟩
    rintro (i | i) (j | j) h
    · rw [Subsingleton.elim i j]
    · exact absurd (Eq.symm h) hne
    · exact absurd h hne
    · rw [Subsingleton.elim i j]

/-- The official diagram of a knot on the same surface as a doubly pointed diagram, with the same
circles and points. -/
abbrev linkDiagram (P : DoublyPointed) (h : HasSecondFamily (ofDoublyPointed P)) : LinkDiagram :=
  numbered (ofDoublyPointed P) h

/-- It presents a knot: there is one component. -/
theorem subsingleton_component (h : HasSecondFamily (ofDoublyPointed P)) :
    Subsingleton (linkDiagram P h).Component := by
  have key : ∀ p, Quot.mk _ p = (linkDiagram P h).componentOfW (0 : Fin 1) := by
    rintro (i | i)
    · exact congrArg (linkDiagram P h).componentOfW (Subsingleton.elim (α := Fin 1) i 0)
    · refine (Quot.sound ⟨(0 : Fin 1), i, rfl, rfl, Or.inl ?_⟩).symm
      obtain ⟨hz, -⟩ := hasSecondFamily_iff.1 h
      exact mem_component P.k_eq_one P.D.lower_component (fun h => P.D.w_notMem P.m (Or.inl h))
        fun h => hz (Or.inl h)
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact (key _).trans (key _).symm

/-- The numbering of its one component. -/
def componentEquiv (h : HasSecondFamily (ofDoublyPointed P)) :
    (linkDiagram P h).Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := (linkDiagram P h).componentOfW (0 : Fin 1)
  left_inv _ := (subsingleton_component h).elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The points lie on that component. -/
theorem isDistribution (h : HasSecondFamily (ofDoublyPointed P)) :
    IsDistribution (ofDoublyPointed P) h (id : Fin 1 → Fin 1) (componentEquiv h) :=
  ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- **Relative gradings.**  The relative gradings of the proofs of a doubly pointed diagram with its
further point off the circles and different from the basepoint are the official ones of the diagram
of a knot. -/
theorem isRelativeGrading_iff (h : HasSecondFamily (ofDoublyPointed P)) {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin 1 → ℚ} :
    P.IsRelativeGrading M A ↔ (linkDiagram P h).IsRelativeGrading M fun x _ => A x 0 :=
  LinkFloerDiagram.isRelativeGrading_iff (isDistribution h)

/-- **Types.**  For diagrams that are admissible, with generators that are joined by classes of
discs and with relative gradings, the complexes are equivalent up to shifts of the gradings, in the
sense of the proofs, exactly when they have the same official filtered type. -/
theorem areRelativelyEquivalent_iff (hP : HasSecondFamily (ofDoublyPointed P))
    (vP : (ofDoublyPointed P).IsValid (id : Fin 1 → Fin 1))
    (hQ : HasSecondFamily (ofDoublyPointed Q))
    (vQ : (ofDoublyPointed Q).IsValid (id : Fin 1 → Fin 1)) (J : P.Path) (J' : Q.Path) :
    P.AreRelativelyEquivalent J Q J' ↔
      HaveSameType (linkDiagram P hP) (linkDiagram Q hQ) J J' :=
  Iff.trans ⟨fun h => ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    (haveSameType_iff (isDistribution hP) vP (isDistribution hQ) vQ J J').symm

end Published2.Links.DoublyPointedLink
