import Canon.Bridge.Proofs.Virtual.GaussMovesBack
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Matrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram

/-!
# The writhe of a state of a flat diagram and the writhe of its Gauss diagram

A state of the skein inductions has a successor permutation `σ` of the visits of its crossings,
a set `S` of crossings that are really there, the others being passed without meeting, and at each
crossing the visit `o x` of the upper strand. Its Gauss diagram has one arrow for each crossing in
`S`, from the upper visit to the lower one. The sum of signs `Canon.SkeinState.stateWrithe S o` is
the writhe of this Gauss diagram.

## Main results

* `Published3.Links.exists_isStateGaussDiagram`: the Gauss diagram with an arrow at each crossing.
* `Published3.Links.writhe_eq_stateWrithe`: the writhe of the diagram that it induces on the arrows
  of some crossings.
* `Published3.Links.stateWrithe_upperVisit`: the state of an oriented link diagram.
-/

namespace Published3.Links

open Canon

variable {X : Type*}

/-- The visit at an end of an arrow: the tail is at the upper visit of the crossing, the head at the
lower one. -/
def endVisit {m : ℕ} (o : X → Bool) (e : Fin m ≃ X) : Fin m × Bool ≃ X × Bool where
  toFun x := (e x.1, xor x.2 (o (e x.1)))
  invFun v := (e.symm v.1, xor v.2 (o v.1))
  left_inv x := by simp
  right_inv v := by simp

/-- `G` is the Gauss diagram of the flat diagram with successor `σ` and upper visits `o`, with the
arrow `a` at the crossing `e a`: the next end of an arrow is at the next visit, every circle is
passed by a visit, and an arrow is positive when the visit of the strand that runs east is the upper
one. -/
structure IsStateGaussDiagram {n : ℕ} (σ : Equiv.Perm (X × Bool)) (o : X → Bool)
    (G : GaussDiagramB n) (e : Fin G.arrows ≃ X) : Prop where
  next : ∀ x, endVisit o e (G.next x) = σ (endVisit o e x)
  circle_ne_nil : ∀ i, G.circle i ≠ Cycle.nil
  sign : ∀ a, G.sign a = if o (e a) = false then 1 else -1

/-- The Gauss diagram of a state, from one that is given by a successor map. -/
theorem exists_isStateGaussDiagram_of_toSuccessor {n : ℕ} {σ : Equiv.Perm (X × Bool)}
    {o : X → Bool} (H : Canon.GaussDiagram) (h : H.numCircles = n) (h0 : H.numEmptyCircles = 0)
    (e : Fin H.numArrows ≃ X)
    (hnext : ∀ x, endVisit o e (GaussDiagramB.endFlip _ (H.next x)) =
      σ (endVisit o e (GaussDiagramB.endFlip _ x)))
    (hsign : ∀ a, H.isPositive a = !o (e a)) :
    ∃ (G : GaussDiagramB n) (e : Fin G.arrows ≃ X), IsStateGaussDiagram σ o G e := by
  obtain ⟨G, rfl⟩ := GaussDiagramB.exists_toSuccessor_eq H h
  refine ⟨G, e, fun x => ?_, fun i hi => ?_, fun a => ?_⟩
  · have hx := hnext (GaussDiagramB.endFlip _ x)
    rw [G.toSuccessor_next] at hx
    simpa using hx
  · have hm : i ∈ Finset.univ.filter fun i => (G.circle i).length = 0 := by simp [hi]
    exact (Finset.card_pos.2 ⟨i, hm⟩).ne' h0
  · have ha := hsign a
    have hp := G.toSuccessor_isPositive a
    rw [ha] at hp
    rcases Int.units_eq_one_or (G.sign a) with hs | hs <;> cases ho : o (e a) <;> simp_all

/-- Every successor permutation with a choice of upper visits has a Gauss diagram, whose circles are
the cycles of the permutation. -/
theorem exists_isStateGaussDiagram [Fintype X] (σ : Equiv.Perm (X × Bool)) (o : X → Bool) :
    ∃ (G : GaussDiagramB (SkeinState.numCycles σ)) (e : Fin G.arrows ≃ X),
      IsStateGaussDiagram σ o G e := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let f : Fin (Fintype.card X) × Bool ≃ X × Bool := (GaussDiagramB.endFlip _).trans (endVisit o e)
  let H : Canon.GaussDiagram := ⟨Fintype.card X, 0, f.symm.permCongr σ, fun a => !o (e a)⟩
  refine exists_isStateGaussDiagram_of_toSuccessor H ?_ rfl e (fun x => ?_) fun a => rfl
  · rw [Canon.GaussDiagram.numCircles_eq_card_quotient]
    refine Nat.card_congr (Quotient.congr f fun x y => ?_)
    have hsemi : ∀ k, f (H.next^[k] x) = (σ ^ k) (f x) := fun k => by
      rw [Equiv.Perm.coe_pow]
      exact (Function.Semiconj.iterate_right (f := f) (ga := H.next) (gb := σ)
        (fun z => f.apply_symm_apply _) k) x
    rw [Canon.GaussDiagram.circleSetoid_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hsemi k).symm⟩
    · intro h
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
      exact ⟨k, f.injective ((hsemi k).trans hk)⟩
  · exact f.apply_symm_apply _

variable {n : ℕ} {σ : Equiv.Perm (X × Bool)} {o : X → Bool}

/-- The writhe of a state with the set `S` of crossings is the writhe of its Gauss diagram, which is
induced on the arrows of the crossings in `S`. -/
theorem writhe_eq_stateWrithe [DecidableEq X] {G H : GaussDiagramB n} {e : Fin G.arrows ≃ X}
    (h : IsStateGaussDiagram σ o G e) {ι : Fin H.arrows → Fin G.arrows}
    (hH : GaussDiagramB.IsSubdiagram H G ι) {S : Finset X} (hS : ∀ x, x ∈ S ↔ ∃ a, e (ι a) = x) :
    SkeinState.stateWrithe S o = H.writhe := by
  have hinj : Function.Injective fun a => e (ι a) := e.injective.comp hH.1
  obtain rfl : S = Finset.univ.image fun a => e (ι a) := by
    ext x
    simp [hS]
  rw [SkeinState.stateWrithe, Finset.sum_image fun a _ b _ hab => hinj hab]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hH.2.2, h.sign, SkeinState.crossingSign]
  cases o (e (ι a)) <;> simp

/-- The writhe of the state of an oriented link diagram, with all its crossings, is the writhe of
the Gauss diagram of the link diagram. -/
theorem stateWrithe_upperVisit (D : Canon.LinkDiagram) {G : GaussDiagramB n}
    (hG : G.toSuccessor = D.gaussDiagram) :
    SkeinState.stateWrithe Finset.univ D.upperVisit = G.writhe := by
  refine Eq.trans ?_ ((congrArg (fun H : Canon.GaussDiagram => ∑ a, H.sign a) hG).symm.trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    show (if (!D.isPositive c) = true then (-1 : ℤ) else 1) = if D.isPositive c then 1 else -1
    cases D.isPositive c <;> rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    rcases Int.units_eq_one_or (G.sign a) with hs | hs <;> simp [Canon.GaussDiagram.sign, hs]

end Published3.Links
