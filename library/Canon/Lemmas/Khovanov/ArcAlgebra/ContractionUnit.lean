import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionSurface
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceCoeff

/-!
# The unit and the degree of the contraction cobordisms

Contracting against a matching closed by its own mirror image, with the label `1` on all of its
circles, changes nothing, and the matrices of contractions and saddles are homogeneous.
-/

noncomputable section

open TangleB Finset EdgeProduct
open scoped Classical

namespace KhovanovArc

variable {m n : ℕ} {D : PD (2 * n) (2 * m)}

/-- A surface in which the labelled circles lead to discs acts as the identity. -/
theorem surfaceCoeff_eq_ite {E X K : Type*} [Fintype E] [Fintype X] [DecidableEq E]
    [DecidableEq X] [Fintype K] [DecidableEq K] {ι : E ⊕ X → K} {ο : X → K} {s : K → ℕ}
    (S : Presentation ι ο s) (hο : Function.Bijective ο) (hι : ∀ x, ι (Sum.inr x) = ο x)
    (hs : ∀ k, s k ≤ (univ.filter fun e => ι (Sum.inl e) = k).card) (ℓ ℓ' : X → Bool) :
    surfaceCoeff ι ο (genusOfSaddles ι ο s) (Sum.elim (fun _ => false) ℓ) ℓ' =
      if ℓ = ℓ' then 1 else 0 := by
  have hfib : ∀ x, (univ.filter fun y => ο y = ο x) = {x} := fun x => by
    ext y; simp [hο.1.eq_iff]
  have hsum : ∀ (p : E ⊕ X → Prop) [DecidablePred p], (univ.filter p).card =
      (univ.filter fun e => p (Sum.inl e)).card + (univ.filter fun x => p (Sum.inr x)).card :=
    fun p _ => by simp only [Finset.card_filter, Fintype.sum_sum_type]
  have hg : ∀ x, genusOfSaddles ι ο s (ο x) = 0 := fun x => by
    have h := S.two_mul_genus (ο x)
    rw [hsum fun y => ι y = ο x] at h
    simp only [hι, hfib, Finset.card_singleton] at h
    have := hs (ο x)
    omega
  rw [surfaceCoeff, ← Fintype.prod_bijective ο hο (fun x => pieceValue 0
      ((if ℓ x = true then 1 else 0) + if ℓ' x = false then 1 else 0)) _ fun x => ?_]
  · split_ifs with h
    · subst h
      exact Finset.prod_eq_one fun x _ => by cases ℓ x <;> rfl
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      revert hx
      cases ℓ x <;> cases ℓ' x <;> simp [pieceValue]
  · rw [hg, hsum fun y => ι y = ο x ∧ Sum.elim (fun _ => false) ℓ y = true]
    simp only [Sum.elim_inl, Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty,
      zero_add, Sum.elim_inr, hι, hο.1.eq_iff]
    congr 2 <;> simp [Finset.filter_eq', apply_ite Finset.card, ← Finset.filter_filter,
      Finset.filter_singleton]

/-- The smaller end of the arc of `x` over a point of the closure of the vertical flat tangle by
`x` and its mirror image. -/
def verticalLeftEnd {p : ℕ} (x : Matching p) : Point (vertical p) → Option (Fin (2 * p))
  | Sum.inl (Sum.inr w) => some (min (Sum.elim id id w) (x.partner (Sum.elim id id w)))
  | _ => none

/-- The arcs of a matching lie on different circles of its closure by its mirror image. -/
theorem eq_of_mk_top_eq {p : ℕ} (x : Matching p) {i j : Fin (2 * p)} (hi : i < x.partner i)
    (hj : j < x.partner j)
    (h : circleSetoid (vertical p) (closing (vertical p) (verticalState p) x x)
      (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inr (Sum.inr j)))) : i = j := by
  have key : ∀ u v, circleSetoid (vertical p) (closing (vertical p) (verticalState p) x x) u v →
      verticalLeftEnd x u = verticalLeftEnd x v := fun u v huv => by
    induction huv with
    | rel u v h =>
      rcases u with (u | u | u) | u <;> rcases v with (v | v | v) | v <;>
        first
          | exact u.1.elim0 | exact v.1.elim0 | exact u.elim0 | exact v.elim0 | skip
      all_goals rcases h with h | h
      all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at h
      all_goals subst h
      all_goals simp [verticalLeftEnd, x.partner_partner, min_comm]
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa [verticalLeftEnd, min_eq_left hi.le, min_eq_left hj.le] using key _ _ h

/-- There are at least as many circles of a matching closed by its mirror image over a component
as there are saddles in it. -/
theorem card_div_two_le {p : ℕ} (x : Matching p) {K : Type*} [DecidableEq K]
    {F : Fin (2 * p) → K} (hF : ∀ i, F (x.partner i) = F i)
    (τ : Circle (vertical p) (verticalState p) x x → K)
    (hτ : ∀ i, τ (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i)))) = F i) (k : K) :
    (univ.filter fun i => F i = k).card / 2 ≤ (univ.filter fun e => τ e = k).card := by
  rw [card_filter_eq_two_mul x hF, Nat.mul_div_cancel_left _ two_pos]
  refine Finset.card_le_card_of_injOn
    (fun i => (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i))) :
      Circle (vertical p) (verticalState p) x x)) (fun i hi => ?_) fun i hi j hj h => ?_
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact (hτ i).trans hi.2
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact eq_of_mk_top_eq x hi.1 hj.1 (Quotient.exact h)

/-- If the first closure adds no links, the second one gives the components. -/
theorem bijective_pieceOfSecond {f g : D.Dart → D.Dart}
    (h : ∀ p q, Linked D f p q → circleSetoid D g p q) :
    Function.Bijective (pieceOfSecond D f g) := by
  refine ⟨fun u v => Quotient.inductionOn₂ u v fun p q e => Quotient.sound ?_,
    fun k => Quotient.inductionOn k fun p => ⟨Quotient.mk _ p, rfl⟩⟩
  have e' : pieceSetoid D f g p q := Quotient.exact e
  clear e
  induction e' with
  | rel p q e => exact e.elim (h p q) fun e => Relation.EqvGen.rel _ _ e
  | refl p => exact Relation.EqvGen.refl _
  | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans p q r _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

variable (D) (s : D.State)

/-- The unit acts trivially from the left, on matrices. -/
theorem leftSurfaceCoeff_self (a : Matching n) (c : Matching m) (ℓ ℓ' : Circle D s a c → Bool) :
    leftSurfaceCoeff D s a c c (fun _ => false) ℓ ℓ' = if ℓ = ℓ' then 1 else 0 := by
  obtain ⟨S⟩ := nonempty_leftPresentation s a c c
  exact (surfaceCoeff_eq_ite S (bijective_pieceOfSecond fun p q h => Relation.EqvGen.rel _ _ h)
    (fun x => Quotient.inductionOn x fun _ => rfl)
    (card_div_two_le c (F := fun j => Quotient.mk (pieceSetoid D (closing D s a c) (closing D s a c))
      (Sum.inl (Sum.inr (Sum.inr j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
      (.rel _ _ (.inl (.inr (by rfl)))))) _ fun _ => rfl) ℓ ℓ').trans (by congr)

/-- The unit acts trivially from the right, on matrices. -/
theorem rightSurfaceCoeff_self (a : Matching n) (c : Matching m) (ℓ ℓ' : Circle D s a c → Bool) :
    rightSurfaceCoeff D s a a c ℓ (fun _ => false) ℓ' = if ℓ = ℓ' then 1 else 0 := by
  obtain ⟨S⟩ := nonempty_rightPresentation s a a c
  let S' : Presentation _ _ _ :=
    { mergeMap := S.mergeMap ∘ Sum.swap, graph := S.graph
      component_mergeMap := fun z => S.component_mergeMap z.swap
      joined_iff := S.joined_iff, surjective := S.surjective
      euler := fun w => Eq.trans (congrArg _ (Fintype.sum_equiv (Equiv.sumComm _ _) _ _
        fun _ => rfl)) (S.euler w) }
  refine Eq.trans ?_ ((surfaceCoeff_eq_ite S'
    (bijective_pieceOfSecond fun p q h => Relation.EqvGen.rel _ _ h)
    (fun x => Quotient.inductionOn x fun _ => rfl)
    (card_div_two_le a (F := fun j => Quotient.mk (pieceSetoid D (closing D s a c) (closing D s a c))
      (Sum.inl (Sum.inr (Sum.inl j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
      (.rel _ _ (.inl (.inr (by rfl)))))) _ fun _ => rfl) ℓ ℓ').trans (by congr))
  refine Eq.trans (surfaceCoeff_genusOfSaddles_comp (Equiv.sumComm _ _) _ _ _ _ _).symm ?_
  congr 1
  funext z
  rcases z with z | z <;> rfl

/-- The unit of the arc algebra acts trivially from the right, on matrices. -/
theorem leftSurfaceCoeff_vertical_self (a d : Matching m)
    (ℓ ℓ' : Circle (vertical m) (verticalState m) a d → Bool) :
    leftSurfaceCoeff (vertical m) (verticalState m) a a d ℓ (fun _ => false) ℓ' =
      if ℓ = ℓ' then 1 else 0 := by
  obtain ⟨S⟩ := nonempty_leftPresentation (D := vertical m) (verticalState m) a a d
  let S' : Presentation _ _ _ :=
    { mergeMap := S.mergeMap ∘ Sum.swap, graph := S.graph
      component_mergeMap := fun z => S.component_mergeMap z.swap
      joined_iff := S.joined_iff, surjective := S.surjective
      euler := fun w => Eq.trans (congrArg _ (Fintype.sum_equiv (Equiv.sumComm _ _) _ _
        fun _ => rfl)) (S.euler w) }
  refine Eq.trans ?_ ((surfaceCoeff_eq_ite S' (bijective_pieceOfSecond fun p q h => ?_)
    (fun x => Quotient.inductionOn x fun p => ?_)
    (card_div_two_le a (F := fun j => Quotient.mk (pieceSetoid (vertical m)
      (closing (vertical m) (verticalState m) a a) (closing (vertical m) (verticalState m) a d))
      (Sum.inl (Sum.inr (Sum.inr j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
      (.rel _ _ (.inl (.inr (by rfl)))))) _ fun _ => rfl) ℓ ℓ').trans (by congr))
  · refine Eq.trans (surfaceCoeff_genusOfSaddles_comp (Equiv.sumComm _ _) _ _ _ _ _).symm ?_
    congr 1
    funext z
    rcases z with z | z <;> rfl
  · rcases p with (p | p | p) | p <;> rcases q with (q | q | q) | q <;>
      first
        | exact p.1.elim0 | exact q.1.elim0 | exact p.elim0 | exact q.elim0 | skip
    all_goals rcases h with h | h
    all_goals simp [vertical, closing, TemperleyLiebB.idPartner] at h
    all_goals subst h
    all_goals first
      | exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      | exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      | exact Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inl p))) _
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.trans _ (Sum.inl (Sum.inr (Sum.inl (a.partner p)))) _
            (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  · rcases p with (p | p | p) | p
    · exact p.1.elim0
    · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inr (.inl rfl))))
    · rfl
    · exact p.elim0

/-- The number of saddles at the top line. -/
theorem sum_topSaddles_univ (a : Matching n) (c : Matching m) (g : D.Dart → D.Dart) :
    ∑ k, topSaddles D (closing D s a c) g k = m := by
  have h := sum_card_filter_div_two c
    (F := fun j => Quotient.mk (pieceSetoid D (closing D s a c) g) (Sum.inl (Sum.inr (Sum.inr j))))
    (fun j => Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl (.inr (by rfl))))))
    (fun _ => ()) ()
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.mul_div_cancel_left m two_pos] at h
  exact h

/-- The number of saddles at the bottom line. -/
theorem sum_bottomSaddles_univ (a : Matching n) (c : Matching m) (g : D.Dart → D.Dart) :
    ∑ k, bottomSaddles D (closing D s a c) g k = n := by
  have h := sum_card_filter_div_two a
    (F := fun i => Quotient.mk (pieceSetoid D (closing D s a c) g) (Sum.inl (Sum.inr (Sum.inl i))))
    (fun i => Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl (.inr (by rfl))))))
    (fun _ => ()) ()
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.mul_div_cancel_left n two_pos] at h
  exact h

end KhovanovArc
