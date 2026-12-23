import Canon.Khovanov.ArcAlgebra.Algebra

/-!
# Contractions that merge circles

The contraction of `F(W(d) c)` with `F(W(c) a)` is a surface with one disc for every circle that
comes out, so a merge of circles, when one of the two closures is that of a matching with its own
mirror image.  Read in the tensor powers of the dual numbers it is then the product of the ring
`F(W(b) a)`, after the factors of the other summand are moved to the circles of `W(b) a`.
-/

noncomputable section

open TangleB Finset EdgeProduct KhovanovArc
open scoped Classical TensorProduct

namespace Published3.ArcMerge

/-- A surface with as many incoming circles as it can have merges them. -/
theorem surfaceCoeff_eq_evalAt {E X K : Type*} [Fintype E] [Fintype X] [DecidableEq E]
    [DecidableEq X] [Fintype K] [DecidableEq K] {ι : E ⊕ X → K} {ο : X → K} {s : K → ℕ}
    (S : Presentation ι ο s) (hο : Function.Bijective ο) (hι : ∀ x, ι (Sum.inr x) = ο x)
    (hs : ∀ k, s k ≤ (univ.filter fun e => ι (Sum.inl e) = k).card) {h : E → X}
    (hh : ∀ e, ο (h e) = ι (Sum.inl e)) (ℓ₁ : E → Bool) (ℓ₂ ℓ' : X → Bool) :
    surfaceCoeff ι ο (genusOfSaddles ι ο s) (Sum.elim ℓ₁ ℓ₂) ℓ' =
      LabelTensor.evalAt ℓ'
        (push ℤ (DualNumber ℤ) h (LabelTensor.pure ℓ₁) * LabelTensor.pure ℓ₂) := by
  have hcard : ∑ k, s k ≤ Fintype.card E := by
    refine (Finset.sum_le_sum fun k _ => hs k).trans (le_of_eq ?_)
    exact (Finset.card_eq_sum_card_fiberwise (f := fun e => ι (Sum.inl e)) (s := univ) (t := univ)
      fun _ _ => by simp).symm
  have hgraph : S.graph = 0 := by
    have e := S.euler fun _ => 1
    simp only [Multiset.map_const', Multiset.sum_replicate, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, nsmul_eq_mul, mul_one, Nat.cast_add] at e
    have : (S.graph.card : ℤ) ≤ 0 := by
      have h' : (∑ k, (s k : ℤ)) ≤ Fintype.card E := by exact_mod_cast hcard
      linarith
    exact Multiset.card_eq_zero.1 (by exact_mod_cast this.antisymm (by positivity))
  have hmerge : S.mergeMap = Sum.elim h id := by
    funext i
    refine hο.1 ((S.component_mergeMap i).trans ?_)
    rcases i with e | x
    · exact (hh e).symm
    · exact hι x
  rw [← S.evalAt_map_eq_surfaceCoeff, Presentation.map_apply, hgraph, prod_zero, mul_one, hmerge,
    Presentation.pure_sum, map_mul, push_push, push_push, Sum.elim_comp_inl, Sum.elim_comp_inr,
    push_id]

variable {n : ℕ}

/-- The circles of `W(b) b` as parts of those of `W(b) a`: a top end point keeps its place. -/
def topCircle (a b : Matching n) :
    Circle (vertical n) (verticalState n) b b → Circle (vertical n) (verticalState n) a b :=
  Quotient.map (toTop (vertical n)) fun _ _ h =>
    Relation.EqvGen.mono (fun _ _ => or_self_iff.1) _ _
      (toTop_piece (vertical n) (verticalState n) a b b h)

/-- The circles of `W(a) a` as parts of those of `W(b) a`: a bottom end point keeps its place. -/
def bottomCircle (a b : Matching n) :
    Circle (vertical n) (verticalState n) a a → Circle (vertical n) (verticalState n) a b :=
  Quotient.map (toBottom (vertical n)) fun _ _ h =>
    Relation.EqvGen.mono (fun _ _ => or_self_iff.1) _ _
      (toBottom_piece (vertical n) (verticalState n) a a b h)

/-- The contraction of `F(W(b) b)` with `F(W(b) a)` merges circles at the top line. -/
theorem leftSurfaceCoeff_top (a b : Matching n)
    (ℓ₁ : Circle (vertical n) (verticalState n) b b → Bool)
    (ℓ₂ ℓ' : Circle (vertical n) (verticalState n) a b → Bool) :
    leftSurfaceCoeff (vertical n) (verticalState n) a b b ℓ₁ ℓ₂ ℓ' =
      LabelTensor.evalAt ℓ' (push ℤ (DualNumber ℤ) (topCircle a b) (LabelTensor.pure ℓ₁) *
        LabelTensor.pure ℓ₂) := by
  obtain ⟨S⟩ := nonempty_leftPresentation (D := vertical n) (verticalState n) a b b
  refine Eq.trans (by congr) (surfaceCoeff_eq_evalAt S
    (bijective_pieceOfSecond fun p q h => Relation.EqvGen.rel _ _ h)
    (fun x => Quotient.inductionOn x fun _ => rfl)
    (card_div_two_le b (F := fun j => Quotient.mk (pieceSetoid (vertical n)
      (closing (vertical n) (verticalState n) a b) (closing (vertical n) (verticalState n) a b))
      (Sum.inl (Sum.inr (Sum.inr j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
      (.rel _ _ (.inl (.inr (by rfl)))))) _ fun _ => rfl)
    (fun e => Quotient.inductionOn e fun _ => rfl) ℓ₁ ℓ₂ ℓ')

/-- The contraction of `F(W(b) a)` with `F(W(a) a)` merges circles at the bottom line. -/
theorem leftSurfaceCoeff_bottom (a b : Matching n)
    (ℓ₁ : Circle (vertical n) (verticalState n) a b → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a a → Bool)
    (ℓ' : Circle (vertical n) (verticalState n) a b → Bool) :
    leftSurfaceCoeff (vertical n) (verticalState n) a a b ℓ₁ ℓ₂ ℓ' =
      LabelTensor.evalAt ℓ' (LabelTensor.pure ℓ₁ *
        push ℤ (DualNumber ℤ) (bottomCircle a b) (LabelTensor.pure ℓ₂)) := by
  obtain ⟨S⟩ := nonempty_leftPresentation (D := vertical n) (verticalState n) a a b
  let S' : Presentation _ _ _ :=
    { mergeMap := S.mergeMap ∘ Sum.swap, graph := S.graph
      component_mergeMap := fun z => S.component_mergeMap z.swap
      joined_iff := S.joined_iff, surjective := S.surjective
      euler := fun w => Eq.trans (congrArg _ (Fintype.sum_equiv (Equiv.sumComm _ _) _ _
        fun _ => rfl)) (S.euler w) }
  rw [mul_comm (LabelTensor.pure ℓ₁)]
  refine Eq.trans ?_ ((surfaceCoeff_eq_evalAt S' (bijective_pieceOfSecond fun p q h => ?_)
    (fun x => Quotient.inductionOn x fun p => ?_)
    (card_div_two_le a (F := fun j => Quotient.mk (pieceSetoid (vertical n)
      (closing (vertical n) (verticalState n) a a) (closing (vertical n) (verticalState n) a b))
      (Sum.inl (Sum.inr (Sum.inr j)))) (fun j => Quotient.sound (Relation.EqvGen.symm _ _
      (.rel _ _ (.inl (.inr (by rfl)))))) _ fun _ => rfl)
    (h := bottomCircle a b) (fun e => Quotient.inductionOn e fun p => ?_) ℓ₂ ℓ₁ ℓ').trans
      (by congr))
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
  · rcases p with (p | p | p) | p
    · exact p.1.elim0
    · rfl
    · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inr (.inl rfl))))
    · exact p.elim0

/-- A coordinate of a product in the arc algebra: the middle matching is contracted. -/
theorem mul_apply (x y : ArcAlgebra n) (a d : Matching n)
    (ℓ : Circle (vertical n) (verticalState n) a d → Bool) :
    (x * y) ⟨(a, d), ℓ⟩ = ∑ c, ∑ ℓ₁, ∑ ℓ₂, x ⟨(c, d), ℓ₁⟩ * y ⟨(a, c), ℓ₂⟩ *
      leftSurfaceCoeff (vertical n) (verticalState n) a c d ℓ₁ ℓ₂ ℓ := by
  show ∑ p, ∑ q, x p * y q * leftCoeff (vertical n) (verticalState n) p q ⟨(a, d), ℓ⟩ = _
  refine (Fintype.sum_sigma _).trans ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun c _ => (Fintype.sum_eq_single d fun d' hd => ?_).trans
      (Finset.sum_congr rfl fun ℓ₁ _ => (Fintype.sum_sigma _).trans
        ((Fintype.sum_eq_single (a, c) fun p hp => ?_).trans
          (Finset.sum_congr rfl fun ℓ₂ _ => by rw [leftCoeff_self])))))
  · refine Finset.sum_eq_zero fun ℓ₁ _ => Finset.sum_eq_zero fun q _ => ?_
    exact mul_eq_zero_of_right _ (leftCoeff_of_outer_ne _ _ _ _ _ fun h => hd h.2.symm)
  · exact Finset.sum_eq_zero fun ℓ₂ _ => mul_eq_zero_of_right _
      (dif_neg fun h => hp (Prod.ext h.2.1.symm h.1))

/-- The part of an element of the arc algebra in `F(W(b) a)`, as a tensor. -/
def tensor (b a : Matching n) (x : ArcAlgebra n) :
    ⨂[ℤ] _ : Circle (vertical n) (verticalState n) a b, DualNumber ℤ :=
  ∑ ℓ, x ⟨(a, b), ℓ⟩ • LabelTensor.pure ℓ

/-- The coefficients of that tensor are the coordinates. -/
theorem evalAt_tensor (b a : Matching n) (x : ArcAlgebra n)
    (ℓ : Circle (vertical n) (verticalState n) a b → Bool) :
    LabelTensor.evalAt ℓ (tensor b a x) = x ⟨(a, b), ℓ⟩ := by
  simp [tensor, LabelTensor.evalAt_pure, -zsmul_eq_mul]

/-- The tensor of a sum. -/
theorem tensor_add (b a : Matching n) (x y : ArcAlgebra n) :
    tensor b a (x + y) = tensor b a x + tensor b a y :=
  LabelTensor.ext_evalAt fun ℓ => by
    rw [map_add, evalAt_tensor, evalAt_tensor, evalAt_tensor]
    rfl

/-- An element of the summand `F(W(b) a)` is determined by its tensor. -/
theorem eq_of_tensor_eq {a b : Matching n} {x y : ArcAlgebra n} (hx : ∀ v, x v ≠ 0 → v.1 = (a, b))
    (hy : ∀ v, y v ≠ 0 → v.1 = (a, b)) (h : tensor b a x = tensor b a y) : x = y := by
  funext v
  by_cases hv : v.1 = (a, b)
  · obtain ⟨p, ℓ⟩ := v
    obtain rfl : p = (a, b) := hv
    exact (evalAt_tensor b a x ℓ).symm.trans ((congrArg _ h).trans (evalAt_tensor b a y ℓ))
  · exact (not_not.1 fun h' => hv (hx v h')).trans (not_not.1 fun h' => hv (hy v h')).symm

/-- Every tensor comes from an element of the summand `F(W(b) a)`. -/
theorem exists_tensor_eq (a b : Matching n)
    (t : ⨂[ℤ] _ : Circle (vertical n) (verticalState n) a b, DualNumber ℤ) :
    ∃ x : ArcAlgebra n, (∀ v, x v ≠ 0 → v.1 = (a, b)) ∧ tensor b a x = t := by
  let x : ArcAlgebra n := fun v => ∑ ℓ, if v = ⟨(a, b), ℓ⟩ then LabelTensor.evalAt ℓ t else 0
  refine ⟨x, fun v hv => ?_, LabelTensor.ext_evalAt fun ℓ => (evalAt_tensor b a x ℓ).trans ?_⟩
  · obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact congrArg Sigma.fst (of_not_not fun h => hℓ (if_neg h))
  · refine (Fintype.sum_eq_single ℓ fun ℓ' h => if_neg fun e => h ?_).trans (if_pos rfl)
    exact (eq_of_heq (Sigma.mk.inj e).2).symm

/-- The product of `F(W(b) b)` with `F(W(b) a)`, in tensors. -/
theorem tensor_mul_of_left (a b : Matching n) {x : ArcAlgebra n} (y : ArcAlgebra n)
    (hx : ∀ v, x v ≠ 0 → v.1 = (b, b)) :
    tensor b a (x * y) =
      push ℤ (DualNumber ℤ) (topCircle a b) (tensor b b x) * tensor b a y := by
  refine LabelTensor.ext_evalAt fun ℓ => ?_
  rw [evalAt_tensor, mul_apply, Fintype.sum_eq_single b fun c hc => Finset.sum_eq_zero fun ℓ₁ _ =>
    Finset.sum_eq_zero fun ℓ₂ _ => ?_]
  · simp only [tensor, map_sum, map_zsmul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      leftSurfaceCoeff_top, smul_eq_mul]
    exact Finset.sum_comm
  · have h : x ⟨(c, b), ℓ₁⟩ = 0 := by
      by_contra h
      exact hc (congrArg Prod.fst (hx _ h))
    rw [h, zero_mul, zero_mul]

/-- The product of `F(W(b) a)` with `F(W(a) a)`, in tensors. -/
theorem tensor_mul_of_right (a b : Matching n) (x : ArcAlgebra n) {y : ArcAlgebra n}
    (hy : ∀ v, y v ≠ 0 → v.1 = (a, a)) :
    tensor b a (x * y) =
      tensor b a x * push ℤ (DualNumber ℤ) (bottomCircle a b) (tensor a a y) := by
  refine LabelTensor.ext_evalAt fun ℓ => ?_
  rw [evalAt_tensor, mul_apply, Fintype.sum_eq_single a fun c hc => Finset.sum_eq_zero fun ℓ₁ _ =>
    Finset.sum_eq_zero fun ℓ₂ _ => ?_]
  · simp only [tensor, map_sum, map_zsmul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      leftSurfaceCoeff_bottom, smul_eq_mul]
    exact Finset.sum_comm
  · have h : y ⟨(a, c), ℓ₂⟩ = 0 := by
      by_contra h
      exact hc (congrArg Prod.snd (hy _ h))
    rw [h, mul_zero, zero_mul]

end Published3.ArcMerge
