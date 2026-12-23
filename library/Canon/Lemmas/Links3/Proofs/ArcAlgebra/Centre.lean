/-
The restriction maps, the compatible families and the description of the centre of the arc algebra
in the proofs are the official ones.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.CentreRing
import Canon.Published3.ArcAlgebra.Centre

/-!
# The centre of the arc algebra

The proofs describe the summand `_b(Hⁿ)_a` as the tensor power of the dual numbers over the circles
of two involutions without crossings.  The official summand is a subgroup of the arc algebra, with
the ring structure of the tensor power over the circles of the closed vertical flat tangle.  These
circles are the same, and under the resulting isomorphisms of rings the restriction maps, the
compatible families and the isomorphism with the centre agree.
-/

open KhovanovArc EdgeProduct Published3.ArcAlgebra Published3.ArcMerge
open scoped TensorProduct DualNumber Classical

noncomputable section

namespace Published3.Links.ArcAlgebra

/-- Tensor powers of the dual numbers over two families of circles in bijection. -/
def renameCircles {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) :
    (⨂[ℤ] _ : ι, ℤ[ε]) ≃ₐ[ℤ] ⨂[ℤ] _ : κ, ℤ[ε] :=
  AlgEquiv.ofAlgHom (push ℤ ℤ[ε] e) (push ℤ ℤ[ε] e.symm)
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, push_push, Equiv.self_comp_symm, push_id, AlgHom.id_apply])
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, push_push, Equiv.symm_comp_self, push_id, AlgHom.id_apply])

/-- Renaming circles keeps the coordinates. -/
theorem evalAt_renameCircles {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (ℓ : ι → Bool) (x : ⨂[ℤ] _ : ι, ℤ[ε]) :
    LabelTensor.evalAt (ℓ ∘ e.symm) (renameCircles e x) = LabelTensor.evalAt ℓ x := by
  show LabelTensor.evalAt (ℓ ∘ e.symm) (push ℤ ℤ[ε] e x) = _
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    rw [map_smul, map_smul, map_smul, LabelTensor.push_tprod_eq, LabelTensor.evalAt_tprod,
      LabelTensor.evalAt_tprod]
    refine congrArg (r • ·) (Fintype.prod_equiv e _ _ fun i => ?_).symm
    have h : (Finset.univ.filter fun j => e j = e i) = {i} := by
      ext j
      simp
    rw [h, Finset.prod_singleton, Function.comp_apply, e.symm_apply_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable {n : ℕ}

/-- The official summand `_b(Hⁿ)_a` is the summand of the proofs: the same tensor power, over the
circles of the two involutions. -/
def summandIso (b a : Matching n) : summand b a ≃+*
    _root_.ArcAlgebra.Summand ℤ ℤ[ε] b.toCrossingless a.toCrossingless :=
  (summandEquiv b a).trans (renameCircles (circleEquiv a b)).toRingEquiv

/-- The coordinate at a labelling of the image of an element in the summand of the proofs. -/
theorem evalAt_summandIso {b a : Matching n} (x : summand b a)
    (ℓ : Circle (vertical n) (verticalState n) a b → Bool) :
    LabelTensor.evalAt (ℓ ∘ (circleEquiv a b).symm) (summandIso b a x) =
      (x : ArcAlgebra n) ⟨(a, b), ℓ⟩ :=
  (evalAt_renameCircles (circleEquiv a b) ℓ (summandEquiv b a x)).trans (evalAt_summandEquiv x ℓ)

/-- The circles through top end points of the proofs and of the official version. -/
theorem circleEquiv_topCircle (a b : Matching n) :
    circleEquiv a b ∘ topCircle a b =
      CrossinglessMatching.arcCircleRight a.toCrossingless b.toCrossingless ∘ circleEquiv b b := by
  funext C
  refine Quotient.inductionOn C fun p => ?_
  rcases p with (p | p | p) | p
  · exact p.1.elim0
  · rfl
  · rfl
  · exact p.elim0

/-- The circles through bottom end points of the proofs and of the official version. -/
theorem circleEquiv_bottomCircle (a b : Matching n) :
    circleEquiv a b ∘ bottomCircle a b =
      CrossinglessMatching.arcCircleLeft a.toCrossingless b.toCrossingless ∘ circleEquiv a a := by
  funext C
  refine Quotient.inductionOn C fun p => ?_
  rcases p with (p | p | p) | p
  · exact p.1.elim0
  · rfl
  · rfl
  · exact p.elim0

/-- The restriction `x ↦ x · _b1_a` is the restriction of the proofs along the arcs of `b`. -/
theorem summandIso_restrictLeft (b a : Matching n) (x : summand b b) :
    summandIso b a (restrictLeft b a x) =
      _root_.ArcAlgebra.resRight ℤ ℤ[ε] b.toCrossingless a.toCrossingless (summandIso b b x) := by
  have h : summandEquiv b a (restrictLeft b a x) =
      push ℤ ℤ[ε] (topCircle a b) (summandEquiv b b x) :=
    (tensorEquiv_mul_of_left x 1).trans (by rw [tensorEquiv_one, mul_one]; rfl)
  show push ℤ ℤ[ε] (circleEquiv a b) (summandEquiv b a (restrictLeft b a x)) =
    push ℤ ℤ[ε] (CrossinglessMatching.arcCircleRight a.toCrossingless b.toCrossingless)
      (push ℤ ℤ[ε] (circleEquiv b b) (summandEquiv b b x))
  rw [h, push_push, push_push, circleEquiv_topCircle]

/-- The restriction `x ↦ _b1_a · x` is the restriction of the proofs along the arcs of `a`. -/
theorem summandIso_restrictRight (b a : Matching n) (x : summand a a) :
    summandIso b a (restrictRight b a x) =
      _root_.ArcAlgebra.resLeft ℤ ℤ[ε] b.toCrossingless a.toCrossingless (summandIso a a x) := by
  have h : summandEquiv b a (restrictRight b a x) =
      push ℤ ℤ[ε] (bottomCircle a b) (summandEquiv a a x) :=
    (tensorEquiv_mul_of_right 1 x).trans (by rw [tensorEquiv_one, one_mul]; rfl)
  show push ℤ ℤ[ε] (circleEquiv a b) (summandEquiv b a (restrictRight b a x)) =
    push ℤ ℤ[ε] (CrossinglessMatching.arcCircleLeft a.toCrossingless b.toCrossingless)
      (push ℤ ℤ[ε] (circleEquiv a a) (summandEquiv a a x))
  rw [h, push_push, push_push, circleEquiv_bottomCircle]

/-- The restriction maps of the proofs are the official ones: along the arcs of `a` it is the one
whose argument stands on the right, along those of `b` the one whose argument stands on the left. -/
theorem summandIso_restrict (b a : Matching n) :
    (∀ x, summandIso b a (restrictRight b a x) =
        _root_.ArcAlgebra.resLeft ℤ ℤ[ε] b.toCrossingless a.toCrossingless (summandIso a a x)) ∧
      ∀ x, summandIso b a (restrictLeft b a x) =
        _root_.ArcAlgebra.resRight ℤ ℤ[ε] b.toCrossingless a.toCrossingless (summandIso b b x) :=
  ⟨summandIso_restrictRight b a, summandIso_restrictLeft b a⟩

/-- The families of elements of the summands at one matching, of the official version and of the
proofs. -/
def familyIso (n : ℕ) : (∀ a : Matching n, summand a a) ≃+*
    ∀ a : CrossinglessMatching n, _root_.ArcAlgebra.Summand ℤ ℤ[ε] a a :=
  (RingEquiv.piCongrRight fun a : Matching n => summandIso a a).trans
    (RingEquiv.piCongrLeft (fun a => _root_.ArcAlgebra.Summand ℤ ℤ[ε] a a)
      Matching.equivCrossingless)

/-- The member at a matching of the image of a family. -/
theorem familyIso_apply (z : ∀ a : Matching n, summand a a) (a : Matching n) :
    familyIso n z a.toCrossingless = summandIso a a (z a) :=
  Equiv.piCongrLeft_apply_apply (fun a => _root_.ArcAlgebra.Summand ℤ ℤ[ε] a a)
    Matching.equivCrossingless (fun a => summandIso a a (z a)) a

/-- The official compatible families are those of the proofs. -/
theorem familyIso_mem_compatibleFamilies (z : ∀ a : Matching n, summand a a) :
    familyIso n z ∈ _root_.ArcAlgebra.compatibleFamilies ℤ ℤ[ε] n ↔
      z ∈ Published3.ArcAlgebra.compatibleFamilies n := by
  rw [_root_.ArcAlgebra.mem_compatibleFamilies]
  have key : ∀ b a : Matching n,
      _root_.ArcAlgebra.resLeft ℤ ℤ[ε] b.toCrossingless a.toCrossingless
          (familyIso n z a.toCrossingless) =
        _root_.ArcAlgebra.resRight ℤ ℤ[ε] b.toCrossingless a.toCrossingless
          (familyIso n z b.toCrossingless) ↔
      restrictLeft b a (z b) = restrictRight b a (z a) := fun b a => by
    rw [familyIso_apply, familyIso_apply, ← summandIso_restrictLeft, ← summandIso_restrictRight,
      (summandIso b a).injective.eq_iff, eq_comm]
  refine ⟨fun h b a _ => (key b a).1 (h _ _), fun h b a => ?_⟩
  obtain ⟨b, rfl⟩ := Matching.equivCrossingless.surjective b
  obtain ⟨a, rfl⟩ := Matching.equivCrossingless.surjective a
  refine (key b a).2 ?_
  by_cases hba : b = a
  · subst hba
    exact Subtype.ext ((mul_coe_one (z b)).trans (coe_one_mul (z b)).symm)
  · exact h b a hba

/-- The ring of the official compatible families is the ring of those of the proofs. -/
theorem map_compatibleFamilies (n : ℕ) :
    (Published3.ArcAlgebra.compatibleFamilies n).map (familyIso n).toRingHom =
      (_root_.ArcAlgebra.compatibleFamilies ℤ ℤ[ε] n).toSubring := by
  refine Subring.ext fun u => ⟨?_, fun h => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact (familyIso_mem_compatibleFamilies z).2 hz
  · refine ⟨(familyIso n).symm u, (familyIso_mem_compatibleFamilies _).1 ?_,
      (familyIso n).apply_symm_apply u⟩
    rw [RingEquiv.apply_symm_apply]
    exact h

/-- The coordinates at a matching with itself of the part of a central element. -/
theorem part_apply {z : ArcAlgebra n} (hz : z ∈ Subring.center (ArcAlgebra n)) (a : Matching n)
    (ℓ : Circle (vertical n) (verticalState n) a a → Bool) :
    (part a a z : ArcAlgebra n) ⟨(a, a), ℓ⟩ = z ⟨(a, a), ℓ⟩ := by
  let ev : ArcAlgebra n →+ ℤ := AddMonoidHom.mk' (fun x => x ⟨(a, a), ℓ⟩) fun _ _ => rfl
  refine Eq.trans (Eq.symm ?_) (congrArg ev (sum_diagonal_of_mem_center hz))
  refine (map_sum ev (fun c => (part c c z : ArcAlgebra n)) Finset.univ).trans
    (Fintype.sum_eq_single a fun c hc => ?_)
  by_contra h
  exact hc (congrArg Prod.fst ((part c c z).2 _ h) :).symm

section

variable {H : Type*} [Ring H] [Fintype (CrossinglessMatching n)]
  (φ : H ≃+ (Generator (vertical n) (verticalState n) → ℤ))
  (hmul : ∀ x y, φ (x * y) = leftMul (vertical n) (verticalState n) (φ x) (φ y))

/-- A ring on the basis of the arc algebra with its product is the arc algebra. -/
def arcIso : H ≃+* ArcAlgebra n where
  __ := φ
  map_mul' := hmul

/-- The compatible family of a central element in the proofs is the official one. -/
theorem centreFamily_eq (z : Subring.center H) :
    (centreFamily φ hmul z).1 =
      familyIso n (centreEquiv n (Subring.centerCongr (arcIso φ hmul) z)).1 := by
  funext a
  obtain ⟨a, rfl⟩ := Matching.equivCrossingless.surjective a
  refine Eq.trans (LabelTensor.ext_evalAt fun ℓ => ?_) (familyIso_apply _ a).symm
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ' : Circle (vertical n) (verticalState n) a a → Bool,
      ℓ' ∘ (circleEquiv a a).symm = ℓ :=
    ⟨ℓ ∘ circleEquiv a a, funext fun C => congrArg ℓ ((circleEquiv a a).apply_symm_apply C)⟩
  refine Eq.trans ?_ ((evalAt_summandIso _ ℓ).trans
    (part_apply (Subring.centerCongr (arcIso φ hmul) z).2 a ℓ)).symm
  exact congrFun (toArc.symm_apply_apply (φ z)) ⟨(a, a), ℓ⟩

end

end Published3.Links.ArcAlgebra
