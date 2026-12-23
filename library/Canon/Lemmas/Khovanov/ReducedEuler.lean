/-
The graded Euler characteristic of reduced Khovanov homology is the Jones polynomial.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.ReducedTorsionFree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Ranks of reduced Khovanov homology

Over a Noetherian domain, for a planar diagram with a marked arc, the alternating sum
`∑ (-1) ^ i * q ^ j * rank` of the reduced Khovanov homology is the Jones polynomial at
`t ^ (1 / 2) = -q`: each enhanced state whose marked circle is labelled `1` stands for two
enhanced states of the Khovanov complex, so that `q + q⁻¹` times the sum is the state sum.

When the reduced homology lies on one diagonal `j - 2 * i = a` nothing cancels in this sum: the
rank in bidegree `(i, 2 * i + a)` is the coefficient of `q ^ (2 * i + a)` up to sign.  So two free
reduced homologies on the same diagonal with the same Jones polynomial are isomorphic.

## Main results

* `KhovanovB.finsum_negOnePow_finrank_reducedHomology_eq_jones`: the Euler characteristic;
* `KhovanovB.negOnePow_mul_finrank_reducedHomology`: the ranks on a single diagonal;
* `KhovanovB.nonempty_reducedHomology_linearEquiv_of_jones_eq`: the Jones polynomial and the
  diagonal determine free reduced homology.
-/

namespace KhovanovB

open Diagram LaurentPolynomial Module EulerPoincare

/-- A diagram with an arc has a component. -/
theorem numComponentsB_pos_of_edge {D : PD} (p : D.Edge) : 0 < D.numComponentsB := by
  rw [← D.card_component]
  rcases p with q | k
  · exact Quotient.inductionOn q fun d => Fintype.card_pos_iff.2 ⟨D.componentOf d⟩
  · exact Fintype.card_pos_iff.2 ⟨D.loopComponent k⟩

variable {D : PD} (p : D.Edge)

/-- The signed generating function of the reduced states, times `q + q⁻¹`, is that of all enhanced
states: a reduced state stands for the two labels of its marked circle. -/
theorem mul_sum_reducedState (a b : ℤ) :
    (T 1 + T (-1) : ℤ[T;T⁻¹]) *
        ∑ x : ReducedState D p, ((x.1.height - a).negOnePow : ℤ) • T (x.1.qDegree - 1 - b) =
      ∑ x : EnhancedState D, ((x.height - a).negOnePow : ℤ) • T (x.qDegree - b) := by
  classical
  let e : {x : EnhancedState D // ¬ x.label (D.circleOf x.state p) = false} ≃ ReducedState D p :=
    { toFun := fun x => ⟨⟨x.1.state, Function.update x.1.label (D.circleOf x.1.state p) false⟩,
        Function.update_self ..⟩
      invFun := fun y => ⟨⟨y.1.state, Function.update y.1.label (D.circleOf y.1.state p) true⟩,
        by simp⟩
      left_inv := fun x => by
        obtain ⟨⟨s, ℓ⟩, hx⟩ := x
        have hx' : ℓ (D.circleOf s p) = true := by simpa using hx
        exact Subtype.ext (congrArg (EnhancedState.mk s)
          ((Function.update_idem ..).trans (Function.update_eq_self_iff.2 hx'.symm)))
      right_inv := fun y => by
        obtain ⟨⟨s, ℓ⟩, hy⟩ := y
        have hy' : ℓ (D.circleOf s p) = false := hy
        exact Subtype.ext (congrArg (EnhancedState.mk s)
          ((Function.update_idem ..).trans (Function.update_eq_self_iff.2 hy'.symm))) }
  rw [← Fintype.sum_subtype_add_sum_subtype
      (fun x : EnhancedState D => x.label (D.circleOf x.state p) = false)
      (fun x : EnhancedState D => ((x.height - a).negOnePow : ℤ) • (T (x.qDegree - b) : ℤ[T;T⁻¹])),
    add_mul, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) ?_
  · rw [mul_smul_comm, ← T_add]
    congr 2
    ring
  · refine Fintype.sum_equiv e.symm _ _ fun y => ?_
    obtain ⟨⟨s, ℓ⟩, hy⟩ := y
    have hy' : ℓ (D.circleOf s p) = false := hy
    have hq := EnhancedState.qDegree_update D s ℓ (D.circleOf s p)
    have hup : Function.update ℓ (D.circleOf s p) false = ℓ :=
      Function.update_eq_self_iff.2 hy'.symm
    rw [hup] at hq
    rw [mul_smul_comm, ← T_add]
    refine congrArg₂ (· • ·) rfl (congrArg T ?_)
    show -1 + (EnhancedState.qDegree ⟨s, ℓ⟩ - 1 - b) =
      EnhancedState.qDegree ⟨s, Function.update ℓ (D.circleOf s p) true⟩ - b
    omega

section Rank

variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- The rank of a reduced chain group is the number of its states. -/
theorem finrank_reducedPiece (i j : ℤ) :
    finrank R (reducedPiece R D p i j) =
      Nat.card {x : ReducedState D p // (x.1.height, x.1.qDegree - 1) = (i, j)} := by
  classical
  let e : reducedPiece R D p i j ≃ₗ[R]
      ({x : ReducedState D p // (x.1.height, x.1.qDegree - 1) = (i, j)} → R) :=
    { toFun := fun f x => (f : ReducedState D p → R) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g =>
        ⟨fun x => if h : (x.1.height, x.1.qDegree - 1) = (i, j) then g ⟨x, h⟩ else 0, fun x hx => by
          by_contra hne
          exact hx (dif_neg fun h => hne (Prod.mk_inj.1 h))⟩
      left_inv := fun f => by
        ext x
        by_cases h : (x.1.height, x.1.qDegree - 1) = (i, j)
        · exact dif_pos h
        · refine (dif_neg h).trans ?_
          by_contra h0
          exact h (Prod.mk_inj.2 (f.2 x (Ne.symm h0)))
      right_inv := fun g => by
        ext x
        exact dif_pos x.2 }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **Euler characteristic of reduced Khovanov homology.**  For an oriented planar diagram with a
marked arc, over a Noetherian domain, the alternating sum of the graded ranks of the reduced
homology is the Jones polynomial with `-q` put for `t ^ (1 / 2)`. -/
theorem finsum_negOnePow_finrank_reducedHomology_eq_jones (hD : D.IsPlanar) (o : D.Orientation) :
    ∑ᶠ k : ℤ × ℤ, ((k.1.negOnePow : ℤ) * (finrank R (reducedHomology R D o p k.1 k.2) : ℤ)) •
        (T k.2 : ℤ[T;T⁻¹]) =
      eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  classical
  let a : ℤ := (Finset.univ.filter fun c => D.sign o c = -1).card
  let b : ℤ := -((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
    2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
  let P : ℤ → ℤ → Submodule R (ReducedState D p → R) :=
    fun i j => reducedPiece R D p (i + a) (j + b)
  let deg : ReducedState D p → ℤ × ℤ := fun x => (x.1.height - a, x.1.qDegree - 1 - b)
  have hrank : ∀ k : ℤ × ℤ, finrank R (P k.1 k.2) = Nat.card {x // deg x = k} := fun k => by
    rw [finrank_reducedPiece p R]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    simp only [deg, Prod.ext_iff]
    omega
  have hfin : (Function.support fun k : ℤ × ℤ => finrank R (P k.1 k.2)).Finite := by
    refine (Finset.univ.image deg).finite_toSet.subset fun k hk => ?_
    simp only [Function.mem_support, ne_eq, hrank] at hk
    by_contra hne
    refine hk (Nat.card_eq_zero.2 (Or.inl ⟨fun x => hne ?_⟩))
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨x.1, x.2⟩
  have hP : ∀ i j, ∀ x ∈ P i j, reducedDifferential R D p x ∈ P (i + 1) j := fun i j x hx => by
    have := reducedDifferential_mem_reducedPiece R p hD hx
    rwa [add_right_comm] at this
  have key := finsum_negOnePow_finrank_subquotient (reducedDifferential R D p) P
    (fun i j x _ => reducedDifferential_reducedDifferential R p hD x) hP hfin
    (fun j => (T j : ℤ[T;T⁻¹]))
  have hH : ∀ k : ℤ × ℤ, finrank R (reducedHomology R D o p k.1 k.2) =
      finrank R (cycles (reducedDifferential R D p) (P k.1 k.2) ⧸
        boundaries (reducedDifferential R D p) (P k.1 k.2) (P (k.1 - 1) k.2)) := fun k => by
    have e : reducedPiece R D p (k.1 + a) (k.2 + b) = reducedPiece R D p
        (k.1 + (Finset.univ.filter fun c => D.sign o c = -1).card)
        (k.2 - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card) := by
      congr 1
      simp only [b]
      ring
    have e' : reducedPiece R D p (k.1 - 1 + a) (k.2 + b) = reducedPiece R D p
        (k.1 + (Finset.univ.filter fun c => D.sign o c = -1).card - 1)
        (k.2 - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card) := by
      congr 1
      · simp only [a]
        ring
      · simp only [b]
        ring
    have cong : ∀ {P₁ P₂ Q₁ Q₂ : Submodule R (ReducedState D p → R)}, P₁ = P₂ → Q₁ = Q₂ →
        finrank R (cycles (reducedDifferential R D p) P₁ ⧸
          boundaries (reducedDifferential R D p) P₁ Q₁) =
        finrank R (cycles (reducedDifferential R D p) P₂ ⧸
          boundaries (reducedDifferential R D p) P₂ Q₂) := by
      rintro P₁ P₂ Q₁ Q₂ rfl rfl
      rfl
    exact (cong e e').symm
  have hsum : ∑ᶠ k : ℤ × ℤ, ((k.1.negOnePow : ℤ) * (finrank R (P k.1 k.2) : ℤ)) •
      (T k.2 : ℤ[T;T⁻¹]) =
      ∑ x : ReducedState D p, ((x.1.height - a).negOnePow : ℤ) • T (x.1.qDegree - 1 - b) := by
    rw [← finsum_card_fiber_smul deg
      fun k : ℤ × ℤ => ((k.1.negOnePow : ℤ)) • (T k.2 : ℤ[T;T⁻¹])]
    refine finsum_congr fun k => ?_
    rw [hrank, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]
  simp only [hH]
  rw [key, hsum]
  refine mul_left_cancel₀ (b := _) (a := (T 1 + T (-1) : ℤ[T;T⁻¹])) ?_ ?_
  · intro h
    have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h
    simp at this
  · rw [mul_sum_reducedState p a b]
    have hc := numComponentsB_pos_of_edge p
    rw [← PlanarCube.sum_states_eq_jones D o hc, ← PlanarCube.sum_enhancedStates D]
    refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
    rw [height_equivSigma, qDegree_equivSigma]

omit [IsNoetherianRing R] in
/-- The reduced homology of a diagram has finitely many nonzero ranks. -/
theorem finite_support_finrank_reducedHomology (o : D.Orientation) :
    (Function.support fun k : ℤ × ℤ => finrank R (reducedHomology R D o p k.1 k.2)).Finite := by
  refine (Finset.univ.image fun x : ReducedState D p =>
    (x.1.height - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card,
      x.1.qDegree - 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)).finite_toSet.subset fun k hk => ?_
  by_contra hne
  refine hk ?_
  have : Subsingleton (reducedHomology R D o p k.1 k.2) :=
    subsingleton_reducedBracketHomology_of_degrees R D p _ _ fun x hx => hne (by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨x, Prod.ext (by simp only; omega) (by simp only; omega)⟩)
  exact finrank_zero_of_subsingleton

/-- When the reduced homology lies on the diagonal `j - 2 * i = a`, its rank in bidegree
`(i, 2 * i + a)` is, up to the sign `(-1) ^ i`, the coefficient of `q ^ (2 * i + a)` in the Jones
polynomial at `t ^ (1 / 2) = -q`. -/
theorem negOnePow_mul_finrank_reducedHomology (hD : D.IsPlanar) (o : D.Orientation) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology R D o p i j)) (i : ℤ) :
    (i.negOnePow : ℤ) * (finrank R (reducedHomology R D o p i (2 * i + a)) : ℤ) =
      (eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o)).coeff (2 * i + a) := by
  rw [← finsum_negOnePow_finrank_reducedHomology_eq_jones p R hD o,
    PoincareSeries.coeff_finsum_smul_T (fun k : ℤ × ℤ =>
      (k.1.negOnePow : ℤ) * (finrank R (reducedHomology R D o p k.1 k.2) : ℤ)) ?_,
    finsum_eq_single _ i]
  · intro i' hi'
    have := h i' (2 * i + a) (by omega)
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · refine (finite_support_finrank_reducedHomology p R o).subset fun k hk => ?_
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro h0
    exact hk (by rw [h0, Nat.cast_zero, mul_zero])

end Rank

/-- **The Jones polynomial and the diagonal determine free reduced homology.**  If the reduced
homologies over the integers of two oriented planar diagrams are free, lie on one and the same
diagonal, and the diagrams have the same Jones polynomial, the groups are isomorphic in every
bidegree, whatever the marked arcs. -/
theorem nonempty_reducedHomology_linearEquiv_of_jones_eq {D' : PD} (q : D'.Edge)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (o : D.Orientation) (o' : D'.Orientation)
    (hV : LinkPoly.jones D o = LinkPoly.jones D' o') {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology ℤ D o p i j))
    (h' : ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology ℤ D' o' q i j))
    (hf : ∀ i j, Module.Free ℤ (reducedHomology ℤ D o p i j) ∧
      Module.Finite ℤ (reducedHomology ℤ D o p i j))
    (hf' : ∀ i j, Module.Free ℤ (reducedHomology ℤ D' o' q i j) ∧
      Module.Finite ℤ (reducedHomology ℤ D' o' q i j)) (i j : ℤ) :
    Nonempty (reducedHomology ℤ D o p i j ≃ₗ[ℤ] reducedHomology ℤ D' o' q i j) := by
  obtain ⟨hfree, hfin⟩ := hf i j
  obtain ⟨hfree', hfin'⟩ := hf' i j
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  by_cases hij : j - 2 * i = a
  · obtain rfl : j = 2 * i + a := by omega
    have e := negOnePow_mul_finrank_reducedHomology p ℤ hD o h i
    rw [hV, ← negOnePow_mul_finrank_reducedHomology q ℤ hD' o' h' i] at e
    exact_mod_cast mul_left_cancel₀ (Units.ne_zero _) e
  · have := h i j hij
    have := h' i j hij
    rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]

end KhovanovB
