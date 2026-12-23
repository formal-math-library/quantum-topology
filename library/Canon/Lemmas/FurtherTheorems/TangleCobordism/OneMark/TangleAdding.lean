import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeElements
import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedChains
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.TangleErasing

/-!
# The maps that add a mark of a tangle diagram

When a mark of a marked tangle diagram is erased, some morphism of complexes of factorizations in
the other direction is a section of the map that erases the mark.  It puts `1` on the arc and adds a
multiple of the odd generator, so that it commutes with the differential of factorizations.  It is
linear over all marks but the erased one.

## Main definitions

* `FurtherTheorems.TangleCobordism.ErasedArc.adding`: the section.
* `FurtherTheorems.TangleCobordism.ErasedArc.homotopy`: how it passes the differential of the complex.

## Main results

* `FurtherTheorems.TangleCobordism.ErasedArc.isInsideMap_adding`: the section is a morphism.
* `FurtherTheorems.TangleCobordism.ErasedArc.exists_isInsideMap_erase_comp`: it is a section.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {N M : MarkedCode ε}

section degree

/-- The degrees of the negative of a chain. -/
theorem HasTridegree.neg {p : ZMod 2} {i j : ℤ} {v : N.Chain n} (hv : N.HasTridegree n p i j v) :
    N.HasTridegree n p i j (-v) := by
  refine hasTridegree_iff.2 fun γ u hu => hasTridegree_iff.1 hv γ u ?_
  rwa [Finsupp.neg_apply, MvPolynomial.support_neg] at hu

/-- A variable raises the internal degree by two. -/
theorem hasTridegree_X_smul (x : N.Mark) {p : ZMod 2} {i j : ℤ} {v : N.Chain n}
    (hv : N.HasTridegree n p i j v) :
    N.HasTridegree n p i (j + 2) ((MvPolynomial.X x : MvPolynomial N.Mark ℚ) • v) := by
  refine hasTridegree_iff.2 fun γ u hu => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul, Finset.mem_map] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  obtain ⟨h₁, h₂, h₃⟩ := hasTridegree_iff.1 hv γ w hw
  refine ⟨h₁, h₂, ?_⟩
  rw [← h₃, addLeftEmbedding_apply, map_add, Finsupp.degree_single]
  push_cast
  ring

/-- A chain has degrees when its product with a difference of two variables has. -/
theorem hasTridegree_of_smul {x y : N.Mark} (h : x ≠ y) {p : ZMod 2} {i j : ℤ} {v : N.Chain n}
    (hv : N.HasTridegree n p i (j + 2)
      ((MvPolynomial.X x - MvPolynomial.X y : MvPolynomial N.Mark ℚ) • v)) :
    N.HasTridegree n p i j v := by
  let T : MvPolynomial N.Mark ℚ := MvPolynomial.X x - MvPolynomial.X y
  let g : N.Chain n →ₗ[ℚ] N.Chain n :=
    (LinearMap.lsmul (MvPolynomial N.Mark ℚ) (N.Chain n) T).restrictScalars ℚ
  have hT : T ≠ 0 := sub_ne_zero.2 ((MvPolynomial.X_injective (R := ℚ)).ne h)
  have hg : ∀ s v, HasDegreeIn (monomialBasis N n) (monomialDegree N n) s v →
      HasDegreeIn (monomialBasis N n) (monomialDegree N n) (s + (0, 0, 2)) (g v) := by
    rintro ⟨p, i, j⟩ v hv
    have h₁ := hasTridegree_iff_hasDegreeIn.2 hv
    have h₂ := hasTridegree_iff_hasDegreeIn.1 (hasTridegree_X_smul x h₁)
    have h₃ := (hasTridegree_iff_hasDegreeIn.1 (hasTridegree_X_smul y h₁)).smul (-1 : ℚ)
    have e : g v = (MvPolynomial.X x : MvPolynomial N.Mark ℚ) • v +
        (-1 : ℚ) • (MvPolynomial.X y : MvPolynomial N.Mark ℚ) • v := by
      rw [neg_one_smul, ← sub_eq_add_neg, ← sub_smul]
      rfl
    rw [e, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero]
    exact h₂.add h₃
  have h₁ : HasDegreeIn (monomialBasis N n) (monomialDegree N n) (p, i, j + 2) (g v) :=
    hasTridegree_iff_hasDegreeIn.1 hv
  have h₂ := vectorPart_map hg (p, i, j) v
  rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, h₁.vectorPart_eq, if_pos rfl] at h₂
  rw [hasTridegree_iff_hasDegreeIn, smul_right_injective (N.Chain n) hT h₂]
  exact hasDegreeIn_vectorPart _ _

end degree

section matrices

/-- The changes by the sum of two families of matrices. -/
theorem changeChain_eq_add_smul {ρ : ZMod 2 × ZMod 2}
    {A B C : ∀ r : N.Position, FactorGen n (N.kind r) → FactorGen n (N.kind r) →
      MvPolynomial N.Mark ℚ} {T : MvPolynomial N.Mark ℚ}
    (h : ∀ r x y, A r x y = B r x y + T * C r x y) (v : N.Chain n) :
    changeChain ρ A v = changeChain ρ B v + T • changeChain ρ C v := by
  refine Finsupp.ext fun γ => ?_
  rw [Finsupp.add_apply, Finsupp.smul_apply, changeChain_apply, changeChain_apply,
    changeChain_apply, changeOne_apply, changeOne_apply, changeOne_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm T, ← smul_add]
  refine congrArg _ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [h, add_smul, mul_smul]

end matrices

namespace ErasedArc

variable (E : ErasedArc N M)

/-- One end of the arc is no end point of the diagram. -/
theorem exists_end : ∃ y, (y = (N.arcs.get E.arc).1 ∨ y = (N.arcs.get E.arc).2) ∧
    ∀ p, N.marking.boundaryMark _ p ≠ y := by
  by_contra! h
  obtain ⟨p, hp⟩ := h _ (.inl rfl)
  obtain ⟨p', hp'⟩ := h _ (.inr rfl)
  have e := E.mark_ends
  rw [← hp, ← hp', E.mark_boundaryMark, E.mark_boundaryMark] at e
  exact E.ends_ne (by rw [← hp, ← hp', Sum.inl_injective e])

/-- Marks of `N` for the marks of `M`, without the end `y` of the arc. -/
theorem exists_section {y : N.Mark}
    (hy : y = (N.arcs.get E.arc).1 ∨ y = (N.arcs.get E.arc).2) :
    ∃ σ : M.Mark → N.Mark, ∀ x z, σ x = z ↔ z ≠ y ∧ E.mark z = x := by
  have hex : ∀ x, ∃ z, z ≠ y ∧ E.mark z = x := fun x => by
    obtain ⟨z, rfl⟩ := E.mark_surjective x
    by_cases hz : z = y
    · subst hz
      rcases hy with rfl | rfl
      exacts [⟨_, E.ends_ne.symm, E.mark_ends.symm⟩, ⟨_, E.ends_ne, E.mark_ends⟩]
    · exact ⟨z, hz, rfl⟩
  choose σ hσ using hex
  refine ⟨σ, fun x z => ⟨fun h => h ▸ hσ x, fun h => by_contra fun hne => ?_⟩⟩
  rcases E.eq_or_eq _ _ ((hσ x).2.trans h.2.symm) hne with e | e <;> rcases hy with hy | hy <;>
    rw [← e] at hy
  exacts [(hσ x).1 hy.symm, h.1 hy.symm, h.1 hy.symm, (hσ x).1 hy.symm]

/-- The difference of the variables at the ends of the arc. -/
def difference : MvPolynomial N.Mark ℚ :=
  MvPolynomial.X (N.arcs.get E.arc).2 - MvPolynomial.X (N.arcs.get E.arc).1

/-- The variables at the ends of the arc are different. -/
theorem difference_ne_zero : E.difference ≠ 0 :=
  sub_ne_zero.2 ((MvPolynomial.X_injective (R := ℚ)).ne E.ends_ne.symm)

/-- Polynomials that are equal when the ends of the arc are identified. -/
theorem exists_quotient {σ : M.Mark → N.Mark} (hσ : ∀ x, E.mark (σ x) = x)
    (P : MvPolynomial N.Mark ℚ) : ∃ Q, P = MvPolynomial.rename σ (MvPolynomial.rename E.mark P) +
      E.difference * Q := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨0, by rw [MvPolynomial.rename_C, MvPolynomial.rename_C, mul_zero, add_zero]⟩
  | add P P' h h' =>
    obtain ⟨Q, h⟩ := h
    obtain ⟨Q', h'⟩ := h'
    refine ⟨Q + Q', ?_⟩
    rw [map_add, map_add]
    linear_combination h + h'
  | mul_X P x h =>
    obtain ⟨Q, h⟩ := h
    have hx : ∃ R, MvPolynomial.X x = MvPolynomial.X (σ (E.mark x)) + E.difference * R := by
      by_cases hx : x = σ (E.mark x)
      · exact ⟨0, by rw [← hx, mul_zero, add_zero]⟩
      · rcases E.eq_or_eq x (σ (E.mark x)) (hσ _).symm hx with e | e
        · exact ⟨-1, by rw [difference, ← e]; ring⟩
        · exact ⟨1, by rw [difference, ← e]; ring⟩
    obtain ⟨R, hR⟩ := hx
    refine ⟨Q * MvPolynomial.X x +
      MvPolynomial.rename σ (MvPolynomial.rename E.mark P) * R, ?_⟩
    rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
    linear_combination MvPolynomial.X x * h +
      MvPolynomial.rename σ (MvPolynomial.rename E.mark P) * hR

section adding

variable {σ : M.Mark → N.Mark} {q : MvPolynomial N.Mark ℚ → MvPolynomial N.Mark ℚ}
  (hq : ∀ P, P = MvPolynomial.rename σ (MvPolynomial.rename E.mark P) + E.difference * q P)
  (γ₀ : M.Index n)
include hq

/-- The quotient of zero. -/
theorem quotient_zero : q 0 = 0 := by
  have h := hq 0
  rw [map_zero, map_zero, zero_add] at h
  exact (mul_eq_zero.1 h.symm).resolve_left E.difference_ne_zero

/-- Changes in the factors that are kept, after `1` is put on the arc. -/
theorem changeChain_extend {ρ : ZMod 2 × ZMod 2}
    {A : ∀ r, FactorGen n (N.kind r) → FactorGen n (N.kind r) → MvPolynomial N.Mark ℚ}
    (hA : ∀ r x y, A r x y ≠ 0 → bidegree n (N.kind r) x + bidegree n (N.kind r) y = ρ)
    (ha : A (.inr (.inl E.arc)) = 0)
    {B : ∀ r, FactorGen n (M.kind r) → FactorGen n (M.kind r) → MvPolynomial M.Mark ℚ}
    (hB : ∀ r x y, MvPolynomial.rename E.mark (A (E.factor.symm (.inr r))
      ((E.genEquiv n (.inr r)).symm x) ((E.genEquiv n (.inr r)).symm y)) = B r x y)
    (w : M.Chain n) : changeChain ρ A (E.extend σ γ₀ w) = E.extend σ γ₀ (changeChain ρ B w) +
      E.difference • changeChain ρ (fun r x y => q (A r x y)) (E.extend σ γ₀ w) := by
  have h : E.extend σ γ₀ (changeChain ρ B w) = changeChain ρ
      (fun r x y => MvPolynomial.rename σ (MvPolynomial.rename E.mark (A r x y)))
        (E.extend σ γ₀ w) := by
    refine E.extend_changeChain σ γ₀ (fun r x y h => hA r x y fun h' => h ?_) ?_
      (fun r x y => ?_) w
    · rw [h', map_zero, map_zero]
    · funext x y
      rw [ha, Pi.zero_apply, Pi.zero_apply, map_zero, map_zero]
    · rw [hB]
  rw [h]
  exact changeChain_eq_add_smul (fun r x y => hq (A r x y)) _

omit hq in
variable (σ q) in
/-- The map that adds the mark. -/
def adding : M.Chain n →ₗ[ℚ] N.Chain n :=
  E.extend σ γ₀ - (N.arcUp n E.arc ∘ₗ changeChain (1, 0) fun r x y => q (Function.update
    (ClosureDatum.factorMatrices n N) (.inr (.inl E.arc)) 0 r x y)).restrictScalars ℚ ∘ₗ
      E.extend σ γ₀

omit hq in
variable (σ q) in
/-- The homotopy by which the map that adds the mark passes the differential of the complex. -/
def homotopy : M.Chain n →ₗ[ℚ] N.Chain n :=
  (N.arcUp n E.arc ∘ₗ changeChain (0, 1) fun r x y =>
    q (ClosureDatum.edgeMatrices n N r x y)).restrictScalars ℚ ∘ₗ E.extend σ γ₀

/-- The map that adds the mark, times the difference of the variables at the ends of the arc. -/
theorem difference_smul_adding (w : M.Chain n) :
    E.difference • E.adding σ q γ₀ w =
      N.factorDifferential n (N.arcUp n E.arc (E.extend σ γ₀ w)) +
        N.arcUp n E.arc (E.extend σ γ₀ (M.factorDifferential n w)) := by
  have h := E.changeChain_extend hq γ₀ (bidegree_of_update_ne_zero (n := n) (.inr (.inl E.arc)))
    (Function.update_self ..) (B := ClosureDatum.factorMatrices n M) (fun r x y => by
      rw [Function.update_of_ne (E.factor_symm_inr_ne r), rename_factorMatrices]) w
  rw [← factorDifferential_eq_changeChain] at h
  have e := factorDifferential_arcUp E.arc (E.extend σ γ₀ w)
  rw [factorDifferential_eq_arc E.arc (E.extend σ γ₀ w), replaceGen_extend, smul_zero, zero_add,
    map_add, map_smul, arcUp_arcUp, smul_zero, add_zero, h, map_add, map_smul, ← add_assoc] at e
  exact (smul_sub _ _ _).trans (eq_sub_of_add_eq e).symm

/-- The homotopy, times the difference of the variables at the ends of the arc. -/
theorem difference_smul_homotopy (w : M.Chain n) :
    E.difference • E.homotopy σ q γ₀ w =
      N.edgeDifferential n (N.arcUp n E.arc (E.extend σ γ₀ w)) -
        N.arcUp n E.arc (E.extend σ γ₀ (M.edgeDifferential n w)) := by
  have h := E.changeChain_extend hq γ₀ (A := ClosureDatum.edgeMatrices n N)
    (fun r x y h => edgeMatrix_ne_zero n _ _ x y h) rfl E.rename_edgeMatrices w
  rw [← edgeDifferential_eq_changeChain, ← edgeDifferential_eq_changeChain] at h
  rw [edgeDifferential_arcUp, h, map_add, map_smul, add_sub_cancel_left]
  rfl

omit hq in
/-- The difference of the variables at the ends of the arc can be cancelled. -/
theorem difference_smul_cancel {v v' : N.Chain n} (h : E.difference • v = E.difference • v') :
    v = v' :=
  smul_right_injective (N.Chain n) E.difference_ne_zero h

/-- The map that adds the mark is a map of factorizations. -/
theorem factorDifferential_adding
    (hσ : ∀ p, σ (M.marking.boundaryMark _ p) = N.marking.boundaryMark _ p) (w : M.Chain n) :
    N.factorDifferential n (E.adding σ q γ₀ w) = E.adding σ q γ₀ (M.factorDifferential n w) := by
  refine E.difference_smul_cancel ?_
  rw [← map_smul, E.difference_smul_adding hq, E.difference_smul_adding hq, map_add,
    factorDifferential_factorDifferential, factorDifferential_factorDifferential, extend_smul,
    map_smul, MvPolynomial.rename_rename, add_comm]
  exact congrArg (fun f => _ + MvPolynomial.rename f _ • _) (funext fun p => (hσ p).symm)

/-- The map that adds the mark is a map of complexes up to homotopy. -/
theorem edgeDifferential_adding (w : M.Chain n) :
    N.edgeDifferential n (E.adding σ q γ₀ w) - E.adding σ q γ₀ (M.edgeDifferential n w) =
      N.factorDifferential n (E.homotopy σ q γ₀ w) +
        E.homotopy σ q γ₀ (M.factorDifferential n w) := by
  refine E.difference_smul_cancel ?_
  rw [smul_sub, smul_add, ← map_smul (N.edgeDifferential n), ← map_smul (N.factorDifferential n),
    E.difference_smul_adding hq, E.difference_smul_adding hq, E.difference_smul_homotopy hq,
    E.difference_smul_homotopy hq, map_add, map_sub, edgeDifferential_factorDifferential,
    edgeDifferential_factorDifferential]
  exact (fun x y z u => by abel : ∀ x y z u : N.Chain n, x + y - (z + u) = x - z + (y - u)) _ _ _ _

/-- The map that adds the mark keeps all degrees. -/
theorem isHomogeneous_adding : IsHomogeneous n 0 0 0 (E.adding σ q γ₀) := by
  intro p i j w hw
  refine hasTridegree_of_smul E.ends_ne.symm ?_
  have h₁ := hasTridegree_factorDifferential
    (hasTridegree_arcUp E.arc (E.isHomogeneous_extend σ γ₀ _ _ _ _ hw))
  have h₂ := hasTridegree_arcUp E.arc
    (E.isHomogeneous_extend σ γ₀ _ _ _ _ (hasTridegree_factorDifferential hw))
  have h := E.difference_smul_adding hq γ₀ w
  rw [difference] at h
  rw [h]
  have e : ∀ p : ZMod 2, p + 0 = p + 0 + 1 + 1 ∧ p + 0 = p + 1 + 0 + 1 := by decide
  refine HasTridegree.add ?_ ?_
  · convert h₁ using 1
    · exact (e p).1
    · ring
  · convert h₂ using 1
    · exact (e p).2
    · ring

/-- The degrees of the homotopy. -/
theorem isHomogeneous_homotopy :
    IsHomogeneous n (0 + 1) 1 (0 - (n + 1)) (E.homotopy σ q γ₀) := by
  intro p i j w hw
  refine hasTridegree_of_smul E.ends_ne.symm ?_
  have h₁ := hasTridegree_edgeDifferential
    (hasTridegree_arcUp E.arc (E.isHomogeneous_extend σ γ₀ _ _ _ _ hw))
  have h₂ := hasTridegree_arcUp E.arc
    (E.isHomogeneous_extend σ γ₀ _ _ _ _ (hasTridegree_edgeDifferential hw))
  have h := (E.difference_smul_homotopy hq γ₀ w).trans (sub_eq_add_neg _ _)
  rw [difference] at h
  rw [h]
  refine HasTridegree.add ?_ (HasTridegree.neg ?_)
  · convert h₁ using 1
    · rw [zero_add, add_zero]
    · rw [add_zero]
    · ring
  · convert h₂ using 1
    · rw [zero_add, add_zero]
    · rw [add_zero]
    · ring

/-- The quotient of a polynomial that does not change when the ends of the arc are identified. -/
theorem quotient_eq_zero {P : MvPolynomial N.Mark ℚ}
    (h : MvPolynomial.rename σ (MvPolynomial.rename E.mark P) = P) : q P = 0 :=
  (mul_eq_zero.1 (left_eq_add.1 ((hq P).trans (by rw [h])))).resolve_left E.difference_ne_zero

omit hq in
/-- The odd generator of the arc, after changes in the factors that are kept, passes exchanges. -/
theorem arcUp_changeChain_extend {ρ : ZMod 2 × ZMod 2}
    {A : ∀ r : N.Position, FactorGen n (N.kind r) → FactorGen n (N.kind r) →
      MvPolynomial N.Mark ℚ}
    (hA : ∀ r x y, A r x y ≠ 0 → bidegree n (N.kind r) x + bidegree n (N.kind r) y = ρ)
    {r : M.Position} (hr : A (E.factor.symm (.inr r)) = 0) (x y : FactorGen n (M.kind r))
    (w : M.Chain n) :
    N.arcUp n E.arc (changeChain ρ A (E.extend σ γ₀ (M.replaceGen n r x y w))) =
      paritySign (koszul (bidegree n (M.kind r) x + bidegree n (M.kind r) y) ((1, 0) + ρ)) •
        N.replaceGen n (E.factor.symm (.inr r)) ((E.genEquiv n (.inr r)).symm x)
          ((E.genEquiv n (.inr r)).symm y)
          (N.arcUp n E.arc (changeChain ρ A (E.extend σ γ₀ w))) := by
  have h := changeChain_replaceGen (D := N) (ρ := (1, 0))
    (unitMatrix_ne_zero (fun r => bidegree n (N.kind r)) (.inr (.inl E.arc)) (0 : Fin 2)
      (1 : Fin 2))
    (Function.update_of_ne (E.factor_symm_inr_ne r) _ _) ((E.genEquiv n (.inr r)).symm x)
    ((E.genEquiv n (.inr r)).symm y) (changeChain ρ A (E.extend σ γ₀ w))
  rw [extend_replaceGen, changeChain_replaceGen hA hr, map_zsmul, MarkedCode.arcUp,
    replaceGen_eq_changeChain N n (.inr (.inl E.arc))]
  refine (congrArg _ h).trans ?_
  rw [smul_smul, bidegree_genEquiv_symm, bidegree_genEquiv_symm,
    ← KhovanovRozansky.DiscMatching.paritySign_add, ← koszul_add_left, koszul_comm, add_comm ρ]
  rfl

omit hq in
/-- An identity of one factor, with the signs of the grading. -/
theorem isIdentityAt_of_koszul {p : ZMod 2} {h : ℤ} {f : M.Chain n →ₗ[ℚ] N.Chain n}
    {r : M.Position} (hf : ∀ x y w, f (M.replaceGen n r x y w) =
      paritySign (koszul (bidegree n (M.kind r) x + bidegree n (M.kind r) y) (p, h)) •
        N.replaceGen n (E.factor.symm (.inr r)) ((E.genEquiv n (.inr r)).symm x)
          ((E.genEquiv n (.inr r)).symm y) (f w)) :
    IsIdentityAt n p h f r (E.factor.symm (.inr r)) := by
  intro e x y v
  have key : ∀ {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (e' : k' = k) (x : FactorGen n k),
      (Equiv.cast (congrArg (FactorGen n) e')).symm x = (e ▸ x : FactorGen n k') := by
    rintro k _ rfl _ x
    rfl
  rw [ClosureDatum.koszul_bidegree_add, hf]
  exact congrArg₂ (fun x y => paritySign _ • N.replaceGen n _ x y (f v))
    (key e (E.kind_factor_symm (.inr r)) x) (key e (E.kind_factor_symm (.inr r)) y)

/-- The matrices of the differential at a factor whose marks do not change. -/
theorem quotient_factorMatrices {r : N.Position}
    (hr : (N.ends r).map (σ ∘ E.mark) = N.ends r) (x y : FactorGen n (N.kind r)) :
    q (ClosureDatum.factorMatrices n N r x y) = 0 := by
  refine E.quotient_eq_zero hq ?_
  rw [MvPolynomial.rename_rename, ClosureDatum.factorMatrices]
  refine (ClosureDatum.factorMatrix_map (MvPolynomial.rename (σ ∘ E.mark) : _ →ₐ[ℚ] _).toRingHom n _
    _ x y).symm.trans ?_
  exact congrArg (fun f => factorMatrix n (N.kind r) f x y)
    ((endValues_map (σ ∘ E.mark) (N.ends r)).symm.trans (congrArg _ hr))

/-- The matrices of the edge maps at a factor whose marks do not change. -/
theorem quotient_edgeMatrices {r : N.Position}
    (hr : (N.ends r).map (σ ∘ E.mark) = N.ends r) (x y : FactorGen n (N.kind r)) :
    q (ClosureDatum.edgeMatrices n N r x y) = 0 := by
  refine E.quotient_eq_zero hq ?_
  rw [MvPolynomial.rename_rename, ClosureDatum.edgeMatrices]
  refine (ClosureDatum.edgeMatrix_map (MvPolynomial.rename (σ ∘ E.mark) : _ →ₐ[ℚ] _).toRingHom n _
    _ x y).symm.trans ?_
  exact congrArg (fun f => edgeMatrix n (N.kind r) f x y)
    ((endValues_map (σ ∘ E.mark) (N.ends r)).symm.trans (congrArg _ hr))

/-- The map that adds the mark is the identity of the factors whose marks do not change. -/
theorem isIdentityAt_adding {r : M.Position} (hr : (N.ends (E.factor.symm (.inr r))).map
    (σ ∘ E.mark) = N.ends (E.factor.symm (.inr r))) :
    IsIdentityAt n 0 0 (E.adding σ q γ₀) r (E.factor.symm (.inr r)) := by
  refine E.isIdentityAt_of_koszul fun x y w => ?_
  have h := E.arcUp_changeChain_extend (σ := σ) γ₀ (ρ := (1, 0)) (A := fun r x y =>
      q (Function.update (ClosureDatum.factorMatrices n N) (.inr (.inl E.arc)) 0 r x y))
    (fun r x y h => bidegree_of_update_ne_zero (n := n) (.inr (.inl E.arc)) r x y fun e =>
      h (by rw [e, E.quotient_zero hq]))
    (r := r) (funext fun x => funext fun y => by
      rw [Function.update_of_ne (E.factor_symm_inr_ne r)]
      exact E.quotient_factorMatrices hq hr x y) x y w
  have e : ((1, 0) + (1, 0) : ZMod 2 × ZMod 2) = (0, ((0 : ℤ) : ZMod 2)) := by decide
  have e' : ∀ π, paritySign (koszul π (0, ((0 : ℤ) : ZMod 2))) = 1 := by decide
  rw [e, e', one_smul] at h
  rw [e', one_smul]
  exact (congrArg₂ (· - ·) (E.extend_replaceGen σ γ₀ r x y w) h).trans (map_sub _ _ _).symm

/-- The homotopy is the identity of the factors whose marks do not change. -/
theorem isIdentityAt_homotopy {r : M.Position} (hr : (N.ends (E.factor.symm (.inr r))).map
    (σ ∘ E.mark) = N.ends (E.factor.symm (.inr r))) :
    IsIdentityAt n (0 + 1) 1 (E.homotopy σ q γ₀) r (E.factor.symm (.inr r)) := by
  refine E.isIdentityAt_of_koszul fun x y w => ?_
  have h := E.arcUp_changeChain_extend (σ := σ) γ₀ (ρ := (0, 1)) (A := fun r x y =>
      q (ClosureDatum.edgeMatrices n N r x y))
    (fun r x y h => edgeMatrix_ne_zero n _ _ x y fun e => h (by
      rw [ClosureDatum.edgeMatrices, e, E.quotient_zero hq]))
    (r := r) (funext fun x => funext fun y => E.quotient_edgeMatrices hq hr x y) x y w
  have e : ((1, 0) + (0, 1) : ZMod 2 × ZMod 2) = (0 + 1, ((1 : ℤ) : ZMod 2)) := by decide
  rw [e] at h
  exact h

omit hq in
/-- The factors whose marks are all given by `σ` are kept. -/
theorem eq_of_areOutside (hσ : ∀ x, E.mark (σ x) = x)
    (h : ∀ r s : M.Position, M.ends r = M.ends s → r = s) {r : M.Position} {s : N.Position}
    (hs : AreOutside (fun x z => σ x = z) r s) :
    s = E.factor.symm (.inr r) ∧ (N.ends s).map (σ ∘ E.mark) = N.ends s := by
  replace hs := hs.2
  rw [← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq] at hs
  have e : M.ends r = (N.ends s).map E.mark := by
    rw [← hs, List.map_map, show E.mark ∘ σ = id from funext hσ, List.map_id]
  have e' : (N.ends s).map (σ ∘ E.mark) = N.ends s := by rw [← List.map_map, ← e, hs]
  refine ⟨?_, e'⟩
  obtain ⟨t, rfl⟩ := E.factor.symm.surjective s
  rcases t with _ | t
  · rw [E.factor_symm_inl] at e'
    have h₁ := List.head_eq_of_cons_eq e'
    have h₂ := List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq e')
    exact absurd (h₁.symm.trans ((congrArg σ E.mark_ends).trans h₂)) E.ends_ne
  · exact congrArg (fun r => E.factor.symm (.inr r)) (h _ _ ((E.ends_eq t).trans e.symm))

/-- The map that adds the mark is a morphism. -/
theorem isInsideMap_adding (hσ : ∀ x, E.mark (σ x) = x)
    (hσ' : ∀ p, σ (M.marking.boundaryMark _ p) = N.marking.boundaryMark _ p)
    (h : ∀ r s : M.Position, M.ends r = M.ends s → r = s) :
    IsInsideMap (fun x z => σ x = z) n 0 0 (E.adding σ q γ₀) := by
  rw [IsInsideMap, zero_add, E.numCrossings_eq, CharTwo.add_self_eq_zero]
  refine ⟨⟨?_, fun r s hs => ?_⟩, E.isHomogeneous_adding hq γ₀, fun v => ?_, E.homotopy σ q γ₀,
    ⟨?_, fun r s hs => ?_⟩, E.isHomogeneous_homotopy hq γ₀, fun v => ?_⟩
  · rintro x _ rfl v
    simp only [adding, LinearMap.sub_apply, LinearMap.comp_apply, extend_smul,
      MvPolynomial.rename_X, LinearMap.restrictScalars_apply, map_smul, smul_sub]
  · obtain ⟨rfl, e⟩ := E.eq_of_areOutside hσ h hs
    exact E.isIdentityAt_adding hq γ₀ e
  · exact (E.factorDifferential_adding hq γ₀ hσ' v).trans (one_smul ℤ _).symm
  · rintro x _ rfl v
    simp only [homotopy, LinearMap.comp_apply, extend_smul,
      MvPolynomial.rename_X, LinearMap.restrictScalars_apply, map_smul]
  · obtain ⟨rfl, e⟩ := E.eq_of_areOutside hσ h hs
    exact E.isIdentityAt_homotopy hq γ₀ e
  · rw [show paritySign 0 = 1 from rfl, one_smul]
    exact E.edgeDifferential_adding hq γ₀ v

end adding

/-- The map that erases the mark has a section that is a morphism, linear over all marks but the end
`y` of the arc. -/
theorem exists_isInsideMap_erase_comp (h : ∀ r s : M.Position, M.ends r = M.ends s → r = s)
    (γ₀ : M.Index n) {y : N.Mark} (hy : y = (N.arcs.get E.arc).1 ∨ y = (N.arcs.get E.arc).2)
    (hy' : ∀ p, N.marking.boundaryMark _ p ≠ y) : ∃ g : M.Chain n →ₗ[ℚ] N.Chain n,
      IsInsideMap (fun x z => z ≠ y ∧ E.mark z = x) n 0 0 g ∧ E.erase γ₀ ∘ₗ g = LinearMap.id := by
  obtain ⟨σ, hσ⟩ := E.exists_section hy
  have h₁ : ∀ x, E.mark (σ x) = x := fun x => ((hσ x _).1 rfl).2
  choose q hq using E.exists_quotient h₁
  refine ⟨E.adding σ q γ₀, ?_, LinearMap.ext fun w => ?_⟩
  · have e := E.isInsideMap_adding hq γ₀ h₁ (fun p => (hσ _ _).2 ⟨hy' p, E.mark_boundaryMark p⟩) h
    rwa [funext fun x => funext fun z => propext (hσ x z)] at e
  · show E.erase γ₀ (E.extend σ γ₀ w - N.arcUp n E.arc _) = w
    rw [map_sub, erase_arcUp, sub_zero, E.erase_extend h₁]

/-- The map that erases the mark has a section that is a morphism over the end points. -/
theorem exists_isInsideMap_boundary (h : ∀ r s : M.Position, M.ends r = M.ends s → r = s)
    (γ₀ : M.Index n) : ∃ g : M.Chain n →ₗ[ℚ] N.Chain n,
      IsInsideMap (fun x z => ∃ p, x = M.marking.boundaryMark _ p ∧
        z = N.marking.boundaryMark _ p) n 0 0 g ∧ E.erase γ₀ ∘ₗ g = LinearMap.id := by
  obtain ⟨y, hy, hy'⟩ := E.exists_end
  obtain ⟨g, ⟨h₁, h₂, h₃, K, h₄, h₅⟩, hg⟩ := E.exists_isInsideMap_erase_comp h γ₀ hy hy'
  have key : ∀ x z, (∃ p, x = M.marking.boundaryMark _ p ∧ z = N.marking.boundaryMark _ p) →
      z ≠ y ∧ E.mark z = x := by
    rintro _ _ ⟨p, rfl, rfl⟩
    exact ⟨hy' p, E.mark_boundaryMark p⟩
  exact ⟨g, ⟨⟨fun x z hz => h₁.1 x z (key x z hz), fun r s hs => h₁.2 r s ⟨hs.1, hs.2.imp key⟩⟩,
    h₂, h₃, K, ⟨fun x z hz => h₄.1 x z (key x z hz), fun r s hs => h₄.2 r s ⟨hs.1, hs.2.imp key⟩⟩,
    h₅⟩, hg⟩

end ErasedArc

end FurtherTheorems.TangleCobordism
