import Canon.Lemmas.FurtherTheory.Webster.GradedRank
import Canon.Lemmas.FurtherTheory.Webster.SerreFunctional
import Canon.Lemmas.FloerLinks.Webster.DividedDecomposition
import Canon.Lemmas.KacMoody.HalfKLRBlock
import Canon.Lemmas.KacMoody.HalfKLRGraded

/-!
# Characters of quiver Hecke algebras that act on finite-dimensional algebras

Let the quiver Hecke algebra `R(ν)` map to a finite-dimensional algebra, all but finitely many
degrees to zero. The ranks of an idempotent of degree `0` on the subspaces that the elements of
given degrees reach from a fixed one form a Laurent polynomial. On the idempotents of words it is
the value of a linear functional on the split Grothendieck ring of Rouquier's category `B`.

## Main definitions

* `FurtherTheory.Webster.character`: the generating function of the ranks.

## Main results

* `FurtherTheory.Webster.value_wordClass`: the value of the functional at a word.
* `FurtherTheory.Webster.character_of_hasSplitting`: an idempotent that splits into shifted copies.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

open scoped LaurentPolynomial
open LaurentPolynomial (T)

noncomputable section

namespace FurtherTheory.Webster

open QuantumGroup KacMoody KacMoody.B
open KLR (IsParameterPolynomials)
open KLRAlgebra (Seq)

variable {I : Type u} {C : CartanDatum I} {ν : Multiset I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q)
  {A : Type w} [Ring A] [Algebra k A] (φ : KLRAlgebra Q ν →ₙₐ[k] A) (J : Submodule k A)

variable (C) in
/-- The products of the elements of degree `n` with the elements of `J`. -/
def degreePiece (n : ℤ) : Submodule k A :=
  Submodule.span k {y | ∃ r ∈ KLRAlgebra.grading C.pairing Q ν n, ∃ x ∈ J, φ r * x = y}

variable {φ J} in
/-- An element of degree `n` raises the degree by `n`. -/
theorem mul_mem_degreePiece {n m p : ℤ} {r : KLRAlgebra Q ν}
    (hr : r ∈ KLRAlgebra.grading C.pairing Q ν n) {y : A} (hy : y ∈ degreePiece C φ J m)
    (hp : m + n = p) : φ r * y ∈ degreePiece C φ J p := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r', hr', x, hx, rfl⟩ := hy
    refine Submodule.subset_span ⟨r * r', ?_, x, hx, by rw [map_mul, mul_assoc]⟩
    rw [← hp, add_comm]
    exact KLRAlgebra.mul_mem_grading _ Q ν hr hr'
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

variable {φ} (hφ : {n | ∃ r ∈ KLRAlgebra.grading C.pairing Q ν n, φ r ≠ 0}.Finite)

include hφ in
/-- Almost all degrees are zero. -/
theorem degreePiece_finite : {n | degreePiece C φ J n ≠ ⊥}.Finite :=
  hφ.subset fun n hn => by
    by_contra h
    refine hn (Submodule.span_eq_bot.2 ?_)
    rintro _ ⟨r, hr, x, -, rfl⟩
    rw [not_not.1 fun h' => h ⟨r, hr, h'⟩, zero_mul]

include hφ in
/-- Almost all ranks are zero. -/
theorem finite_rankOn (x : A) : {n | rankOn x (degreePiece C φ J n) ≠ 0}.Finite :=
  (degreePiece_finite J hφ).subset fun n hn h => hn (by
    rw [h, rankOn, Submodule.map_bot, finrank_bot])

/-- The action of the 2-morphisms of `B`. -/
def klrAction : letI := grading k Q C fun i j _ => hQ.isWeightedHomogeneous_pairing i j
    GradedAction (obj k Q) (obj k Q) k A :=
  letI := grading k Q C fun i j _ => hQ.isWeightedHomogeneous_pairing i j
  let ψ : KLRAlgebra Q ν →+ Module.End k A :=
    (LinearMap.mul k A).toAddMonoidHom.comp (φ : KLRAlgebra Q ν →+ A)
  { op := fun {f g} => AddMonoidHom.mk' (fun η => ψ (halfKLR Q ν f g η)) fun η θ =>
      (congrArg (fun x => ψ (MulOpposite.unop x)) (op_halfKLR_add η θ)).trans (map_add ψ _ _)
    op_comp := fun η θ =>
      (congrArg (fun x => LinearMap.mulLeft k (φ x)) (halfKLR_comp η θ)).trans
        ((congrArg (LinearMap.mulLeft k) (map_mul φ _ _)).trans (LinearMap.mulLeft_mul k _ _ _))
    piece := degreePiece C φ J
    op_mem := fun h _ hx hm => mul_mem_degreePiece (homKLR_mem_grading _ h) hx hm
    finite := degreePiece_finite J hφ }

variable (C φ) in
/-- The generating function of the ranks of an element in all degrees. -/
def character (x : A) : ℤ[T;T⁻¹] :=
  ∑ᶠ n : ℤ, (rankOn x (degreePiece C φ J n) : ℤ[T;T⁻¹]) * T n

/-- It is a value of the class of a word. -/
theorem value_wordClass [Module.Finite k A] (L : List I) :
    letI := grading k Q C fun i j _ => hQ.isWeightedHomogeneous_pairing i j
    (klrAction hQ J hφ).value (wordClass hQ L) =
      character C φ J (φ (wordIdem Q ν L)) := by
  let := grading k Q C fun i j _ => hQ.isWeightedHomogeneous_pairing i j
  refine ((klrAction hQ J hφ).value_classOfShiftedIdem _ _ _ _).trans ?_
  have h : halfKLR Q ν _ _ (𝟙 (word k Q L)) = wordIdem Q ν L := halfKLR_id _
  exact finsum_congr fun n => by
    rw [← h]
    rfl

section Splitting

variable [Module.Finite k A]

/-- The ranks of a sum of orthogonal idempotents. -/
theorem rankOn_sum {ι : Type*} (t : Finset ι) {e : ι → A} {J : Submodule k A}
    (h : ∀ p, e p * e p = e p) (h0 : ∀ p q, p ≠ q → e p * e q = 0)
    (hJ : ∀ p, ∀ x ∈ J, e p * x ∈ J) :
    rankOn (∑ p ∈ t, e p) J = ∑ p ∈ t, rankOn (e p) J := by
  classical
  induction t using Finset.induction_on with
  | empty => exact rankOn_eq_zero.2 fun x _ => zero_mul x
  | insert p t hp ih =>
    have h1 : e p * ∑ q ∈ t, e q = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun q hq => h0 p q fun h => hp (h ▸ hq)
    have h2 : (∑ q ∈ t, e q) * e p = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun q hq => h0 q p fun h => hp (h ▸ hq)
    have h3 : (∑ q ∈ t, e q) * ∑ q ∈ t, e q = ∑ q ∈ t, e q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single q (fun r _ hr => h0 q r hr.symm)
        (fun h' => absurd hq h'), h]
    rw [Finset.sum_insert hp, Finset.sum_insert hp, ← ih, rankOn_add (h p) h3 h1 h2 (hJ p)
      fun x hx => by rw [Finset.sum_mul]; exact sum_mem fun q _ => hJ q x hx]

open FloerLinks.Webster (HasSplitting) in
include hφ in
/-- **The character of an idempotent that splits into shifted copies of another one.** -/
theorem character_of_hasSplitting {e x : KLRAlgebra Q ν} {P : ℤ[T;T⁻¹]}
    (h : HasSplitting (fun d => (KLRAlgebra.grading C.pairing Q ν d : Set _)) e x P) :
    character C φ J (φ e) = P * character C φ J (φ x) := by
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hsum, rfl⟩ := h
  have h1 : ∀ n, rankOn (φ e) (degreePiece C φ J n) =
      ∑ p, rankOn (φ x) (degreePiece C φ J (n - δ p)) := fun n => by
    have hx : ∀ p, b p * a p = x := fun p => by rw [hba, if_pos rfl]
    have hp : ∀ p, a p * b p * (a p * b p) = a p * b p := fun p => by
      rw [mul_assoc, ← mul_assoc (b p), hx, ← mul_assoc, (hab p).2.2.1]
    have hxp : ∀ p, b p * a p * (b p * a p) = b p * a p := fun p => by
      rw [hx, ← hx p, ← mul_assoc, hx, (hab p).2.2.2, hx]
    have h0 : ∀ p, a p * b p ∈ KLRAlgebra.grading C.pairing Q ν 0 := fun p => by
      rw [← add_neg_cancel (δ p)]
      exact KLRAlgebra.mul_mem_grading _ Q ν (hab p).1 (hab p).2.1
    rw [← hsum, map_sum, rankOn_sum _ (fun p => by rw [← map_mul, hp]) (fun p q hpq => ?_)
      fun p y hy => mul_mem_degreePiece (h0 p) hy (add_zero n)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hx p, map_mul, map_mul]
      refine le_antisymm (rankOn_mul_le ?_ fun y hy => mul_mem_degreePiece (hab p).2.1 hy rfl)
        (rankOn_mul_le ?_ fun y hy => mul_mem_degreePiece (hab p).1 hy (sub_add_cancel n _))
      · simp only [← map_mul, hp]
      · simp only [← map_mul, hxp]
    · rw [← map_mul, mul_assoc, ← mul_assoc (b p), hba, if_neg hpq, zero_mul, mul_zero, map_zero]
  have h2 : ∀ p, ∑ᶠ n : ℤ, (rankOn (φ x) (degreePiece C φ J (n - δ p)) : ℤ[T;T⁻¹]) * T n =
      T (δ p) * character C φ J (φ x) := fun p => by
    rw [character, mul_finsum' _ _ ((finite_rankOn J hφ (φ x)).subset fun n hn h => hn (by
      rw [h, Nat.cast_zero, zero_mul])), ← finsum_comp_equiv (Equiv.addRight (δ p))]
    refine finsum_congr fun n => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, LaurentPolynomial.T_add]
    ring
  rw [character, Finset.sum_mul]
  simp only [h1, Nat.cast_sum, Finset.sum_mul]
  rw [finsum_sum_comm _ _ fun p _ => ?_]
  · exact Finset.sum_congr rfl fun p _ => h2 p
  · exact ((finite_rankOn J hφ (φ x)).preimage (Set.injOn_of_injective
      (f := fun n : ℤ => n - δ p) fun _ _ h => sub_left_injective h)).subset fun n hn h => hn
        ((congrArg (fun m : ℕ => (m : ℤ[T;T⁻¹]) * T n) h).trans (by rw [Nat.cast_zero, zero_mul]))

end Splitting

end FurtherTheory.Webster
