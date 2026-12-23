/-
Expressions symmetric in four legs for the brackets of two glued trinions of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Bracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators

/-!
# The expressions for the brackets of the contractions of two glued triples

The bracket of two contractions of tensors is a sum over the four legs of one moment and three
alternating symbols, times a contraction of cotensors; that of a contraction of tensors and one of
cotensors is a cubic polynomial in the four moments.  Both are written so that the order of the
legs does not enter, and the quadrics of one triple give the two identities they come from.

## Main definitions

* `SlThree.legsEntry`: an entry of the product of four matrices on the four legs.
* `SlThree.momentSign`: the alternating symbol with a moment in one of two indices.
* `SlThree.pairBracketSum`, `SlThree.pairMixedBracket`: the two expressions.

## Main results

* `SlThree.pairBracketSum_perm`, `SlThree.pairMixedBracket_perm`: no order of the legs.
* `SlThree.Triple.SymmRelations.two_smul_cross`: a cross product of two tensors.
-/

noncomputable section

open Finset Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {A : Type*} [CommRing A]

/-- An entry of the tensor product of four matrices. -/
def legsEntry (N : Fin 4 → Matrix (Fin 3) (Fin 3) A) (u w : Fin 4 → Fin 3) : A :=
  ∏ r, N r (u r) (w r)

/-- The entry does not see the order of the legs. -/
theorem legsEntry_perm (N : Fin 4 → Matrix (Fin 3) (Fin 3) A) (σ : Equiv.Perm (Fin 4))
    (u w : Fin 4 → Fin 3) :
    legsEntry (N ∘ σ) u w = legsEntry N (u ∘ σ.symm) (w ∘ σ.symm) :=
  Fintype.prod_equiv σ _ _ fun r ↦ by simp

/-- The rows of a matrix multiply to rows of the transposed adjugate. -/
theorem crossProduct_rows_eq_sum [Algebra ℂ A] (N : Matrix (Fin 3) (Fin 3) A) (b b' n : Fin 3) :
    (N b ⨯₃ N b') n = ∑ r, sign b b' r • N.adjugateᵀ r n := by
  fin_cases b <;> fin_cases b' <;> fin_cases n <;>
    simp [cross_apply, adjugate_fin_three, sign_eq, kronecker] <;> ring

/-- The cross product through the alternating symbol. -/
theorem crossProduct_eq_sum_sign [Algebra ℂ A] (u v : Fin 3 → A) (c : Fin 3) :
    (u ⨯₃ v) c = ∑ k, ∑ l, sign k l c • (u k * v l) := by
  fin_cases c <;> simp [cross_apply, sign_eq, kronecker, Fin.sum_univ_three] <;> ring

variable [Algebra ℂ A]

/-- The alternating symbol with a moment in the first or in the second index. -/
def momentSign (M : Matrix (Fin 3) (Fin 3) A) (a a' i : Fin 3) : A :=
  ∑ x, (sign a x i • M a' x + sign a' x i • M a x)

/-- Half the sum over the legs of the symbols of three legs and a moment on the fourth, against a
tensor on the four legs. -/
def pairBracketSum (M : Fin 4 → Matrix (Fin 3) (Fin 3) A) (P : (Fin 4 → Fin 3) → A)
    (u w : Fin 4 → Fin 3) : A :=
  (2⁻¹ : ℂ) • ∑ t : Fin 4 → Fin 3, ∑ r,
    (∏ s, if s = r then 1 else sign (u s) (w s) (t s)) •
      (momentSign (M r) (u r) (w r) (t r) * P t)

/-- The cubic polynomial in four moments. -/
def pairMixedBracket (M : Fin 4 → Matrix (Fin 3) (Fin 3) A) (u w : Fin 4 → Fin 3) : A :=
  ∑ r, ((∑ s, if s = r then 0 else legsEntry (update (update 1 r (M r * M r)) s (M s)) u w) +
    legsEntry (update M r 1) u w +
    (2⁻¹ : ℂ) • ((M r).det * legsEntry 1 u w -
      (M r * M r).trace * legsEntry (update 1 r (M r)) u w))

/-- The sum does not see the order of the legs. -/
theorem pairBracketSum_perm (M : Fin 4 → Matrix (Fin 3) (Fin 3) A) (P : (Fin 4 → Fin 3) → A)
    (σ : Equiv.Perm (Fin 4)) (u w : Fin 4 → Fin 3) :
    pairBracketSum (M ∘ σ) (fun t ↦ P (t ∘ σ.symm)) u w =
      pairBracketSum M P (u ∘ σ.symm) (w ∘ σ.symm) := by
  unfold pairBracketSum
  refine congrArg ((2⁻¹ : ℂ) • ·) ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin 3)))
    (fun t ↦ ∑ r, (∏ s, if s = r then 1 else sign ((u ∘ σ.symm) s) ((w ∘ σ.symm) s) (t s)) •
      (momentSign (M r) ((u ∘ σ.symm) r) ((w ∘ σ.symm) r) (t r) * P t))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
  rw [show Equiv.arrowCongr σ (Equiv.refl (Fin 3)) t = t ∘ σ.symm from rfl]
  simp only [Function.comp_apply, σ.symm_apply_apply]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun s ↦ by simp

/-- The polynomial does not see the order of the legs. -/
theorem pairMixedBracket_perm (M : Fin 4 → Matrix (Fin 3) (Fin 3) A) (σ : Equiv.Perm (Fin 4))
    (u w : Fin 4 → Fin 3) :
    pairMixedBracket (M ∘ σ) u w = pairMixedBracket M (u ∘ σ.symm) (w ∘ σ.symm) := by
  have h : ∀ (N : Fin 4 → Matrix (Fin 3) (Fin 3) A) r X,
      update (N ∘ σ) r X = update N (σ r) X ∘ σ := fun N r X ↦
    (Function.update_comp_eq_of_injective N σ.injective r X).symm
  have h1 : (1 : Fin 4 → Matrix (Fin 3) (Fin 3) A) = (1 : Fin 4 → _) ∘ σ := rfl
  refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
  have h2 : legsEntry (1 : Fin 4 → Matrix (Fin 3) (Fin 3) A) u w =
      legsEntry 1 (u ∘ σ.symm) (w ∘ σ.symm) :=
    legsEntry_perm 1 σ u w
  rw [h1, h, h, h, ← h1, h2]
  simp only [legsEntry_perm, Function.comp_apply]
  congr 2
  refine Fintype.sum_equiv σ _ _ fun s ↦ ?_
  simp only [σ.injective.eq_iff, h, legsEntry_perm]

/-- A sum over the indices of four legs, leg by leg. -/
theorem sum_fourLegs {R : Type*} [AddCommMonoid R] (f : (Fin 4 → Fin 3) → R) :
    ∑ t, f t = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  simp only [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ⟨fun p : ((Fin 3 × Fin 3) × Fin 3) × Fin 3 ↦
    ![p.1.1.1, p.1.1.2, p.1.2, p.2], fun t ↦ (((t 0, t 1), t 2), t 3), fun p ↦ rfl,
    fun t ↦ ?_⟩ _ f fun p ↦ rfl).symm
  funext i
  fin_cases i <;> rfl

variable {Q P : Fin 3 → Fin 3 → Fin 3 → A} {M : Matrix (Fin 3) (Fin 3) A}

/-- The polarisation of the adjugate of a slice. -/
theorem cross_add_cross
    (hadj : ∀ α, (slice Q α).adjugateᵀ = slice P (α ⨯₃ (Mᵀ *ᵥ α))) (b b' a a' n : Fin 3) :
    ((fun k ↦ Q b k a) ⨯₃ fun k ↦ Q b' k a') n + ((fun k ↦ Q b k a') ⨯₃ fun k ↦ Q b' k a) n =
      ∑ r, sign b b' r • ∑ i, momentSign M a a' i * P r n i := by
  let f : (Fin 3 → A) → Fin 3 → Fin 3 → A := fun α b ↦ slice Q α b
  let F : (Fin 3 → A) → Fin 3 → A := fun α i ↦ (α ⨯₃ (Mᵀ *ᵥ α)) i
  have h : ∀ α, (f α b ⨯₃ f α b') n = ∑ r, sign b b' r • ∑ i, F α i * P r n i := fun α ↦ by
    simp only [f, crossProduct_rows_eq_sum, hadj]
    simp [slice, dotProduct, F, mul_comm]
  have hone : ∀ a, f (Pi.single a 1) = fun b k ↦ Q b k a := fun a ↦ by
    funext b k
    simp [f, slice]
  have hsum : ∀ α β b, f (α + β) b = f α b + f β b := fun α β b ↦ funext fun k ↦ by
    simp [f, slice, dotProduct_add]
  have hF : ∀ i, F (Pi.single a 1 + Pi.single a' 1) i =
      F (Pi.single a 1) i + F (Pi.single a' 1) i + momentSign M a a' i := fun i ↦ by
    have hS : ∀ a a', (Pi.single a 1 ⨯₃ (Mᵀ *ᵥ Pi.single a' 1)) i =
        ∑ x, sign a x i • M a' x := fun a a' ↦ by
      rw [crossProduct_eq_sum_sign, mulVec_single_one]
      simp [Pi.single_apply]
    simp only [F, mulVec_add, map_add, LinearMap.add_apply, Pi.add_apply, momentSign, hS,
      Finset.sum_add_distrib]
    abel
  have e := h (Pi.single a 1 + Pi.single a' 1)
  simp only [hsum, map_add, LinearMap.add_apply, Pi.add_apply, hF, add_mul,
    Finset.sum_add_distrib, smul_add, hone] at e ⊢
  have ha := h (Pi.single a 1)
  have ha' := h (Pi.single a' 1)
  rw [hone] at ha ha'
  linear_combination e - ha - ha'

/-- A cross product in terms of the other tensor, from the two polarisations. -/
theorem two_smul_cross_of_adjugate {N : Matrix (Fin 3) (Fin 3) A}
    (h₀ : ∀ α, (slice (fun j k i ↦ Q i j k) α).adjugateᵀ =
      slice (fun j k i ↦ P i j k) (α ⨯₃ (Mᵀ *ᵥ α)))
    (h₁ : ∀ α, (slice (fun i k j ↦ Q i j k) α).adjugateᵀ =
      slice (fun i k j ↦ P i j k) (α ⨯₃ (Nᵀ *ᵥ α))) (a b a' b' n : Fin 3) :
    (2 : ℂ) • (Q a b ⨯₃ Q a' b') n =
      ∑ r, ∑ i, (sign b b' r • (momentSign M a a' i * P i r n) +
        sign a a' r • (momentSign N b b' i * P r i n)) := by
  have e₀ := cross_add_cross h₀ b b' a a' n
  have e₁ := cross_add_cross h₁ a a' b b' n
  simp only [smul_sum] at e₀ e₁
  simp only [sum_add_distrib, ← e₀, ← e₁, two_smul]
  rw [show (fun k ↦ Q a' b k) ⨯₃ (fun k ↦ Q a b' k) =
      -((fun k ↦ Q a b' k) ⨯₃ fun k ↦ Q a' b k) from (cross_anticomm _ _).symm]
  simp only [Pi.neg_apply]
  abel

/-- The last index of the other triple contracted against a cross product. -/
theorem two_smul_sum_cross {N : Matrix (Fin 3) (Fin 3) A}
    (h : ∀ a b a' b' n, (2 : ℂ) • (Q a b ⨯₃ Q a' b') n =
      ∑ r, ∑ i, (sign b b' r • (momentSign M a a' i * P i r n) +
        sign a a' r • (momentSign N b b' i * P r i n)))
    (X : Fin 3 → A) (a b a' b' : Fin 3) :
    (2 : ℂ) • ∑ k, ∑ l, (∑ c, sign k l c • X c) * Q a b k * Q a' b' l =
      ∑ r, ∑ i, (sign b b' r • (momentSign M a a' i * (X ⬝ᵥ P i r)) +
        sign a a' r • (momentSign N b b' i * (X ⬝ᵥ P r i))) := by
  have e : ∑ k, ∑ l, (∑ c, sign k l c • X c) * Q a b k * Q a' b' l =
      ∑ c, X c * (Q a b ⨯₃ Q a' b') c := by
    simp only [crossProduct_eq_sum_sign, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  simp only [e, smul_sum, ← mul_smul_comm (2 : ℂ), h, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib, mul_add, mul_smul_comm, mul_left_comm (X _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm

namespace Triple

variable {x : Triple A}

/-- A cross product of two tensors through the cotensor and the moments. -/
theorem SymmRelations.two_smul_cross (hx : x.SymmRelations) :
    (∀ a b a' b' n, (2 : ℂ) • (x.tensor a b ⨯₃ x.tensor a' b') n =
      ∑ r, ∑ i, (sign b b' r • (momentSign (x.moment 0) a a' i * x.cotensor i r n) +
        sign a a' r • (momentSign (x.moment 1) b b' i * x.cotensor r i n))) ∧
    ∀ a b a' b' n, (2 : ℂ) • (x.cotensor a b ⨯₃ x.cotensor a' b') n =
      ∑ r, ∑ i, (sign b b' r • (momentSign (x.moment 0)ᵀ a a' i * x.tensor i r n) +
        sign a a' r • (momentSign (x.moment 1)ᵀ b b' i * x.tensor r i n)) :=
  ⟨two_smul_cross_of_adjugate hx.first.adjugate_slice hx.second.adjugate_slice,
    two_smul_cross_of_adjugate
      (fun v ↦ (transpose_transpose (x.moment 0)).symm ▸ hx.first.adjugate_coslice v)
      fun v ↦ (transpose_transpose (x.moment 1)).symm ▸ hx.second.adjugate_coslice v⟩

/-- The last index of the tensor contracted with the last one of the cotensor. -/
theorem SymmRelations.sum_tensor_mul_cotensor (hx : x.SymmRelations) (i j i' j' : Fin 3) :
    ∑ k, x.tensor i j k * x.cotensor i' j' k =
      (2⁻¹ : ℂ) • ((1 : Matrix (Fin 3) (Fin 3) A) i i' * (1 : Matrix (Fin 3) (Fin 3) A) j j' *
          (x.moment 0 * x.moment 0).trace) -
        ((x.moment 0 * x.moment 0) i i' * (1 : Matrix (Fin 3) (Fin 3) A) j j' +
          x.moment 0 i i' * x.moment 1 j j' +
          (1 : Matrix (Fin 3) (Fin 3) A) i i' * (x.moment 1 * x.moment 1) j j') := by
  have h : 2 * ∑ k, x.tensor i j k * x.cotensor i' j' k =
      (if j = j' ∧ i = i' then (x.moment 0 * x.moment 0).trace else 0) -
        2 * ((if j = j' then (x.moment 0 * x.moment 0) i i' else 0) +
          x.moment 1 j j' * x.moment 0 i i' +
          if i = i' then (x.moment 1 * x.moment 1) j j' else 0) :=
    hx.second.sum_tensor_mul_cotensor i i' j j'
  have e : algebraMap ℂ A 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have hc : ∀ (p q : Fin 3) (a : A),
      (if p = q then a else 0) = (1 : Matrix (Fin 3) (Fin 3) A) p q * a := fun p q a ↦ by
    simp [one_apply]
  simp only [ite_and, hc] at h
  simp only [Algebra.smul_def]
  linear_combination algebraMap ℂ A 2⁻¹ * h +
    (-(∑ k, x.tensor i j k * x.cotensor i' j' k) -
      ((x.moment 0 * x.moment 0) i i' * (1 : Matrix (Fin 3) (Fin 3) A) j j' +
          x.moment 0 i i' * x.moment 1 j j' +
          (1 : Matrix (Fin 3) (Fin 3) A) i i' * (x.moment 1 * x.moment 1) j j')) * e

/-- The same with the first moment applied to the tensor. -/
theorem SymmRelations.sum_moment_mul_contraction (hx : x.SymmRelations) (i j i' j' : Fin 3) :
    ∑ m, x.moment 0 i m * (∑ k, x.tensor m j k * x.cotensor i' j' k) =
      -((x.moment 0).det * (1 : Matrix (Fin 3) (Fin 3) A) i i' *
          (1 : Matrix (Fin 3) (Fin 3) A) j j' +
        (x.moment 0 * x.moment 0) i i' * x.moment 1 j j' +
        x.moment 0 i i' * (x.moment 1 * x.moment 1) j j') := by
  have h3 : ∑ m, x.moment 0 i m * (x.moment 0 * x.moment 0) m i' =
      algebraMap ℂ A 2⁻¹ * (x.moment 0 * x.moment 0).trace * x.moment 0 i i' +
        (x.moment 0).det * (1 : Matrix (Fin 3) (Fin 3) A) i i' := by
    rw [← mul_apply, cube_eq_of_trace_eq_zero _ (hx.last.trace_moment 0)]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def (2⁻¹ : ℂ)]
  simp only [hx.sum_tensor_mul_cotensor, Algebra.smul_def, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have h1 : ∑ m, x.moment 0 i m * (1 : Matrix (Fin 3) (Fin 3) A) m i' = x.moment 0 i i' := by
    rw [← mul_apply, Matrix.mul_one]
  have h2 : ∑ m, x.moment 0 i m * x.moment 0 m i' = (x.moment 0 * x.moment 0) i i' :=
    (mul_apply (M := x.moment 0) (N := x.moment 0)).symm
  rw [h3, h2, h1]
  have e : ∑ m, x.moment 0 i m * algebraMap ℂ A 2⁻¹ * (1 : Matrix (Fin 3) (Fin 3) A) m i' =
      algebraMap ℂ A 2⁻¹ * x.moment 0 i i' := by
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [e]
  ring

end Triple

end GarsideBaxter.MooreTachikawa.SlThree
