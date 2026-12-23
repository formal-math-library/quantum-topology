import Canon.Lemmas.KhovanovRozansky.Rasmussen.Markov
import Canon.Lemmas.Soergel.Cartan.Words
import Canon.FurtherTheorems.TriplyGraded

/-!
# The Rouquier complexes of a generator and of its inverse

Over the ring `R` of the differences of the variables of the strands, the complex of the generator
of the strands `i` and `i + 1` is `R{2} → B_i`, that of its inverse is `B_i{-2} → R{-2}`, and the
complex of a word is the tensor product over `R` of those of its letters.

## Main results

* `FurtherTheorems.TriplyGraded.exists_equiv_generator`: the complex of a generator.
* `FurtherTheorems.TriplyGraded.exists_equiv_inverse`: the complex of the inverse of a generator.
* `FurtherTheorems.TriplyGraded.homotopyEquivalent_cons`: the complex of a word.
-/

noncomputable section

namespace FurtherTheorems.TriplyGraded

open MvPolynomial TensorProduct Soergel QuantumGroup BimoduleComplex
open KhovanovRozansky.Rasmussen (writhe)

variable {m : ℕ} (i : Fin (m - 1))

/-- The exchange of the strands `i` and `i + 1`, on the polynomials in the differences. -/
abbrev exchange : MvPolynomial (Fin (m - 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (m - 1)) ℚ :=
  rootReflection ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i

/-- The bimodule `B_i`: the tensor square of `R` over the polynomials that the exchange of the
strands `i` and `i + 1` fixes. -/
abbrev WideEdge : Type :=
  MvPolynomial (Fin (m - 1)) ℚ ⊗[fixedPoly (exchange i)] MvPolynomial (Fin (m - 1)) ℚ

/-- A complex `K` and the complex of a word with one letter, moved by `c`. -/
private theorem exists_equiv_shift (K : BimoduleComplex ℚ (m - 1)) (c : ℤ) :
    ∃ e : K.carrier ≃ₗ[ℚ] ((K.tensor (regular ℚ (m - 1))).shift c 0).carrier,
      (∀ j u, e (K.xl j u) = ((K.tensor (regular ℚ (m - 1))).shift c 0).xl j (e u)) ∧
      (∀ j u, e (K.xr j u) = ((K.tensor (regular ℚ (m - 1))).shift c 0).xr j (e u)) ∧
      (∀ u, ((K.tensor (regular ℚ (m - 1))).shift c 0).d (e u) = e (K.d u)) ∧
      ∀ a b u, e u ∈ ((K.tensor (regular ℚ (m - 1))).shift c 0).piece a b ↔
        u ∈ K.piece (a - c) b := by
  have h := rightUnitEquiv_isBimodHom K
  refine ⟨(rightUnitEquiv K).trans (unshift _ c 0).symm, h.xl, h.xr, fun u => ?_, fun a b u => ?_⟩
  · refine Eq.trans ?_ (rightUnitEquiv_d K u).symm
    change ((Int.negOnePow 0 : ℤ) : ℚ) • (K.tensor (regular ℚ (m - 1))).d (rightUnitEquiv K u) = _
    simp
  · change rightUnitEquiv K u ∈ (K.tensor (regular ℚ (m - 1))).piece (a - c) (b - 0) ↔ _
    rw [sub_zero]
    refine ⟨fun hu => ?_, fun hu => by simpa using h.mem _ _ _ hu⟩
    have h1 := (IsBimodHom.symm _ h).mem _ _ _ hu
    rwa [add_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1

/-- **The complex of a generator.** For the strands `i` and `i + 1` it is `R{2} → B_i`, with
`1 ↦ α ⊗ 1 + 1 ⊗ α` for the difference `α` of their variables, and `B_i` stands in cohomological
degree `0`. -/
theorem exists_equiv_generator :
    ∃ e : (MvPolynomial (Fin (m - 1)) ℚ × WideEdge i) ≃ₗ[ℚ] (rouquierComplex m [(i, true)]).carrier,
      (∀ j f t, e (X j * f, X j ⊗ₜ 1 * t) = (rouquierComplex m [(i, true)]).xl j (e (f, t))) ∧
      (∀ j f t, e (X j * f, 1 ⊗ₜ X j * t) = (rouquierComplex m [(i, true)]).xr j (e (f, t))) ∧
      (∀ f t, (rouquierComplex m [(i, true)]).d (e (f, t)) =
        e (0, f ⊗ₜ 1 * (X i ⊗ₜ 1 + 1 ⊗ₜ X i))) ∧
      ∀ a b f t, e (f, t) ∈ (rouquierComplex m [(i, true)]).piece a b ↔
        f ∈ (if b = -1 then polyPiece ℚ (m - 1) (a - 2) else ⊥) ∧
          t ∈ (if b = 0 then fixedTensorPiece (exchange i) a else ⊥) := by
  have h : rouquierComplex m [(i, true)] =
      ((cartanNegative ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i).tensor
        (regular ℚ (m - 1))).shift 1 0 := rfl
  rw [h]
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_equiv_shift
    (cartanNegative ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i) 1
  refine ⟨e, fun j f t => h1 j (f, t), fun j f t => h2 j (f, t), fun f t => ?_, fun a b f t => ?_⟩
  · refine (h3 (f, t)).trans (congrArg e (Prod.ext ?_ ?_))
    · change (((-1 : ℤ).negOnePow : ℤ) : ℚ) • (0 : MvPolynomial (Fin (m - 1)) ℚ) = 0
      rw [smul_zero]
    · change f ⊗ₜ 1 * rootUnitElement ℚ _ i + (0 : WideEdge i) = _
      rw [add_zero, rootUnitElement_rootRealization]
  · refine (h4 a b (f, t)).trans ?_
    change f ∈ (if b - -1 = 0 then polyPiece ℚ (m - 1) (a - 1 - 1) else ⊥) ∧
      t ∈ (if b = 0 then fixedTensorPiece (exchange i) (a - 1 + 1) else ⊥) ↔ _
    rw [sub_sub, one_add_one_eq_two, sub_add_cancel]
    simp only [sub_eq_zero]

/-- **The complex of the inverse of a generator** is the multiplication `B_i{-2} → R{-2}`, and
`B_i{-2}` stands in cohomological degree `0`. -/
theorem exists_equiv_inverse :
    ∃ e : (WideEdge i × MvPolynomial (Fin (m - 1)) ℚ) ≃ₗ[ℚ]
        (rouquierComplex m [(i, false)]).carrier,
      (∀ j t f, e (X j ⊗ₜ 1 * t, X j * f) = (rouquierComplex m [(i, false)]).xl j (e (t, f))) ∧
      (∀ j t f, e (1 ⊗ₜ X j * t, X j * f) = (rouquierComplex m [(i, false)]).xr j (e (t, f))) ∧
      (∀ g h f, (rouquierComplex m [(i, false)]).d (e (g ⊗ₜ h, f)) = e (0, g * h)) ∧
      ∀ a b t f, e (t, f) ∈ (rouquierComplex m [(i, false)]).piece a b ↔
        t ∈ (if b = 0 then fixedTensorPiece (exchange i) (a + 2) else ⊥) ∧
          f ∈ (if b = 1 then polyPiece ℚ (m - 1) (a + 2) else ⊥) := by
  have h : rouquierComplex m [(i, false)] =
      ((cartanPositive ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i).tensor
        (regular ℚ (m - 1))).shift (-1) 0 := rfl
  rw [h]
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_equiv_shift
    (cartanPositive ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i) (-1)
  refine ⟨e, fun j t f => h1 j (t, f), fun j t f => h2 j (t, f), fun g h f => ?_, fun a b t f => ?_⟩
  · refine (h3 (g ⊗ₜ h, f)).trans (congrArg e (Prod.ext rfl ?_))
    change reflectionMul ℚ _ i (g ⊗ₜ h) +
      (((1 : ℤ).negOnePow : ℤ) : ℚ) • (0 : MvPolynomial (Fin (m - 1)) ℚ) = _
    rw [smul_zero, add_zero]
    exact Algebra.TensorProduct.lmul'_apply_tmul (R := fixedPoly (exchange i)) g h
  · refine (h4 a b (t, f)).trans ?_
    change t ∈ (if b = 0 then fixedTensorPiece (exchange i) (a - -1 + 1) else ⊥) ∧
      f ∈ (if b - 1 = 0 then polyPiece ℚ (m - 1) (a - -1 - -1) else ⊥) ↔ _
    rw [sub_neg_eq_add, sub_neg_eq_add, add_assoc, one_add_one_eq_two]
    simp only [sub_eq_zero]

/-- **The complex of a word** is the tensor product over `R`, up to homotopy equivalence, of the
complex of its first letter and the complex of the rest; that of the empty word is `R`. -/
theorem homotopyEquivalent_cons (l : Fin (m - 1) × Bool) (σ : List (Fin (m - 1) × Bool)) :
    (rouquierComplex m (l :: σ)).HomotopyEquivalent
        ((rouquierComplex m [l]).tensor (rouquierComplex m σ)) ∧
      rouquierComplex m [] = (regular ℚ (m - 1)).shift 0 0 := by
  refine ⟨?_, rfl⟩
  rw [show l :: σ = [l] ++ σ from rfl, rouquierComplex, List.map_append]
  exact (((htpyEquiv_rouquierCartan_append ℚ (CartanDatum.typeA (m - 1)) _ _).shift _ _).trans
    (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _
      (by rw [KhovanovRozansky.Rasmussen.writhe_append, add_comm]) (add_zero 0)).symm)
    |>.homotopyEquivalent

end FurtherTheorems.TriplyGraded
