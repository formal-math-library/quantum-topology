/-
The action of braid words on labels and the braid group representation of the crossing.
-/
import Canon.Lemmas.Links3.Proofs.CableFormula.CrossingOperator
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite

/-!
# Braid words acting on labels

The proof of the cabling formula lets a braid word act on the labellings of its strands by the
matrices of its crossings: `Canon.CableFormula.braidAction` takes the product in the order of the
word, `Canon.CableFormula.windowAction` lets the first letter act first and accepts letters
numbered by natural numbers.  In the basis of pure tensors of basis vectors these are the matrices
of the representation of the braid group defined by the crossing.

## Main definitions

* `Published3.Links.BraidAction.labelBasis`: the pure tensors of basis vectors.

## Main results

* `Published3.Links.BraidAction.letterAction_eq_toMatrix`: one letter.
* `Published3.Links.BraidAction.windowAction_eq_toMatrix`: the first letter acts first.
* `Published3.Links.BraidAction.braidAction_eq_toMatrix`: the last letter acts first.
-/

open Matrix TensorProduct TuraevBraid

noncomputable section

namespace Published3.Links.BraidAction

open Canon.QHolonomicity Canon.QHolonomicity.WeightModule Canon.CableFormula CrossingOperator

section Basis

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [DecidableEq ι]
  (b : Module.Basis ι K W)

/-- The coordinates of a pure tensor of basis vectors with two neighbouring factors replaced. -/
theorem repr_insertPair {m : ℕ} (i : Fin (m - 1)) (g f : Fin m → ι) (t : W ⊗[K] W) :
    (Basis.piTensorProduct fun _ : Fin m => b).repr (insertPair m i (fun j => b (g j)) t) f =
      if ∀ j, j ≠ lo i → j ≠ hi i → f j = g j then
        (b.tensorProduct b).repr t (f (lo i), f (hi i)) else 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, map_add, Finsupp.add_apply, hs, ht, map_add, Finsupp.add_apply]
    split_ifs <;> simp
  | tmul x y =>
    rw [insertPair_tmul', Basis.piTensorProduct_repr_tprod_apply]
    split_ifs with h
    · rw [Fintype.prod_eq_mul (lo i) (hi i) (lo_ne_hi i)]
      · simp [upd2, lo_ne_hi, mul_comm]
      · rintro j ⟨h1, h2⟩
        simp [upd2, h1, h2, h j h1 h2]
    · push Not at h
      obtain ⟨j, h1, h2, h3⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [upd2, h1, h2, Ne.symm h3]

/-- In the basis of pure tensors an Artin generator acts on the two labels of its strands by the
matrix of the operator and keeps the other labels. -/
theorem toMatrix_braidGeneratorAction [Fintype ι] (c : W ⊗[K] W ≃ₗ[K] W ⊗[K] W) {m : ℕ}
    (i : Fin (m - 1)) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (QuantumGroup.braidGeneratorAction c m i).toLinearMap =
      Matrix.of fun f g => if ∀ j, j ≠ lo i → j ≠ hi i → f j = g j then
        LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) c.toLinearMap
          (f (lo i), f (hi i)) (g (lo i), g (hi i)) else 0 := by
  ext f g
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, LinearEquiv.coe_coe,
    braidGeneratorAction_tprod, repr_insertPair, Matrix.of_apply, LinearMap.toMatrix_apply,
    Module.Basis.tensorProduct_apply, LinearEquiv.coe_coe]

end Basis

/-- The inverse of an Artin generator acts by the inverse operator. -/
theorem braidGeneratorAction_inv {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (c : W ⊗[K] W ≃ₗ[K] W ⊗[K] W) {m : ℕ} (i : Fin (m - 1)) :
    (QuantumGroup.braidGeneratorAction c m i)⁻¹ =
      QuantumGroup.braidGeneratorAction c.symm m i := by
  refine inv_eq_of_mul_eq_one_right (LinearEquiv.toLinearMap_injective
    (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, LinearEquiv.mul_apply]
  rw [braidGeneratorAction_tprod, braidGeneratorAction_insertPair, LinearEquiv.apply_symm_apply,
    insertPair_tmul', upd2_self]
  rfl

variable {K : Type*} [Field K] {A : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (K ι) in
/-- The pure tensors of basis vectors, as a basis of a tensor power. -/
def labelBasis (n : ℕ) : Module.Basis (Fin n → ι) K (⨂[K]^n (ι → K)) :=
  Basis.piTensorProduct fun _ : Fin n => Pi.basisFun K ι

/-- A letter acts on labels as its operator on the tensor power, for every weight module. -/
theorem letterAction_eq_toMatrix_braidWordHom (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) {n : ℕ} (i : Fin (n - 1)) (s : Bool) :
    letterAction A M n ((i : ℕ), s) = LinearMap.toMatrix (labelBasis K ι n) (labelBasis K ι n)
      (QuantumGroup.braidWordHom (crossingEquiv hA M) n (FreeGroup.mk [(i, s)])).toLinearMap := by
  have key : ∀ c : (ι → K) ⊗[K] (ι → K) ≃ₗ[K] (ι → K) ⊗[K] (ι → K),
      LinearMap.toMatrix ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
        ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)) c.toLinearMap =
          crossingMatrix A s M →
      letterAction A M n ((i : ℕ), s) = LinearMap.toMatrix (labelBasis K ι n) (labelBasis K ι n)
        (QuantumGroup.braidGeneratorAction c n i).toLinearMap := by
    intro c hc
    rw [labelBasis, toMatrix_braidGeneratorAction, hc, letterAction,
      dif_pos (by have := i.isLt; omega)]
    ext x y
    simp only [windowMatrix, twoSite, Matrix.of_apply, windowPart]
    refine if_congr ⟨fun h j h1 h2 => h j ?_, fun h q hq => h q ?_ ?_⟩ rfl rfl
    · have h1' := Fin.val_ne_iff.2 h1
      have h2' := Fin.val_ne_iff.2 h2
      simp only [lo, hi] at h1' h2'
      omega
    · exact Fin.ne_of_val_ne (by simp only [lo]; omega)
    · exact Fin.ne_of_val_ne (by simp only [hi]; omega)
  cases s
  · rw [key _ (toMatrix_crossingEquiv_symm hA M), ← braidGeneratorAction_inv,
      show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
      QuantumGroup.braidWordHom, FreeGroup.lift_apply_of]
  · rw [key _ (toMatrix_crossingEquiv hA M),
      show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl,
      QuantumGroup.braidWordHom, FreeGroup.lift_apply_of]

/-- A list of letters acts on labels as its word on the tensor power, for every weight module. The
letters that are out of range do nothing. -/
theorem prod_letterAction (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι) {n : ℕ}
    (v : List (ℕ × Bool)) :
    (v.map (letterAction A M n)).prod = LinearMap.toMatrix (labelBasis K ι n) (labelBasis K ι n)
      (QuantumGroup.braidWordHom (crossingEquiv hA M) n
        (FreeGroup.mk (toWord n v))).toLinearMap := by
  induction v with
  | nil =>
    rw [List.map_nil, List.prod_nil, toWord, List.filterMap_nil, ← FreeGroup.one_eq_mk, map_one]
    exact (LinearMap.toMatrix_id _).symm
  | cons a v ih =>
    obtain ⟨i, s⟩ := a
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : i < n - 1
    · have hw : FreeGroup.mk (toWord n ((i, s) :: v)) =
          FreeGroup.mk [((⟨i, h⟩ : Fin (n - 1)), s)] * FreeGroup.mk (toWord n v) := by
        rw [FreeGroup.mul_mk, toWord, List.filterMap_cons, dif_pos h]
        rfl
      rw [hw, map_mul, letterAction_eq_toMatrix_braidWordHom hA M ⟨i, h⟩ s,
        ← LinearMap.toMatrix_mul]
      rfl
    · have hw : toWord n ((i, s) :: v) = toWord n v := by
        rw [toWord, List.filterMap_cons, dif_neg h]
        rfl
      rw [hw, letterAction, dif_neg (by simp only; omega), Matrix.one_mul]

/-- The letters of a word by their numbers are those of the word. -/
theorem toWord_natLetters {n : ℕ} (w : Canon.BraidWord n) : toWord n (natLetters w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [natLetters, List.map_cons, toWord, List.filterMap_cons,
      dif_pos (show (Prod.map Fin.val id a).1 < n - 1 from a.1.isLt)]
    exact congrArg (a :: ·) ih

/-- A word acts on labels, the last letter first, as its operator on the tensor power, for every
weight module. -/
theorem braidAction_eq_toMatrix_braidWordHom (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) {m : ℕ} (w : List (Fin m × Bool)) :
    braidAction A M w = LinearMap.toMatrix (labelBasis K ι (m + 1)) (labelBasis K ι (m + 1))
      (QuantumGroup.braidWordHom (crossingEquiv hA M) (m + 1) (FreeGroup.mk w)).toLinearMap := by
  have h := windowAction_natLetters A M (m := m) (w.reverse : List (Fin m × Bool))
  rw [List.reverse_reverse] at h
  rw [← h, windowAction, prod_letterAction hA M]
  have h1 : (natLetters (n := m + 1) (w.reverse : List (Fin m × Bool))).reverse =
      natLetters (n := m + 1) w := by
    simp only [natLetters, List.map_reverse, List.reverse_reverse]
  rw [h1, toWord_natLetters (n := m + 1)]

variable {M : WeightModule K ι}

/-- **One letter.** On labels a letter acts by the matrix of an Artin generator, or of its inverse,
in the representation of the braid group defined by the positive crossing. -/
theorem letterAction_eq_toMatrix (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) {n : ℕ} (i : Fin (n - 1)) (s : Bool) :
    letterAction A M n ((i : ℕ), s) = LinearMap.toMatrix (labelBasis K ι n) (labelBasis K ι n)
      (QuantumGroup.braidGroupRepresentation (crossingEquiv hA M) n
        (braidWordHom_crossingEquiv hA hM n)
        (if s then BraidGroup.sigma i else (BraidGroup.sigma i)⁻¹)).toLinearMap := by
  have h : (if s then BraidGroup.sigma i else (BraidGroup.sigma i)⁻¹ : BraidGroup n) =
      PresentedGroup.mk _ (FreeGroup.mk [(i, s)]) := by
    cases s
    · exact (map_inv (PresentedGroup.mk _) (FreeGroup.of i)).symm
    · rfl
  rw [letterAction_eq_toMatrix_braidWordHom hA M i s, h]
  rfl

/-- **The first letter first.** The action of a list of numbered letters on labels is the matrix of
the braid of the reversed word, in which the last letter acts first; letters that are out of range
are left out. -/
theorem windowAction_eq_toMatrix (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) (n : ℕ) (v : List (ℕ × Bool)) :
    windowAction A M n v = LinearMap.toMatrix (labelBasis K ι n) (labelBasis K ι n)
      (QuantumGroup.braidGroupRepresentation (crossingEquiv hA M) n
        (braidWordHom_crossingEquiv hA hM n)
        (PresentedGroup.mk _ (FreeGroup.mk (toWord n v.reverse)))).toLinearMap :=
  prod_letterAction hA M v.reverse

/-- **The last letter first.** The action of a word on labels is the matrix of its braid in the
representation of the braid group defined by the positive crossing. -/
theorem braidAction_eq_toMatrix (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (hM : M.HasCommutatorRelation A) {m : ℕ} (w : List (Fin m × Bool)) :
    braidAction A M w = LinearMap.toMatrix (labelBasis K ι (m + 1)) (labelBasis K ι (m + 1))
      (QuantumGroup.braidGroupRepresentation (crossingEquiv hA M) (m + 1)
        (braidWordHom_crossingEquiv hA hM (m + 1))
        (PresentedGroup.mk _ (FreeGroup.mk w))).toLinearMap :=
  braidAction_eq_toMatrix_braidWordHom hA M w

end Published3.Links.BraidAction

end
