/-
The quotients with the parameters of O(2) have infinitely many simple objects.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowCases
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Instances.Vector
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.ModelTower
import Canon.Lemmas.Grothendieck.ClassIso
import Mathlib.Analysis.Complex.Norm

/-!
# The parameters of `O(2)`

For `r = q`, `‖q‖ = 1`, the matrix model of `O(2)` is closed under conjugate transposition, so its
charged sum, here the trace, is positive and a relation of a semisimple quotient holds in the
matrices. The word that repeats one letter then gives a character of every algebra of
endomorphisms that kills what factors through fewer strands.

* `KazhdanWenzl.BraidDatum.exists_conjTranspose`: the closedness.
* `KazhdanWenzl.BraidDatum.eq_zero_of_genHom_modelTower`: the model is faithful on the matrices.
* `TubaWenzl.IsKauffmanQuotient.not_finite_of_orthogonal_two`: such a quotient has infinitely many
  classes of simple objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace KazhdanWenzl

open WordArray YangBaxter

namespace BraidDatum

open ComplexConjugate

variable {q : ℂˣ} {h : 1 + TubaWenzl.qInt q (2 - 1) ≠ 0}

/-- The crossing of two strands for `O(2)` swaps the two letters, with a factor. -/
theorem orth_two_X_apply (K L : List (Fin 2)) :
    (orth one_le_two q h).X K L = if K.length = 2 ∧ L = K.reverse then
      (if K = L then (q : ℂ) else (q : ℂ)⁻¹) else 0 := by
  change vectorCrossing (1 : ℤˣ) 2 (q : ℂ) K L = _
  unfold vectorCrossing crossingArr
  split
  · rename_i u v x y
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
      simp [vectorBraiding, vectorWeight, vectorRho, Fin.rev]
  · rename_i h'
    rw [if_neg]
    rintro ⟨hK, rfl⟩
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hK
    exact h' u v v u rfl rfl

/-- The cup over a cap of two strands for `O(2)` joins the words of two different letters. -/
theorem orth_two_cupCap_apply (K L : List (Fin 2)) :
    (orth one_le_two q h).cupCap K L =
      if (K = [0, 1] ∨ K = [1, 0]) ∧ (L = [0, 1] ∨ L = [1, 0]) then 1 else 0 := by
  have hC : ∀ M : List (Fin 2), vectorCup (1 : ℤˣ) 2 (q : ℂ) [] M =
      if M = [0, 1] ∨ M = [1, 0] then 1 else 0 := fun M => by
    unfold vectorCup cupArr
    split
    · rename_i i j _
      fin_cases i <;> fin_cases j <;> simp [vectorWeight, vectorRho, Fin.rev]
    · rename_i h'
      rw [if_neg]
      rintro (rfl | rfl)
      · exact h' 0 1 rfl rfl
      · exact h' 1 0 rfl rfl
  have hD : ∀ M : List (Fin 2), vectorCap (1 : ℤˣ) 2 (q : ℂ) M [] =
      if M = [0, 1] ∨ M = [1, 0] then 1 else 0 := fun M => by
    unfold vectorCap capArr
    split
    · rename_i i j _
      fin_cases i <;> fin_cases j <;> simp [vectorWeight, vectorRho, Fin.rev]
    · rename_i h'
      rw [if_neg]
      rintro (rfl | rfl)
      · exact h' 0 1 rfl rfl
      · exact h' 1 0 rfl rfl
  change comp 0 (vectorCap (1 : ℤˣ) 2 (q : ℂ)) (vectorCup (1 : ℤˣ) 2 (q : ℂ)) K L = _
  rw [WordArray.comp_apply, words_zero, Finset.sum_singleton, hD, hC]
  split_ifs <;> simp_all

/-- The charge of `O(2)` is trivial. -/
theorem orth_two_μ (i : Fin 2) : (orth one_le_two q h).μ i = 1 := by
  change vectorCharge (1 : ℤˣ) 2 (q : ℂ) i = 1
  fin_cases i <;> simp [vectorCharge, vectorRho]

end BraidDatum

namespace WordArray

open ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The conjugate transpose of an array. -/
noncomputable def conjTranspose (f : Arr ℂ ι) : Arr ℂ ι := fun K L => conj (f L K)

omit [Fintype ι] in
/-- The conjugate transpose of an identity. -/
theorem conjTranspose_one (n : ℕ) : conjTranspose (one ℂ ι n) = one ℂ ι n := by
  funext K L
  simp only [conjTranspose, one_apply]
  by_cases h : K = L
  · subst h
    split_ifs <;> simp
  · rw [if_neg (by simp [Ne.symm h]), if_neg (by simp [h]), map_zero]

/-- The conjugate transpose of a composite. -/
theorem conjTranspose_comp (n : ℕ) (f g : Arr ℂ ι) :
    conjTranspose (comp n f g) = comp n (conjTranspose g) (conjTranspose f) := by
  funext K L
  simp only [conjTranspose, WordArray.comp_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun J _ => mul_comm _ _

omit [Fintype ι] in
/-- The conjugate transpose of a placed array. -/
theorem conjTranspose_placeVal (i a n : ℕ) (f : Arr ℂ ι) :
    conjTranspose (BraidDatum.placeVal i a n f) =
      BraidDatum.placeVal i a n (conjTranspose f) := by
  funext K L
  simp only [BraidDatum.placeVal, padL, padR, conjTranspose, kron_apply, map_mul]
  rw [← congrFun (congrFun (conjTranspose_one (ι := ι) i) (K.take i)) (L.take i),
    ← congrFun (congrFun (conjTranspose_one (ι := ι) (n - i - a)) ((K.drop i).drop a))
      ((L.drop i).drop a)]
  rfl

end WordArray

namespace BraidDatum

open ComplexConjugate

variable {q : ℂˣ} {h : 1 + TubaWenzl.qInt q (2 - 1) ≠ 0}

/-- For `‖q‖ = 1` the inverse crossing of `O(2)` is the conjugate transpose of the crossing. -/
theorem conjTranspose_orth_two_X (hq : ‖(q : ℂ)‖ = 1) :
    conjTranspose (orth one_le_two q h).X = (orth one_le_two q h).Xinv := by
  have hc : conj (q : ℂ) = (q : ℂ)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hq]
    norm_num
  funext K L
  simp only [conjTranspose, Xinv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, orth_two_X_apply,
    orth_two_cupCap_apply, one_apply, TubaWenzl.Param.eta,
    show ((TubaWenzl.Param.orth 2 q h).q : ℂ) = q from rfl]
  by_cases hK : K.length = 2
  · obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hK
    by_cases hL : L.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hL
      fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp [hc, map_inv₀]
    · have h1 : ∀ a b : Fin 2, L ≠ [a, b] := fun a b e => hL (by rw [e]; rfl)
      simp [hL, h1, Ne.symm (h1 u v)]
  · have h1 : ∀ a b : Fin 2, K ≠ [a, b] := fun a b e => hK (by rw [e]; rfl)
    by_cases hL : L.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hL
      simp [hK, h1]
    · have h2 : ∀ a b : Fin 2, L ≠ [a, b] := fun a b e => hL (by rw [e]; rfl)
      simp [hK, hL, h1]

/-- **The matrices of `O(2)` are closed under conjugate transposition** for `‖q‖ = 1`. -/
theorem exists_conjTranspose (hq : ‖(q : ℂ)‖ = 1) (n : ℕ)
    (x : BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
      (-(TubaWenzl.Param.orth 2 q h).eta) n) :
    ∃ y, ((orth one_le_two q h).strandHom n y).1 =
      conjTranspose ((orth one_le_two q h).strandHom n x).1 := by
  have hinv : ∀ i : Fin (n - 1), (orth one_le_two q h).strandHom n
      (((BWMAlgebra.g (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
        (-(TubaWenzl.Param.orth 2 q h).eta) i)⁻¹ :
        (BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
          (-(TubaWenzl.Param.orth 2 q h).eta) n)ˣ) : _) =
      ((((orth one_le_two q h).gStrand i)⁻¹ :
        (CategoryTheory.End ((orth one_le_two q h).obj n))ˣ) : _) := fun i => by
    rw [← show Units.map ((orth one_le_two q h).strandHom n).toMonoidHom
      (BWMAlgebra.g _ _ _ i) = (orth one_le_two q h).gStrand i from
      Units.ext (strandHom_g _ n i)]
    rfl
  induction x using BWMAlgebra.induction with
  | halg s =>
    refine ⟨algebraMap ℂ _ (conj s), ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, end_smul_val, end_one_val]
    funext K L
    have e := congrFun (congrFun (conjTranspose_one (ι := Fin 2) n) K) L
    simp only [conjTranspose, Pi.smul_apply, smul_eq_mul, map_mul] at e ⊢
    rw [e]
  | hg i =>
    refine ⟨((BWMAlgebra.g (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
      (-(TubaWenzl.Param.orth 2 q h).eta) i)⁻¹ :
      (BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
        (-(TubaWenzl.Param.orth 2 q h).eta) n)ˣ), ?_⟩
    rw [hinv, strandHom_g, gStrand_val, gStrand_inv_val, conjTranspose_placeVal,
      conjTranspose_orth_two_X hq]
  | hginv i =>
    refine ⟨((BWMAlgebra.g (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
      (-(TubaWenzl.Param.orth 2 q h).eta) i) :
      (BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
        (-(TubaWenzl.Param.orth 2 q h).eta) n)ˣ), ?_⟩
    rw [hinv, strandHom_g, gStrand_val, gStrand_inv_val,
      conjTranspose_placeVal, ← conjTranspose_orth_two_X hq]
    congr 1
    funext K L
    simp [conjTranspose]
  | he i =>
    refine ⟨BWMAlgebra.e _ _ _ i, ?_⟩
    rw [strandHom_e, eStrand_val, conjTranspose_placeVal]
    congr 1
    funext K L
    simp only [conjTranspose, orth_two_cupCap_apply]
    split_ifs <;> simp_all
  | hadd a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    refine ⟨a' + b', ?_⟩
    rw [map_add, map_add, WordSystem.add_val, WordSystem.add_val, ha, hb]
    funext K L
    simp [conjTranspose]
  | hmul a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    refine ⟨b' * a', ?_⟩
    rw [map_mul, map_mul, end_mul_val, end_mul_val, conjTranspose_comp, ha, hb]

/-- **Faithfulness.** A relation of the model tower of `O(2)` at `‖q‖ = 1` holds in the matrices. -/
theorem eq_zero_of_genHom_modelTower (hq : ‖(q : ℂ)‖ = 1) {n : ℕ}
    {x : BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
      (-(TubaWenzl.Param.orth 2 q h).eta) n}
    (hx : (orth one_le_two q h).modelTower.genHom n x = 0) :
    ((orth one_le_two q h).strandHom n x).1 = 0 := by
  obtain ⟨y, hy⟩ := exists_conjTranspose hq n x
  have e := congrArg ((orth one_le_two q h).modelTower.trace n)
    (show (orth one_le_two q h).modelTower.genHom n (y * x) = 0 by rw [map_mul, hx, mul_zero])
  rw [genHom_modelTower, AlgHom.comp_apply, powAlgHom_apply, map_zero, trace_modelTower,
    map_eq_zero_iff _ (orth one_le_two q h).bijective_algebraMap_unit.1, map_mul, end_mul_val,
    charged_apply] at e
  have hw : ∀ L : List (Fin 2), wordWeight (orth one_le_two q h).μ L = 1 := fun L => by
    induction L with
    | nil => simp [wordWeight]
    | cons a L ih => simpa [wordWeight, orth_two_μ] using ih
  simp only [hw, one_mul, WordArray.comp_apply, hy, conjTranspose, Complex.mul_conj] at e
  rw [← Complex.ofReal_zero] at e
  simp only [← Complex.ofReal_sum, Complex.ofReal_inj] at e
  funext K L
  by_contra hne
  obtain ⟨hK, hL⟩ := WordSystem.val_mem_space ((orth one_le_two q h).strandHom n x) K L hne
  have e1 := (Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).1 e K (mem_words.2 hK)
  exact hne (Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ => Complex.normSq_nonneg _).1 e1 L (mem_words.2 hL)))

end BraidDatum

end KazhdanWenzl

namespace KazhdanWenzl.BraidDatum

open WordArray

variable {q : ℂˣ} {h : 1 + TubaWenzl.qInt q (2 - 1) ≠ 0}

/-- An array on two strands that keeps the word `00`, on some strands of a longer word, keeps the
word that repeats `0`, with the same coefficient. -/
theorem placeVal_replicate {n i : ℕ} (hi : i + 2 ≤ n) {f : Arr ℂ (Fin 2)} {c : ℂ}
    (hf : ∀ M, f [0, 0] M = if M = [0, 0] then c else 0) (L : List (Fin 2)) :
    placeVal i 2 n f (List.replicate n 0) L = if L = List.replicate n 0 then c else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = i + (2 + j) := ⟨n - i - 2, by omega⟩
  simp only [placeVal, padL, padR, kron_apply, one_apply, 
    List.take_replicate, List.drop_replicate, min_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.length_replicate, and_true]
  rw [show List.replicate 2 (0 : Fin 2) = [0, 0] from rfl, hf]
  by_cases hL : L = List.replicate (i + (2 + j)) 0
  · subst hL
    simp [List.take_replicate, List.drop_replicate]
  · rw [if_neg hL]
    by_contra hne
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at hne
    split_ifs at hne with h1 h2 h3
    all_goals first
      | exact hne rfl
      | refine hL ?_
    rw [List.replicate_add, List.replicate_add, show List.replicate 2 (0 : Fin 2) = [0, 0] from rfl]
    conv_lhs => rw [← List.take_append_drop i L, ← List.take_append_drop 2 (L.drop i)]
    simp_all

/-- On the word that repeats one letter the matrices of `O(2)` are scalars. -/
theorem exists_apply_replicate (n : ℕ)
    (x : BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
      (-(TubaWenzl.Param.orth 2 q h).eta) n) :
    ∃ c : ℂ, ∀ L, ((orth one_le_two q h).strandHom n x).1 (List.replicate n 0) L =
      if L = List.replicate n 0 then c else 0 := by
  have hX : ∀ M, (orth one_le_two q h).X [0, 0] M = if M = [0, 0] then (q : ℂ) else 0 := fun M => by
    rw [orth_two_X_apply]
    by_cases hM : M = [0, 0]
    · subst hM; simp
    · simp [hM]
  have hC : ∀ M, (orth one_le_two q h).cupCap [0, 0] M = if M = [0, 0] then (0 : ℂ) else 0 :=
    fun M => by rw [orth_two_cupCap_apply]; simp
  induction x using BWMAlgebra.induction with
  | halg s =>
    refine ⟨s, fun L => ?_⟩
    rw [AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, end_smul_val, end_one_val, Pi.smul_apply,
      one_apply, List.length_replicate, and_true, smul_eq_mul]
    by_cases hL : L = List.replicate n 0
    · simp [hL]
    · simp [hL, Ne.symm hL]
  | hg i =>
    refine ⟨q, fun L => ?_⟩
    rw [strandHom_g, gStrand_val]
    exact placeVal_replicate (by omega) hX L
  | hginv i =>
    refine ⟨(q : ℂ) - (TubaWenzl.Param.orth 2 q h).eta, fun L => ?_⟩
    rw [BWMAlgebra.g_inv_eq, map_sub, map_smul, map_sub, map_one, strandHom_g, strandHom_e,
      WordSystem.sub_val, end_smul_val, WordSystem.sub_val, end_one_val, gStrand_val, eStrand_val]
    simp only [Pi.sub_apply, Pi.smul_apply, one_apply, List.length_replicate, and_true, smul_eq_mul,
      placeVal_replicate (show i.val + 2 ≤ n by omega) hX L,
      placeVal_replicate (show i.val + 2 ≤ n by omega) hC L]
    by_cases hL : L = List.replicate n 0
    · simp only [hL, if_true]; ring
    · simp [hL, Ne.symm hL]
  | he i =>
    refine ⟨0, fun L => ?_⟩
    rw [strandHom_e, eStrand_val]
    exact placeVal_replicate (by omega) hC L
  | hadd a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c + c', fun L => ?_⟩
    rw [map_add, WordSystem.add_val, Pi.add_apply, Pi.add_apply, hc, hc']
    split_ifs <;> simp
  | hmul a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c' * c, fun L => ?_⟩
    rw [map_mul, end_mul_val, WordArray.comp_apply,
      Finset.sum_eq_single_of_mem (List.replicate n 0) (mem_words.2 List.length_replicate)
        fun J _ hJ => by rw [hc', if_neg hJ, zero_mul], hc', hc, if_pos rfl]
    split_ifs <;> simp

/-- On the word that repeats one letter a product of matrices of `O(2)` is that of the
coefficients. -/
theorem apply_replicate_mul (n : ℕ)
    (x y : BWMAlgebra ℂ (TubaWenzl.Param.orth 2 q h).r (TubaWenzl.Param.orth 2 q h).d
      (-(TubaWenzl.Param.orth 2 q h).eta) n) :
    ((orth one_le_two q h).strandHom n (x * y)).1 (List.replicate n 0) (List.replicate n 0) =
      ((orth one_le_two q h).strandHom n y).1 (List.replicate n 0) (List.replicate n 0) *
        ((orth one_le_two q h).strandHom n x).1 (List.replicate n 0) (List.replicate n 0) := by
  obtain ⟨c, hc⟩ := exists_apply_replicate (h := h) n y
  rw [map_mul, end_mul_val, WordArray.comp_apply,
    Finset.sum_eq_single_of_mem (List.replicate n 0) (mem_words.2 List.length_replicate)
      fun J _ hJ => by rw [hc, if_neg hJ, zero_mul]]

end KazhdanWenzl.BraidDatum

namespace TubaWenzl

open KazhdanWenzl

universe v u

/-- In a power tower with the parameters of `O(2)` at `‖q‖ = 1` whose tangles span, every power
has a simple summand that has no morphism to a lower power. -/
theorem Tower.IsPowerTower.exists_simple_summand_orthogonal_two {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [BraidedCategory D] [IsSemisimple D] [IsTensor ℂ D] {V : D} {p : ExactPairing V V} {q : ℂˣ}
    {h : 1 + qInt q (2 - 1) ≠ 0}
    {T : Tower (Param.orth 2 q h) fun n => CategoryTheory.End (lpow V n)}
    (hT : T.IsPowerTower p 1) (hq : ‖(q : ℂ)‖ = 1)
    (hspan : ∀ n m, Submodule.span ℂ {f | IsTangleValue p n m f} = ⊤) (n : ℕ) :
    ∃ Q : D, Simple Q ∧ (∃ f : Q ⟶ lpow V n, f ≠ 0) ∧
      ∀ m < n, ∀ f : Q ⟶ lpow V m, f = 0 := by
  have := IsLocallyFinite.hasKernels ℂ D
  let B := BraidDatum.orth one_le_two q h
  have hgen := hT.genHom_surjective_of_span one_ne_zero fun n => hspan n n
  let coef : BWMAlgebra ℂ (Param.orth 2 q h).r (Param.orth 2 q h).d (-(Param.orth 2 q h).eta) n →
      ℂ := fun x => (B.strandHom n x).1 (List.replicate n 0) (List.replicate n 0)
  have hsub : ∀ x y, T.genHom n x = T.genHom n y → coef x = coef y := fun x y hxy => by
    have h0 := BraidDatum.eq_zero_of_genHom_modelTower hq (T.genHom_eq_zero_of_eq_zero B.modelTower
      TensorCat.IsTensor.unit_end.1 B.isNondegenerate_modelTower B.genHom_modelTower_surjective
      (x := x - y) (by rw [map_sub, hxy, sub_self]))
    have e := congrFun (congrFun h0 (List.replicate n 0)) (List.replicate n 0)
    rw [map_sub, WordSystem.sub_val, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply] at e
    exact sub_eq_zero.1 e
  let χ : CategoryTheory.End (lpow V n) → ℂ := fun a => coef (hgen n a).choose
  have hχ : ∀ x, χ (T.genHom n x) = coef x := fun x =>
    hsub _ _ (hgen n (T.genHom n x)).choose_spec
  have hadd : ∀ a b, χ (a + b) = χ a + χ b := fun a b => by
    obtain ⟨x, rfl⟩ := hgen n a
    obtain ⟨y, rfl⟩ := hgen n b
    rw [← map_add, hχ, hχ, hχ]
    simp only [coef, map_add]
    rw [WordSystem.add_val, Pi.add_apply, Pi.add_apply]
  have hmul : ∀ a b, χ (a * b) = χ b * χ a := fun a b => by
    obtain ⟨x, rfl⟩ := hgen n a
    obtain ⟨y, rfl⟩ := hgen n b
    rw [← map_mul, hχ, hχ, hχ]
    exact BraidDatum.apply_replicate_mul n x y
  have hone : χ 1 = 1 := by
    rw [← map_one (T.genHom n), hχ]
    simp [coef, WordArray.one_apply]
  have hzero : χ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linear_combination -this
  have hlow : ∀ m < n, ∀ (a : lpow V n ⟶ lpow V m) (b : lpow V m ⟶ lpow V n),
      χ (a ≫ b : CategoryTheory.End (lpow V n)) = 0 := by
    intro m hm a b
    by_cases hmod : m % 2 = n % 2
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨x, y, hxy⟩ := hT.exists_comp_eq_mul_e_mul one_ne_zero (show m ≤ n' by omega)
        (by omega) a b
      rw [hxy, hmul, hmul]
      have he : χ (T.e n') = 0 := by
        rw [← T.genHom_eLast, hχ]
        simp only [coef, B, BWMAlgebra.eLast, BraidDatum.strandHom_e, BraidDatum.eStrand_val]
        exact (BraidDatum.placeVal_replicate (show n' + 2 ≤ n' + 2 from le_rfl) (c := 0)
          (fun M => by rw [BraidDatum.orth_two_cupCap_apply]; simp) _).trans (if_pos rfl)
      rw [he, zero_mul, mul_zero]
    · have hab : (a ≫ b : lpow V n ⟶ lpow V n) = 0 := by
        rw [eq_zero_of_span (hspan n m) (fun e => hmod e.symm) a, zero_comp]
      exact (congrArg χ hab).trans hzero
  obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (lpow V n)
  let P : Fin l → CategoryTheory.End (lpow V n) := fun i => (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv
  have hsum : ∑ i, P i = 1 := by
    calc ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 _ := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
  obtain ⟨i, hi⟩ : ∃ i, χ (P i) ≠ 0 := by
    by_contra hne
    push Not at hne
    let χ' : CategoryTheory.End (lpow V n) →+ ℂ :=
      { toFun := χ, map_zero' := hzero, map_add' := hadd }
    refine one_ne_zero (α := ℂ) ?_
    rw [← hone, ← hsum, show χ (∑ i, P i) = ∑ i, χ (P i) from map_sum χ' P _]
    exact Finset.sum_eq_zero fun i _ => hne i
  refine ⟨Q i, hQ i, ⟨b.ι i ≫ e.inv, fun h0 => hi ?_⟩, fun m hm f => ?_⟩
  · have : P i = 0 := by
      show (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = 0
      rw [h0, comp_zero]
    rw [this, hzero]
  · by_contra hf
    obtain ⟨g, hg⟩ := exists_retraction_of_ne_zero ℂ (hQ i) hf
    refine hi ?_
    rw [show P i = ((e.hom ≫ b.π i) ≫ f) ≫ (g ≫ b.ι i ≫ e.inv) by
      simp only [P, Category.assoc, reassoc_of% hg]]
    exact hlow m hm _ _

/-- **No finite quotient with the parameters of `O(2)`.** -/
theorem IsKauffmanQuotient.not_finite_of_orthogonal_two {D : Type u} [Category.{v} D] [Abelian D]
    [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [BraidedCategory D] [IsSemisimple D] [IsTensor ℂ D] {V : D} {q : ℂ} (hq : IsOfFinOrder q)
    (hq2 : q ^ 2 ≠ 1)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) q (1 + (q - q⁻¹) / (q - q⁻¹))) :
    ¬ (GrothendieckRing.simpleClasses D).Finite := by
  intro hfin
  have hq0 : q ≠ 0 := hq.isUnit.ne_zero
  have hz : q - q⁻¹ ≠ 0 := fun e => hq2 <| by
    rw [sq]
    nth_rw 2 [sub_eq_zero.1 e]
    exact mul_inv_cancel₀ hq0
  have hd : 1 + (q - q⁻¹) / (q - q⁻¹) = 2 := by rw [div_self hz]; norm_num
  obtain ⟨p, hsk, hk1, hk2, hloop, hspan⟩ := hK.exists_pairing_span
  let := p
  have h : SelfDual.CrossingData (k := ℂ) V q (-q⁻¹) q⁻¹ (1 + (q - q⁻¹) / (q - q⁻¹)) :=
    IsKauffmanQuotient.crossingData p hq0 hq0 hK.loop_relation hsk hk1 hk2 hloop
  have hd0 : 1 + (q - q⁻¹) / (q - q⁻¹) ≠ 0 := by rw [hd]; norm_num
  have hγ : ((1 : ℂˣ) : ℂ) ^ 2 = -(q * -q⁻¹) := by
    rw [mul_neg, neg_neg, mul_inv_cancel₀ hq0, Units.val_one, one_pow]
  have hq1 : qInt (Units.mk0 q hq0) (2 - 1) = 1 := by simp [qInt]
  have hP : h.param hd0 hγ =
      Param.orth 2 (Units.mk0 q hq0) (by rw [hq1]; norm_num) := by
    simp only [SelfDual.CrossingData.param, Param.orth, Param.mk.injEq]
    exact ⟨Units.ext (by simp), Units.ext (by simp [SelfDual.CrossingData.coe_rParam]),
      by rw [hq1, hd]; norm_num⟩
  obtain ⟨T, hT⟩ : ∃ T : Tower (Param.orth 2 (Units.mk0 q hq0) (by rw [hq1]; norm_num))
      fun n => CategoryTheory.End (lpow V n), T.IsPowerTower p 1 := by
    suffices ∀ Q : Param ℂ, Q = Param.orth 2 (Units.mk0 q hq0) (by rw [hq1]; norm_num) →
        ∀ T : Tower Q fun n => CategoryTheory.End (lpow V n), T.IsPowerTower p 1 →
        ∃ T : Tower (Param.orth 2 (Units.mk0 q hq0) (by rw [hq1]; norm_num))
          fun n => CategoryTheory.End (lpow V n), T.IsPowerTower p 1 from
      this _ hP _ (by simpa using h.isPowerTower_tower hd0 hγ)
    rintro Q rfl T hT
    exact ⟨T, hT⟩
  choose Q hQ f hf using fun n => hT.exists_simple_summand_orthogonal_two
    (Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one q) hq.orderOf_pos.ne') hspan n
  refine Set.infinite_range_of_injective (f := fun n => GrothendieckRing.mk (Q n)) ?_
    (hfin.subset (by rintro _ ⟨n, rfl⟩; exact ⟨Q n, hQ n, rfl⟩))
  intro m n hmn
  obtain ⟨φ⟩ := GrothendieckRing.nonempty_iso_of_mk_eq ℂ hmn
  have key : ∀ a b : ℕ, a < b → IsEmpty (Q a ≅ Q b) := fun a b hab => ⟨fun φ => by
    obtain ⟨g, hg⟩ := f a
    have h0 := hf b a hab (φ.inv ≫ g)
    exact hg (by rw [← Category.id_comp g, ← φ.hom_inv_id, Category.assoc, h0, comp_zero])⟩
  rcases lt_trichotomy m n with hlt | heq | hlt
  · exact ((key m n hlt).false φ).elim
  · exact heq
  · exact ((key n m hlt).false φ.symm).elim

end TubaWenzl
