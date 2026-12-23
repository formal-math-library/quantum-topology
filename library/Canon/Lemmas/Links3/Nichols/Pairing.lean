import Canon.Lemmas.Links3.Nichols.BraidedCoproduct
import Canon.Published3.QuantumGroup.WordPairing

/-!
# The bilinear form of the free algebra of a diagonal braiding

The canonical form of a diagonal braiding is constructed on the free algebra by means of the skew
derivations. The product is dual to the braided coproduct. The form for the transposed braiding
matrix is the form with its arguments exchanged, so it is symmetric for a symmetric matrix. For the
matrix of a Cartan datum it is the pairing of the two halves of the quantum group.

## Main definition

* `Published3.Nichols.bilinForm q B`: the form of the free algebra.

## Main results

* `Published3.Nichols.bilinForm_mul_right`: the form at a product.
* `Published3.Nichols.bilinForm_comm`: the form with its arguments exchanged.
* `Published3.Nichols.bilinForm_word_eq`: the pairing of the halves of a quantum group.
* `Published3.Nichols.exists_bilinForm`: the form of the tensor algebra.
-/

namespace Published3.Nichols

open FreeAlgebra LinearMap TensorProduct

variable {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ) (B : I → kˣ)

/-- The bilinear form of the free algebra for the braiding matrix `q` with the values
`(x i | x i) = B i`. The value `(a | b)` is the constant term of `D b a`, where `D` is the
homomorphism from the free algebra to the linear operators on it that sends `x i` to `B i` times the
skew derivation `∂ i`. -/
def bilinForm (q : I → I → kˣ) (B : I → kˣ) : LinearMap.BilinForm k (FreeAlgebra k I) :=
  LinearMap.mk₂ k (fun a b => algebraMapInv
      (FreeAlgebra.lift k (fun i => (B i : k) • rightDerivation q i) b a))
    (fun a a' b => by simp) (fun r a b => by simp) (fun a b b' => by simp) (fun r a b => by simp)

theorem bilinForm_apply (a b : FreeAlgebra k I) : bilinForm q B a b =
    algebraMapInv (FreeAlgebra.lift k (fun i => (B i : k) • rightDerivation q i) b a) :=
  rfl

/-- The form at a word. -/
theorem bilinForm_word (a : FreeAlgebra k I) (w : List I) :
    bilinForm q B a (w.map (ι k)).prod =
      (w.map B).prod * algebraMapInv (wordDerivation q w a) := by
  rw [bilinForm_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, lift_ι_apply,
      wordDerivation_cons, List.map_cons, List.prod_cons]
    simp [smul_smul, mul_comm]

/-- **The form at a product** is given by the braided coproduct `Δ`. -/
theorem bilinForm_mul_right {Δ : FreeAlgebra k I →ₗ[k] FreeAlgebra k I ⊗[k] FreeAlgebra k I}
    (h₁ : Δ 1 = 1 ⊗ₜ 1) (h : ∀ j a, Δ (ι k j * a) = mulCoproduct q j (Δ a))
    (a b c : FreeAlgebra k I) : bilinForm q B a (b * c) =
      mul' k k (TensorProduct.map ((bilinForm q B).flip b) ((bilinForm q B).flip c) (Δ a)) := by
  have hD (c a : FreeAlgebra k I) :
      lTensor _ (FreeAlgebra.lift k (fun i => (B i : k) • rightDerivation q i) c) (Δ a) =
        Δ (FreeAlgebra.lift k (fun i => (B i : k) • rightDerivation q i) c a) := by
    induction c generalizing a with
    | grade0 r => simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, lTensor_smul]
    | grade1 j => simp [lTensor_smul, lTensor_rightDerivation h₁ h]
    | mul c d hc hd =>
      rw [map_mul, Module.End.mul_eq_comp, lTensor_comp_apply, hd, hc, LinearMap.comp_apply]
    | add c d hc hd => simp [lTensor_add, hc, hd]
  have hc : (bilinForm q B).flip c = (algebraMapInv (R := k) (X := I)).toLinearMap ∘ₗ
    FreeAlgebra.lift k (fun i => (B i : k) • rightDerivation q i) c := rfl
  rw [hc, ← rTensor_comp_lTensor, LinearMap.comp_apply, lTensor_comp_apply, hD,
    lTensor_algebraMapInv h₁ h, rTensor_tmul, mul'_apply, mul_one, flip_apply, bilinForm_apply,
    bilinForm_apply, map_mul, Module.End.mul_apply]

/-- A letter at the left of the second argument. -/
theorem bilinForm_ι_mul_right (a b : FreeAlgebra k I) (i : I) :
    bilinForm q B a (ι k i * b) = B i * bilinForm q B (leftDerivation q i a) b := by
  rw [bilinForm_apply, bilinForm_apply, map_mul, lift_ι_apply, Module.End.mul_apply,
    LinearMap.smul_apply, map_smul, smul_eq_mul, ← algebraMapInv_leftDerivation]
  congr 2
  induction b generalizing a with
  | grade0 r => simp
  | grade1 j => simp [rightDerivation_leftDerivation]
  | mul b c hb hc => simp only [map_mul, Module.End.mul_apply, hb, hc]
  | add b c hb hc => simp only [map_add, LinearMap.add_apply, hb, hc]

/-- A letter at the left of the first argument. -/
theorem bilinForm_ι_mul_left (a b : FreeAlgebra k I) (i : I) : bilinForm q B (ι k i * b) a =
    B i * bilinForm q B b (leftDerivation (fun i j => q j i) i a) := by
  induction a using word_induction generalizing b with
  | one => simp [bilinForm_apply]
  | smul r a ha => simp [ha, mul_left_comm]
  | add a c ha hc => simp [ha, hc, mul_add]
  | mul j a ha =>
    obtain rfl | h := eq_or_ne i j
    · simp [bilinForm_ι_mul_right, leftDerivation_mul, ha, mul_add, mul_left_comm]
    · simp [bilinForm_ι_mul_right, leftDerivation_mul, ha, h, h.symm, mul_left_comm]

/-- The form for the transposed matrix has its arguments exchanged. -/
theorem bilinForm_comm (a b : FreeAlgebra k I) :
    bilinForm q B a b = bilinForm (fun i j => q j i) B b a := by
  induction b using word_induction generalizing a with
  | one =>
    induction a using word_induction with
    | one => simp [bilinForm_apply]
    | smul r a ha => simp [ha]
    | add a c ha hc => simp [ha, hc]
    | mul j a ha => rw [bilinForm_ι_mul_right, leftDerivation_one]; simp [bilinForm_apply]
  | smul r b hb => simp [hb]
  | add b c hb hc => simp [hb, hc]
  | mul i b hb => rw [bilinForm_ι_mul_right, hb, bilinForm_ι_mul_left]

open Classical in
/-- The left skew derivation takes away a letter of a word in all ways. -/
theorem leftDerivation_word (i : I) (v : List I) : leftDerivation q i (v.map (ι k)).prod =
    ∑ p : Fin v.length, if v.get p = i then
      ((((v.take p).map (q · i)).prod : kˣ) : k) • ((v.eraseIdx p).map (ι k)).prod else 0 := by
  induction v with
  | nil => simp
  | cons j v ih =>
    rw [List.map_cons, List.prod_cons, leftDerivation_mul, ih, leftDerivation_ι, Finset.mul_sum]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    congr 1
    · simp [eq_comm]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : v.get p = i
      · have hp' : (j :: v).get p.succ = i := hp
        rw [if_pos hp, if_pos hp']
        simp [smul_smul, mul_comm]
      · have hp' : ¬ (j :: v).get p.succ = i := hp
        rw [if_neg hp, if_neg hp', mul_zero]

/-- For the braiding matrix of a Cartan datum, the form is the pairing of the two halves of the
quantum group with `⟨F_i, E_i⟩ = B i`. -/
theorem bilinForm_word_eq (t : kˣ) (C : QuantumGroup.CartanDatum I) (u v : List I) :
    bilinForm (fun i j => t ^ C.pairing i j) B (v.map (ι k)).prod (u.map (ι k)).prod =
      QuantumGroup.wordPairing t C (fun i => B i) u v := by
  induction u generalizing v with
  | nil =>
    rw [QuantumGroup.wordPairing, bilinForm_apply]
    cases v <;> simp
  | cons i u ih =>
    have h (l : List I) :
        (l.map fun j => t ^ C.pairing j i).prod = t ^ (l.map (C.pairing i)).sum := by
      induction l with
      | nil => simp
      | cons j l hl => simp [hl, zpow_add, show C.pairing j i = C.pairing i j from C.symm j i]
    rw [List.map_cons, List.prod_cons, bilinForm_ι_mul_right, leftDerivation_word, map_sum,
      LinearMap.sum_apply, QuantumGroup.wordPairing]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [h]
    split_ifs <;> simp [ih]

section TensorAlgebra

variable {q} {V : Type*} [AddCommGroup V] [Module k V] {c : V ⊗[k] V →ₗ[k] V ⊗[k] V}
  {x : Module.Basis I k V}

omit [DecidableEq I] in
/-- Every matrix is the matrix of a braiding of diagonal type. -/
theorem exists_braiding (q : I → I → kˣ) (x : Module.Basis I k V) :
    ∃ c : V ⊗[k] V →ₗ[k] V ⊗[k] V, ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i :=
  ⟨(x.tensorProduct x).constr k fun p => (q p.1 p.2 : k) • x p.2 ⊗ₜ x p.1, fun i j => by
    rw [← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis]⟩

theorem braidedComul_one : TensorAlgebra.braidedComul c 1 = (1 : TensorAlgebra k V) ⊗ₜ 1 := by
  simp [TensorAlgebra.braidedComul]

/-- The elements of degree one are primitive for the braided coproduct. -/
theorem braidedComul_ι (v : V) : TensorAlgebra.braidedComul c (TensorAlgebra.ι k v) =
    TensorAlgebra.ι k v ⊗ₜ 1 + 1 ⊗ₜ TensorAlgebra.ι k v := by
  simp [TensorAlgebra.braidedComul, TensorAlgebra.braidingLeft, MulOpposite.coe_opLinearEquiv_symm]

variable (hc : ∀ i j, c (x i ⊗ₜ x j) = (q i j : k) • x j ⊗ₜ x i)

include hc

omit [DecidableEq I] in
/-- The braided coproduct of a word with two letters. -/
theorem braidedComul_ι_mul_ι (i j : I) :
    TensorAlgebra.braidedComul c (TensorAlgebra.ι k (x i) * TensorAlgebra.ι k (x j)) =
      (TensorAlgebra.ι k (x i) * TensorAlgebra.ι k (x j)) ⊗ₜ 1 +
        TensorAlgebra.ι k (x i) ⊗ₜ TensorAlgebra.ι k (x j) +
        (q i j : k) • TensorAlgebra.ι k (x j) ⊗ₜ TensorAlgebra.ι k (x i) +
        1 ⊗ₜ (TensorAlgebra.ι k (x i) * TensorAlgebra.ι k (x j)) := by
  simp [TensorAlgebra.braidedComul, TensorAlgebra.braidingLeft, MulOpposite.coe_opLinearEquiv_symm,
    MulOpposite.coe_opLinearEquiv, hc, tmul_add, smul_tmul', add_assoc, add_left_comm]

/-- The product is dual to the braided coproduct of the tensor algebra of a space with a basis in
which the braiding is diagonal. -/
theorem bilinForm_braidedComul (a : TensorAlgebra k V) (b b' : FreeAlgebra k I) :
    bilinForm q B (TensorAlgebra.equivFreeAlgebra x a) (b * b') = mul' k k (TensorProduct.map
      ((bilinForm q B).flip b ∘ₗ (TensorAlgebra.equivFreeAlgebra x).toLinearMap)
      ((bilinForm q B).flip b' ∘ₗ (TensorAlgebra.equivFreeAlgebra x).toLinearMap)
      (TensorAlgebra.braidedComul c a)) := by
  rw [bilinForm_mul_right q B (Δ := TensorProduct.map
      (TensorAlgebra.equivFreeAlgebra x).toLinearMap
      (TensorAlgebra.equivFreeAlgebra x).toLinearMap ∘ₗ
        TensorAlgebra.braidedComul c ∘ₗ (TensorAlgebra.equivFreeAlgebra x).symm.toLinearMap)
    (by simp [TensorAlgebra.braidedComul]) (fun j a => map_braidedComul hc j a),
    TensorProduct.map_comp]
  simp

/-- **The form of the tensor algebra** of a space with a symmetric braiding of diagonal type: the
product is dual to the braided coproduct on both sides. -/
theorem exists_bilinForm (hq : ∀ i j, q i j = q j i) :
    ∃ F : LinearMap.BilinForm k (TensorAlgebra k V),
      (∀ a b, F a b = bilinForm q B (TensorAlgebra.equivFreeAlgebra x a)
        (TensorAlgebra.equivFreeAlgebra x b)) ∧ F 1 1 = 1 ∧
      (∀ i j, F (TensorAlgebra.ι k (x i)) (TensorAlgebra.ι k (x j)) =
        if i = j then (B i : k) else 0) ∧
      (∀ a b b', F a (b * b') = mul' k k (TensorProduct.map (F.flip b) (F.flip b')
        (TensorAlgebra.braidedComul c a))) ∧
      ∀ a a' b, F (a * a') b =
        mul' k k (TensorProduct.map (F a) (F a') (TensorAlgebra.braidedComul c b)) := by
  have hs (a b : FreeAlgebra k I) : bilinForm q B a b = bilinForm q B b a := by
    rw [bilinForm_comm]
    simp only [hq]
  refine ⟨(bilinForm q B).compl₁₂ (TensorAlgebra.equivFreeAlgebra x).toLinearMap
    (TensorAlgebra.equivFreeAlgebra x).toLinearMap, fun _ _ => rfl, by simp [bilinForm_apply],
    fun i j => ?_, fun a b b' => ?_, fun a a' b => ?_⟩
  · by_cases h : i = j
    · simp [bilinForm_apply, h]
    · simp [bilinForm_apply, h, Ne.symm h]
  · rw [compl₁₂_apply]
    simp only [AlgEquiv.toLinearMap_apply, map_mul]
    rw [bilinForm_braidedComul B hc]
    rfl
  · rw [compl₁₂_apply]
    simp only [AlgEquiv.toLinearMap_apply, map_mul]
    rw [hs, bilinForm_braidedComul B hc]
    congr 3 <;> exact LinearMap.ext fun b => hs _ _

end TensorAlgebra

end Published3.Nichols
