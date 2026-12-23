import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidDatumKauffman

/-!
# Which Kauffman braidings are braiding data on words

A braiding datum on words in the letters `ι`, `KazhdanWenzl.BraidDatum`, is a Kauffman braiding on
`V = ι → k` by `Published3.Links.BraidDatum.toKauffman`. The datum has two conditions that
`Published3.KauffmanBraiding` leaves out: its circle has the value `d` of its parameters, and its
charge is a family of scalars on the letters. These are the only differences.

## Main definitions

* `Published3.Links.BraidDatum.ofMatrices`: the braiding datum of matrices with these conditions.

## Main results

* `Published3.Links.BraidDatum.charge_toKauffman`: the charge of a datum is the official one.
* `Published3.Links.BraidDatum.toKauffman_crossing_symm`: the inverse crossing.
* `Published3.Links.BraidDatum.toKauffman_injective`: a datum is determined by its braiding.
* `Published3.Links.BraidDatum.exists_toKauffman_eq_iff`: a Kauffman braiding on `ι → k` comes from
  a datum if and only if its circle has the value `d` and its charge is diagonal.
-/

open KazhdanWenzl KazhdanWenzl.WordArray
open scoped TensorProduct

namespace Published3.Links.BraidDatum

variable {k ι : Type*}

/-- The matrix of an array on the words that `u` and `v` list. -/
def arrayMatrix {A B : Type*} (u : A → List ι) (v : B → List ι) (f : Arr k ι) : Matrix B A k :=
  Matrix.of fun b a => f (u a) (v b)

/-- The empty word. -/
def word₀ (_ : Unit) : List ι := []

/-- The words of one letter. -/
def word₁ (i : ι) : List ι := [i]

/-- The words of two letters. -/
def word₂ (x : ι × ι) : List ι := [x.1, x.2]

/-- The words of three letters. -/
def word₃ (x : (ι × ι) × ι) : List ι := [x.1.1, x.1.2, x.2]

private theorem exists_word₀ (K : List ι) (h : K.length = 0) : ∃ x, word₀ x = K :=
  ⟨(), (List.length_eq_zero_iff.1 h).symm⟩

private theorem exists_word₁ (K : List ι) (h : K.length = 1) : ∃ x, word₁ x = K :=
  let ⟨i, h⟩ := List.length_eq_one_iff.1 h
  ⟨i, h.symm⟩

private theorem exists_word₂ (K : List ι) (h : K.length = 2) : ∃ x, word₂ x = K :=
  let ⟨i, j, h⟩ := List.length_eq_two.1 h
  ⟨(i, j), h.symm⟩

private theorem exists_word₃ (K : List ι) (h : K.length = 3) : ∃ x, word₃ x = K :=
  let ⟨i, j, l, h⟩ := List.length_eq_three.1 h
  ⟨((i, j), l), h.symm⟩

variable [Field k]

/-- An array of given degrees is determined by its matrix. -/
theorem eq_of_arrayMatrix {A B : Type*} {u : A → List ι} {v : B → List ι} {m n : ℕ}
    (hu : ∀ K, K.length = m → ∃ a, u a = K) (hv : ∀ L, L.length = n → ∃ b, v b = L)
    {f g : Arr k ι} (hf : f ∈ space k ι m n) (hg : g ∈ space k ι m n)
    (h : arrayMatrix u v f = arrayMatrix u v g) : f = g := by
  refine space_ext hf hg fun K L hK hL => ?_
  obtain ⟨a, rfl⟩ := hu K hK
  obtain ⟨b, rfl⟩ := hv L hL
  exact congrFun (congrFun h b) a

variable [DecidableEq ι]

private theorem arrayMatrix_padR (f : Arr k ι) :
    arrayMatrix word₃ word₃ (padR 2 2 f 1) = onFirstTwo (arrayMatrix word₂ word₂ f) := by
  ext x y
  simp [arrayMatrix, word₃, word₂, onFirstTwo_apply, padR, kron_apply, one_apply, eq_comm]

private theorem arrayMatrix_padL (f : Arr k ι) :
    arrayMatrix word₃ word₃ (padL 1 f) = onLastTwo (arrayMatrix word₂ word₂ f) := by
  ext x y
  simp [arrayMatrix, word₃, word₂, onLastTwo_apply, padL, kron_apply, one_apply, eq_comm]

private theorem arrayMatrix_one : arrayMatrix word₁ word₁ (one k ι 1) = 1 := by
  ext x y
  simp [arrayMatrix, word₁, one_apply, Matrix.one_apply, eq_comm]

variable [Fintype ι]

private theorem arrayMatrix_comp_zero {A C : Type*} (u : A → List ι) (w : C → List ι)
    (f g : Arr k ι) :
    arrayMatrix u w (comp 0 f g) = arrayMatrix word₀ w g * arrayMatrix u word₀ f := by
  ext
  simp [arrayMatrix, word₀, comp_apply, words_zero, Matrix.mul_apply, mul_comm]

private theorem arrayMatrix_comp_two {A C : Type*} (u : A → List ι) (w : C → List ι)
    (f g : Arr k ι) :
    arrayMatrix u w (comp 2 f g) = arrayMatrix word₂ w g * arrayMatrix u word₂ f := by
  ext
  simp [arrayMatrix, word₂, comp_two_apply, Matrix.mul_apply, mul_comm]

private theorem arrayMatrix_comp_three {A C : Type*} (u : A → List ι) (w : C → List ι)
    (f g : Arr k ι) :
    arrayMatrix u w (comp 3 f g) = arrayMatrix word₃ w g * arrayMatrix u word₃ f := by
  ext
  simp [arrayMatrix, word₃, comp_three_apply, Matrix.mul_apply, mul_comm]

variable {P : TubaWenzl.Param k} (M : KauffmanMatrices P.eta P.r ι)

/-- The crossing with given matrices. -/
def crossingArr : Arr k ι
  | [a, b], [c, d] => M.crossing.val (c, d) (a, b)
  | _, _ => 0

/-- The cup with given matrices. -/
def cupArr : Arr k ι
  | [], [a, b] => M.cup (a, b)
  | _, _ => 0

/-- The cap with given matrices. -/
def capArr : Arr k ι
  | [a, b], [] => M.cap (a, b)
  | _, _ => 0

private theorem crossingArr_mem : crossingArr M ∈ space k ι 2 2 := fun K L h => by
  unfold crossingArr at h
  split at h
  exacts [⟨rfl, rfl⟩, absurd rfl h]

private theorem cupArr_mem : cupArr M ∈ space k ι 0 2 := fun K L h => by
  unfold cupArr at h
  split at h
  exacts [⟨rfl, rfl⟩, absurd rfl h]

private theorem capArr_mem : capArr M ∈ space k ι 2 0 := fun K L h => by
  unfold capArr at h
  split at h
  exacts [⟨rfl, rfl⟩, absurd rfl h]

private theorem arrayMatrix_crossingArr :
    arrayMatrix word₂ word₂ (crossingArr M) = M.crossing.val := rfl

private theorem arrayMatrix_cupArr :
    arrayMatrix word₀ word₂ (cupArr M) = Matrix.of fun x _ => M.cup x := rfl

private theorem arrayMatrix_capArr :
    arrayMatrix word₂ word₀ (capArr M) = Matrix.of fun _ x => M.cap x := rfl

private theorem arrayMatrix_padL_cupArr :
    arrayMatrix word₁ word₃ (padL 1 (cupArr M)) = M.cupLast := by
  ext x y
  simp [arrayMatrix, word₁, word₃, padL, kron_apply, one_apply, KauffmanMatrices.cupLast, cupArr,
    eq_comm]

private theorem arrayMatrix_padR_cupArr :
    arrayMatrix word₁ word₃ (padR 0 2 (cupArr M) 1) = M.cupFirst := by
  ext x y
  simp [arrayMatrix, word₁, word₃, padR, kron_apply, one_apply, KauffmanMatrices.cupFirst, cupArr,
    eq_comm]

private theorem arrayMatrix_padL_capArr :
    arrayMatrix word₃ word₁ (padL 1 (capArr M)) = M.capLast := by
  ext y x
  simp [arrayMatrix, word₁, word₃, padL, kron_apply, one_apply, KauffmanMatrices.capLast, capArr,
    eq_comm]

private theorem arrayMatrix_padR_capArr :
    arrayMatrix word₃ word₁ (padR 2 0 (capArr M) 1) = M.capFirst := by
  ext y x
  simp [arrayMatrix, word₁, word₃, padR, kron_apply, one_apply, KauffmanMatrices.capFirst, capArr,
    eq_comm]

/-- The braiding datum of matrices with a diagonal charge. -/
noncomputable def ofMatrices (hd : M.cap ⬝ᵥ M.cup = P.d) (μ : ι → k)
    (hμ : ∀ i l, ∑ j, M.cup (i, j) * M.cap (l, j) = if i = l then μ i else 0)
    (hX : ∀ x y, μ x.1 * μ x.2 * M.crossing.val y x = μ y.1 * μ y.2 * M.crossing.val y x)
    (hC : ∀ x, M.cup x = μ x.1 * μ x.2 * M.cup x)
    (hD : ∀ x, μ x.1 * μ x.2 * M.cap x = M.cap x) : BraidDatum P ι where
  X := crossingArr M
  C := cupArr M
  D := capArr M
  μ := μ
  X_mem := crossingArr_mem M
  C_mem := cupArr_mem M
  D_mem := capArr_mem M
  loop := by
    refine eq_of_arrayMatrix exists_word₀ exists_word₀ (comp_mem (cupArr_mem M) (capArr_mem M))
      (Submodule.smul_mem _ _ (one_mem 0)) ?_
    rw [arrayMatrix_comp_two, arrayMatrix_cupArr, arrayMatrix_capArr]
    ext
    simpa [arrayMatrix, word₀, one_apply, Matrix.mul_apply, dotProduct] using hd
  quad := by
    refine eq_of_arrayMatrix exists_word₂ exists_word₂ (comp_mem (crossingArr_mem M)
      (crossingArr_mem M)) (Submodule.sub_mem _ (Submodule.add_mem _ (one_mem 2)
        (Submodule.smul_mem _ _ (crossingArr_mem M)))
        (Submodule.smul_mem _ _ (comp_mem (capArr_mem M) (cupArr_mem M)))) ?_
    change _ = pairMatrix (one k ι 2) + P.eta • M.crossing.val -
      (P.eta * (P.r : k)⁻¹) • arrayMatrix word₂ word₂ (comp 0 (capArr M) (cupArr M))
    have h := congrArg (M.crossing.val * ·) M.skein
    have h1 : (Matrix.of fun x (_ : Unit) => M.cup x) * (Matrix.of fun (_ : Unit) x => M.cap x) =
        M.cupCap := by
      ext
      simp [Matrix.mul_apply, KauffmanMatrices.cupCap, Matrix.vecMulVec_apply]
    simp only [Matrix.mul_sub, Units.mul_inv, Matrix.mul_smul, Matrix.mul_one] at h
    rw [arrayMatrix_comp_two, arrayMatrix_comp_zero, arrayMatrix_crossingArr, arrayMatrix_capArr,
      arrayMatrix_cupArr, pairMatrix_one, h1, sub_eq_iff_eq_add.1 h]
    change P.eta • (M.crossing.val - M.crossing.val * M.cupCap) + 1 = _
    rw [M.crossing_mul_cupCap, Units.val_inv_eq_inv_val]
    module
  twist_C := by
    refine eq_of_arrayMatrix exists_word₀ exists_word₂ (comp_mem (cupArr_mem M)
      (crossingArr_mem M)) (Submodule.smul_mem _ _ (cupArr_mem M)) ?_
    rw [arrayMatrix_comp_two, arrayMatrix_crossingArr]
    change _ = (P.r : k)⁻¹ • arrayMatrix word₀ word₂ (cupArr M)
    rw [arrayMatrix_cupArr]
    ext x
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun M.kink x
  twist_D := by
    refine eq_of_arrayMatrix exists_word₂ exists_word₀ (comp_mem (crossingArr_mem M)
      (capArr_mem M)) (Submodule.smul_mem _ _ (capArr_mem M)) ?_
    rw [arrayMatrix_comp_two, arrayMatrix_crossingArr]
    change _ = (P.r : k)⁻¹ • arrayMatrix word₂ word₀ (capArr M)
    rw [arrayMatrix_capArr]
    ext _ x
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun M.vecMul_crossing x
  braid := by
    have h1 := padR_mem (crossingArr_mem M) 1
    have h2 := padL_mem 1 (crossingArr_mem M)
    refine eq_of_arrayMatrix exists_word₃ exists_word₃ (comp_mem (comp_mem h1 h2) h1)
      (comp_mem (comp_mem h2 h1) h2) ?_
    simp only [arrayMatrix_comp_three, arrayMatrix_padR, arrayMatrix_padL,
      arrayMatrix_crossingArr, ← Matrix.mul_assoc, M.braid]
  snake₁ := by
    refine eq_of_arrayMatrix exists_word₁ exists_word₁ (comp_mem (padL_mem 1 (cupArr_mem M))
      (padR_mem (capArr_mem M) 1)) (one_mem 1) ?_
    rw [arrayMatrix_comp_three, arrayMatrix_padL_cupArr, arrayMatrix_padR_capArr,
      M.capFirst_mul_cupLast, arrayMatrix_one]
  snake₂ := by
    refine eq_of_arrayMatrix exists_word₁ exists_word₁ (comp_mem (padR_mem (cupArr_mem M) 1)
      (padL_mem 1 (capArr_mem M))) (one_mem 1) ?_
    rw [arrayMatrix_comp_three, arrayMatrix_padR_cupArr, arrayMatrix_padL_capArr,
      M.capLast_mul_cupFirst, arrayMatrix_one]
  slideC₁ := by
    refine eq_of_arrayMatrix exists_word₁ exists_word₃ (comp_mem (comp_mem
      (padL_mem 1 (cupArr_mem M)) (padR_mem (crossingArr_mem M) 1))
        (padL_mem 1 (crossingArr_mem M))) (padR_mem (cupArr_mem M) 1) ?_
    rw [arrayMatrix_comp_three, arrayMatrix_comp_three, arrayMatrix_padL_cupArr,
      arrayMatrix_padR, arrayMatrix_padL, arrayMatrix_crossingArr, arrayMatrix_padR_cupArr,
      M.onLastTwo_onFirstTwo_cupLast]
  slideC₂ := by
    refine eq_of_arrayMatrix exists_word₁ exists_word₃ (comp_mem (comp_mem
      (padR_mem (cupArr_mem M) 1) (padL_mem 1 (crossingArr_mem M)))
        (padR_mem (crossingArr_mem M) 1)) (padL_mem 1 (cupArr_mem M)) ?_
    rw [arrayMatrix_comp_three, arrayMatrix_comp_three, arrayMatrix_padR_cupArr,
      arrayMatrix_padR, arrayMatrix_padL, arrayMatrix_crossingArr, arrayMatrix_padL_cupArr,
      M.onFirstTwo_onLastTwo_cupFirst]
  slideD₁ := by
    refine eq_of_arrayMatrix exists_word₃ exists_word₁ (comp_mem (comp_mem
      (padR_mem (crossingArr_mem M) 1) (padL_mem 1 (crossingArr_mem M)))
        (padR_mem (capArr_mem M) 1)) (padL_mem 1 (capArr_mem M)) ?_
    rw [arrayMatrix_comp_three, arrayMatrix_comp_three, arrayMatrix_padR_capArr,
      arrayMatrix_padR, arrayMatrix_padL, arrayMatrix_crossingArr, arrayMatrix_padL_capArr,
      ← Matrix.mul_assoc, M.capFirst_onLastTwo_onFirstTwo]
  slideD₂ := by
    refine eq_of_arrayMatrix exists_word₃ exists_word₁ (comp_mem (comp_mem
      (padL_mem 1 (crossingArr_mem M)) (padR_mem (crossingArr_mem M) 1))
        (padL_mem 1 (capArr_mem M))) (padR_mem (capArr_mem M) 1) ?_
    rw [arrayMatrix_comp_three, arrayMatrix_comp_three, arrayMatrix_padL_capArr,
      arrayMatrix_padR, arrayMatrix_padL, arrayMatrix_crossingArr, arrayMatrix_padR_capArr,
      ← Matrix.mul_assoc, M.capLast_onFirstTwo_onLastTwo]
  charge := hμ
  X_balanced K L := by
    unfold crossingArr
    split
    · simpa [wordWeight] using hX (_, _) (_, _)
    · rw [mul_zero, mul_zero]
  C_balanced K L := by
    unfold cupArr
    split
    · simpa [wordWeight] using hC (_, _)
    · rw [mul_zero, mul_zero]
  D_balanced K L := by
    unfold capArr
    split
    · simpa [wordWeight] using hD (_, _)
    · rw [mul_zero, mul_zero]

variable (B : BraidDatum P ι)

omit [DecidableEq ι] in
/-- The charge of a cup and a cap in coordinates. -/
theorem chargeOf_capOf_cupOf {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis ι k V)
    (u v : ι → ι → k) (l : ι) :
    chargeOf (capOf b v) (cupOf b u) (b l) = ∑ i, (∑ j, u i j * v l j) • b i := by
  have h (c : V ⊗[k] V) : chargeOf (capOf b v) c (b l) = capRight (capOf b v)
      ((TensorProduct.comm k V V).toLinearMap.rTensor V
        ((TensorProduct.assoc k V V V).symm (b l ⊗ₜ c))) := rfl
  simp [h, cupOf, TensorProduct.tmul_sum, capRight_tmul, capOf_tmul, Finset.sum_smul, smul_smul]

/-- **The charge.** -/
theorem charge_toKauffman (i : ι) :
    (toKauffman B).charge (Pi.single i 1) = B.μ i • Pi.single i 1 := by
  have h := chargeOf_capOf_cupOf (Pi.basisFun k ι) (fun i j => B.C [] [i, j])
    (fun i j => B.D [i, j] []) i
  simp only [B.charge, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.basisFun_apply] at h
  exact h

/-- **The inverse crossing.** The inverse of the crossing of the Kauffman braiding has the
coefficients of the inverse crossing of the datum. -/
theorem toKauffman_crossing_symm (u v : ι) :
    (toKauffman B).crossing.symm (Pi.single u 1 ⊗ₜ Pi.single v 1) =
      ∑ x, ∑ y, B.Xinv [u, v] [x, y] • (Pi.single x 1 ⊗ₜ[k] Pi.single y 1) := by
  have h := squareOp_tmul (Pi.basisFun k ι) (pairMatrix B.Xinv) u v
  simp only [Pi.basisFun_apply, cupOf] at h
  exact h

/-- A braiding datum is determined by its Kauffman braiding. -/
theorem toKauffman_injective : Function.Injective (toKauffman : BraidDatum P ι → _) := by
  intro B B' h
  have hX : B.X = B'.X := by
    refine eq_of_arrayMatrix exists_word₂ exists_word₂ B.X_mem B'.X_mem ?_
    have h1 : squareOp (Pi.basisFun k ι) (pairMatrix B.X) =
        squareOp (Pi.basisFun k ι) (pairMatrix B'.X) :=
      congrArg (fun D => D.crossing.toLinearMap) h
    exact (squareOp (Pi.basisFun k ι)).injective h1
  have hC : B.C = B'.C := by
    refine eq_of_arrayMatrix exists_word₀ exists_word₂ B.C_mem B'.C_mem ?_
    have h1 : cupOf (Pi.basisFun k ι) (fun i j => B.C [] [i, j]) =
        cupOf (Pi.basisFun k ι) fun i j => B'.C [] [i, j] :=
      congrArg KauffmanBraiding.cup h
    ext y x
    have h2 := congrArg
      (fun v => ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k ι)).repr v (y.1, y.2)) h1
    simp only [repr_cupOf] at h2
    exact h2
  have hD : B.D = B'.D := by
    refine eq_of_arrayMatrix exists_word₂ exists_word₀ B.D_mem B'.D_mem ?_
    ext y x
    have h1 := congrArg (fun D => D.cap (Pi.single x.1 1 ⊗ₜ Pi.single x.2 1)) h
    simp only [toKauffman_cap] at h1
    exact h1
  have hμ : B.μ = B'.μ := by
    funext i
    have h1 := congrArg (fun D => D.charge (Pi.single i 1) i) h
    simpa [charge_toKauffman] using h1
  cases B
  cases B'
  simp only at hX hC hD hμ
  subst hX hC hD hμ
  rfl

omit [Fintype ι] in
/-- The coordinates of a tensor after a diagonal operator on both factors. -/
theorem repr_map_diagonal {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis ι k V)
    {f : V →ₗ[k] V} {μ : ι → k} (hf : ∀ i, f (b i) = μ i • b i)
    (t : V ⊗[k] V) (y : ι × ι) : (b.tensorProduct b).repr (TensorProduct.map f f t) y =
      μ y.1 * μ y.2 * (b.tensorProduct b).repr t y := by
  have h : Finsupp.lapply y ∘ₗ (b.tensorProduct b).repr.toLinearMap ∘ₗ TensorProduct.map f f =
      (μ y.1 * μ y.2) • (Finsupp.lapply y ∘ₗ (b.tensorProduct b).repr.toLinearMap) := by
    refine (b.tensorProduct b).ext fun x => ?_
    rw [Module.Basis.tensorProduct_apply']
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hf, LinearMap.smul_apply,
      LinearEquiv.coe_coe, TensorProduct.smul_tmul_smul, map_smul]
    rw [← Module.Basis.tensorProduct_apply', Module.Basis.repr_self]
    by_cases hxy : x = y
    · rw [hxy]
    · simp [hxy]
  exact LinearMap.congr_fun h t

/-- The charge of a Kauffman braiding keeps the cup. -/
theorem map_charge_cup {V : Type*} [AddCommGroup V] [Module k V] {q r : kˣ}
    (D : KauffmanBraiding k V q r) :
    TensorProduct.map D.charge.toLinearMap D.charge.toLinearMap D.cup = D.cup := by
  refine D.eq_of_capLeft fun v => ?_
  have h (c : V ⊗[k] V) : capLeft D.cap ((TensorProduct.assoc k V V V).symm
      (v ⊗ₜ TensorProduct.map D.charge.toLinearMap D.charge.toLinearMap c)) =
        D.charge (chargeOfInv D.cap c v) := by
    induction c using TensorProduct.induction_on with
    | zero => simp [chargeOfInv]
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, capLeft_tmul, chargeOfInv_tmul,
        map_smul, LinearEquiv.coe_coe, D.cap_charge]
    | add x y hx hy =>
      rw [map_add, TensorProduct.tmul_add, map_add, map_add, hx, hy, chargeOfInv_add,
        LinearMap.add_apply, map_add]
  rw [h, D.capLeft_cup]
  exact D.charge.apply_symm_apply v

omit [Fintype ι] [DecidableEq ι] in
/-- A Kauffman braiding is determined by its crossing, cup and cap. -/
private theorem kauffmanBraiding_ext {V : Type*} [AddCommGroup V] [Module k V] {q r : kˣ}
    {D D' : KauffmanBraiding k V q r} (h₁ : D.crossing = D'.crossing) (h₂ : D.cup = D'.cup)
    (h₃ : D.cap = D'.cap) : D = D' := by
  cases D
  cases D'
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

/-- **Which Kauffman braidings come from a braiding datum.** -/
theorem exists_toKauffman_eq_iff (D : KauffmanBraiding k (ι → k) P.q P.r) :
    (∃ B, toKauffman B = D) ↔
      D.cap D.cup = P.d ∧ ∀ i, ∃ c : k, D.charge (Pi.single i 1) = c • Pi.single i 1 := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨toKauffman_cap_cup B, fun i => ⟨_, charge_toKauffman B i⟩⟩
  rintro ⟨hd, h⟩
  choose μ hμ using h
  let b := Pi.basisFun k ι
  have hb : ∀ i, D.charge.toLinearMap (b i) = μ i • b i := fun i => by
    simpa [b] using hμ i
  let M : KauffmanMatrices P.eta P.r ι := KauffmanMatrices.ofBraiding b D
  have hcrossing (x y : ι × ι) :
      M.crossing.val y x = (b.tensorProduct b).repr (D.crossing (b x.1 ⊗ₜ b x.2)) y := by
    have h1 : D.crossing (b x.1 ⊗ₜ b x.2) = cupOf b fun c d => M.crossing.val (c, d) x := by
      rw [← squareOp_tmul]
      exact (LinearMap.congr_fun ((squareOp b).apply_symm_apply D.crossing.toLinearMap) _).symm
    rw [h1]
    exact (repr_cupOf b (fun c d => M.crossing.val (c, d) x) y.1 y.2).symm
  have hloop : M.cap ⬝ᵥ M.cup = P.d := by
    rw [← hd]
    conv_rhs => rw [← (b.tensorProduct b).sum_repr D.cup, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, Module.Basis.tensorProduct_apply', smul_eq_mul, mul_comm]
    rfl
  have hcharge (i l : ι) : ∑ j, M.cup (i, j) * M.cap (l, j) = if i = l then μ i else 0 := by
    have h1 := chargeOf_capOf_cupOf b (fun i j => M.cup (i, j)) (fun i j => M.cap (i, j)) l
    have h2 : ∑ i, (if i = l then μ i else 0) • b i = μ l • b l := by simp
    refine congrFun (KauffmanMatrices.eq_of_sum_smul b (h1.symm.trans (Eq.trans ?_ h2.symm))) i
    rw [← hb l]
    exact congrArg₂ (fun f c => chargeOf f c (b l)) (capOf_coord b D.cap) (cupOf_repr b D.cup)
  have hX (x y : ι × ι) : μ x.1 * μ x.2 * M.crossing.val y x =
      μ y.1 * μ y.2 * M.crossing.val y x := by
    have h1 := LinearMap.congr_fun D.crossing_comp_map_charge (b x.1 ⊗ₜ b x.2)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, hb, hb,
      TensorProduct.smul_tmul_smul, map_smul] at h1
    have h2 := congrArg (fun v => (b.tensorProduct b).repr v y) h1
    simp only [map_smul, repr_map_diagonal b hb, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [hcrossing]
    exact h2
  have hC (x : ι × ι) : M.cup x = μ x.1 * μ x.2 * M.cup x := by
    have h1 := repr_map_diagonal b hb D.cup x
    rwa [map_charge_cup] at h1
  have hD (x : ι × ι) : μ x.1 * μ x.2 * M.cap x = M.cap x := by
    have h1 : D.cap (D.charge (b x.1) ⊗ₜ D.charge (b x.2)) = D.cap (b x.1 ⊗ₜ b x.2) := by
      rw [D.cap_charge, D.cap_charge]
    rw [← LinearEquiv.coe_coe, hb, hb, TensorProduct.smul_tmul_smul, map_smul] at h1
    exact h1
  refine ⟨ofMatrices M hloop μ hcharge hX hC hD, kauffmanBraiding_ext ?_ ?_ ?_⟩
  · refine LinearEquiv.toLinearMap_injective ?_
    change squareOp b (pairMatrix (crossingArr M)) = _
    exact (congrArg (squareOp b) (arrayMatrix_crossingArr M)).trans
      ((squareOp b).apply_symm_apply D.crossing.toLinearMap)
  · change cupOf b (fun i j => cupArr M [] [i, j]) = _
    rw [← cupOf_repr b D.cup]
    rfl
  · change capOf b (fun i j => capArr M [i, j] []) = _
    rw [← capOf_coord b D.cap]
    rfl

end Published3.Links.BraidDatum
