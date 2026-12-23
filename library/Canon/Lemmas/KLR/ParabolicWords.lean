import Canon.Lemmas.KLR.BlockSubalgebra
import Canon.Lemmas.KLR.PermWord

/-!
# Words of crossings and monomials in the dots under `ι_{ν,ν'}`

The homomorphism `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` places two diagrams side by side. For
products of crossings along words and monomials in the dots this reads:

* `KLRAlgebra.juxt_tauWord_tmul_tauWord`: `ι(τ_l ⊗ τ_{l'}) = τ_{l ++ (|ν| + l')} 1_{ν,ν'}`, where
  `|ν| + l'` is the word `l'` with every letter raised by `|ν|`;
* `KLRAlgebra.juxt_dotMonomial_tmul_dotMonomial`: `ι(x^e ⊗ x^{e'}) = x^{e ⊕ e'} 1_{ν,ν'}`, for the
  exponents `KLRAlgebra.expAppend e e'` that are `e` on the first `|ν|` strands and `e'` on the
  last `|ν'|`; every family of exponents is of this form, for one pair `(e, e')`
  (`KLRAlgebra.exists_expAppend_eq`, `KLRAlgebra.expAppend_inj`);
* `KLRAlgebra.splitIdem_mul_idem_append`: `1_{ν,ν'} 1_{ij} = 1_{ij}`.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν ν' : Multiset I}

/-! ### Idempotents -/

/-- `1_{ν,ν'} 1_{ij} = 1_{ij}` for a concatenation `ij`. -/
theorem splitIdem_mul_idem_append (i : Seq ν) (j : Seq ν') :
    splitIdem Q ν ν' * idem Q (i.append j) = idem Q (i.append j) := by
  rw [← juxt_idem_tmul_idem, splitIdem_mul_juxt]

/-- A diagram with vertical strands on its right is fixed by `1_{ν,ν'}` on the left. -/
theorem splitIdem_mul_juxtFirst (x : KLRAlgebra Q ν) :
    splitIdem Q ν ν' * juxtFirst Q ν ν' x = juxtFirst Q ν ν' x := by
  rw [← juxtFirst_one, ← map_mul, one_mul]

/-! ### Words of crossings -/

/-- A crossing of the first `|ν|` strands moves into a diagram with vertical strands on its
right. -/
theorem tau_mul_juxtFirst {a : ℕ} (ha : a + 1 < Multiset.card ν) (x : KLRAlgebra Q ν) :
    tau Q (ν + ν') a * juxtFirst Q ν ν' x = juxtFirst Q ν ν' (tau Q ν a * x) := by
  have ha' : a < Multiset.card ν - 1 := by omega
  have ha'' : a < Multiset.card (ν + ν') - 1 := by
    rw [Multiset.card_add]; omega
  rw [tau_of_lt Q ha', tau_of_lt Q ha'', map_mul, juxtFirst_crossSum, mul_assoc,
    splitIdem_mul_juxtFirst]
  rfl

/-- A product of crossings of the first `|ν|` strands moves into a diagram with vertical strands
on its right. -/
theorem tauWord_mul_juxtFirst {l : List ℕ} (hl : ∀ a ∈ l, a + 1 < Multiset.card ν)
    (x : KLRAlgebra Q ν) :
    tauWord Q l * juxtFirst Q ν ν' x = juxtFirst Q ν ν' (tauWord Q l * x) := by
  induction l with
  | nil => rw [tauWord_nil, tauWord_nil, one_mul, one_mul]
  | cons a l ih =>
    rw [tauWord_cons, tauWord_cons, mul_assoc, mul_assoc,
      ih fun b hb => hl b (List.mem_cons_of_mem a hb), tau_mul_juxtFirst Q
          (hl a List.mem_cons_self)]

/-- A product of crossings of the last `|ν'|` strands moves into a diagram with vertical strands
on its left. -/
theorem tauWord_map_add_mul_juxtSecond (l : List ℕ) (y : KLRAlgebra Q ν') :
    tauWord Q (l.map (Multiset.card ν + ·)) * juxtSecond Q ν ν' y =
      juxtSecond Q ν ν' (tauWord Q l * y) := by
  induction l with
  | nil => rw [List.map_nil, tauWord_nil, tauWord_nil, one_mul, one_mul]
  | cons b l ih =>
    rw [List.map_cons, tauWord_cons, tauWord_cons, mul_assoc, mul_assoc, ih, tau_mul_juxtSecond]

/-- The letters of a word of the first part followed by a word of the second part, raised by
`|ν|`, are not the crossing of the two parts. -/
theorem add_one_ne_of_mem_append_map {l l' : List ℕ} (hl : ∀ a ∈ l, a + 1 < Multiset.card ν) :
    ∀ a ∈ l ++ l'.map (Multiset.card ν + ·), a + 1 ≠ Multiset.card ν := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact (hl a h).ne
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h
    omega

/-- **Two words side by side**: `ι_{ν,ν'}(τ_l ⊗ τ_{l'}) = τ_{l ++ (|ν| + l')} 1_{ν,ν'}` for a
word `l` in the crossings of `R(ν)` and any word `l'`. -/
theorem juxt_tauWord_tmul_tauWord {l : List ℕ} (hl : ∀ a ∈ l, a + 1 < Multiset.card ν)
    (l' : List ℕ) :
    juxt Q ν ν' (tauWord Q l ⊗ₜ[k] tauWord Q l') =
      tauWord Q (l ++ l'.map (Multiset.card ν + ·)) * splitIdem Q ν ν' := by
  have h2 : tauWord Q (l'.map (Multiset.card ν + ·)) * splitIdem Q ν ν' =
      juxtSecond Q ν ν' (tauWord Q l') := by
    rw [← juxtSecond_one (ν := ν), tauWord_map_add_mul_juxtSecond, mul_one]
  have h1 : ∀ y : KLRAlgebra Q ν', tauWord Q l * juxtSecond Q ν ν' y =
      juxtFirst Q ν ν' (tauWord Q l) * juxtSecond Q ν ν' y := fun y => by
    calc tauWord Q l * juxtSecond Q ν ν' y
        = tauWord Q l * (juxtFirst Q ν ν' 1 * juxtSecond Q ν ν' y) := by
          rw [juxtFirst_one, splitIdem_mul_juxtSecond]
      _ = juxtFirst Q ν ν' (tauWord Q l) * juxtSecond Q ν ν' y := by
          rw [← mul_assoc, tauWord_mul_juxtFirst Q hl, mul_one]
  rw [juxt_tmul, tauWord_append, mul_assoc, h2, h1]

/-- Two words side by side, with the idempotent on the left:
`ι_{ν,ν'}(τ_l ⊗ τ_{l'}) = 1_{ν,ν'} τ_{l ++ (|ν| + l')}`. -/
theorem juxt_tauWord_tmul_tauWord' {l : List ℕ} (hl : ∀ a ∈ l, a + 1 < Multiset.card ν)
    (l' : List ℕ) :
    juxt Q ν ν' (tauWord Q l ⊗ₜ[k] tauWord Q l') =
      splitIdem Q ν ν' * tauWord Q (l ++ l'.map (Multiset.card ν + ·)) := by
  rw [juxt_tauWord_tmul_tauWord Q hl,
    (commute_splitIdem_of_mem_blockSub Q
      (tauWord_mem_blockSub Q (add_one_ne_of_mem_append_map hl))).eq]

/-! ### Monomials in the dots -/

/-- A dot of the first `|ν|` strands moves into a diagram with vertical strands on its right. -/
theorem dotSum_posLeft_mul_juxtFirst (a : Fin (Multiset.card ν)) (x : KLRAlgebra Q ν) :
    dotSum Q (posLeft ν ν' a) * juxtFirst Q ν ν' x = juxtFirst Q ν ν' (dotSum Q a * x) := by
  rw [map_mul, juxtFirst_dotSum, mul_assoc, splitIdem_mul_juxtFirst]

/-- A dot of the last `|ν'|` strands moves into a diagram with vertical strands on its left. -/
theorem dotSum_posRight_mul_juxtSecond (b : Fin (Multiset.card ν')) (y : KLRAlgebra Q ν') :
    dotSum Q (posRight ν ν' b) * juxtSecond Q ν ν' y = juxtSecond Q ν ν' (dotSum Q b * y) := by
  rw [map_mul, juxtSecond_dotSum, mul_assoc, splitIdem_mul_juxtSecond]

theorem dotSum_posLeft_pow_mul_juxtFirst (a : Fin (Multiset.card ν)) (n : ℕ)
    (x : KLRAlgebra Q ν) :
    dotSum Q (posLeft ν ν' a) ^ n * juxtFirst Q ν ν' x = juxtFirst Q ν ν' (dotSum Q a ^ n * x) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ih, dotSum_posLeft_mul_juxtFirst]

theorem dotSum_posRight_pow_mul_juxtSecond (b : Fin (Multiset.card ν')) (n : ℕ)
    (y : KLRAlgebra Q ν') :
    dotSum Q (posRight ν ν' b) ^ n * juxtSecond Q ν ν' y =
      juxtSecond Q ν ν' (dotSum Q b ^ n * y) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ih, dotSum_posRight_mul_juxtSecond]

/-- The exponents `e ⊕ e'` of a monomial in the dots of `R(ν + ν')`: `e` on the first `|ν|`
strands and `e'` on the last `|ν'|`. -/
noncomputable def expAppend (e : Fin (Multiset.card ν) →₀ ℕ) (e' : Fin (Multiset.card ν') →₀ ℕ) :
    Fin (Multiset.card (ν + ν')) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun c => Fin.append e e' (Fin.cast (Multiset.card_add ν ν') c)

@[simp]
theorem expAppend_posLeft (e : Fin (Multiset.card ν) →₀ ℕ) (e' : Fin (Multiset.card ν') →₀ ℕ)
    (a : Fin (Multiset.card ν)) : expAppend e e' (posLeft ν ν' a) = e a := by
  have h : Fin.cast (Multiset.card_add ν ν') (posLeft ν ν' a) = Fin.castAdd _ a := Fin.ext rfl
  change Fin.append e e' (Fin.cast (Multiset.card_add ν ν') (posLeft ν ν' a)) = e a
  rw [h, Fin.append_left]

@[simp]
theorem expAppend_posRight (e : Fin (Multiset.card ν) →₀ ℕ) (e' : Fin (Multiset.card ν') →₀ ℕ)
    (b : Fin (Multiset.card ν')) : expAppend e e' (posRight ν ν' b) = e' b := by
  have h : Fin.cast (Multiset.card_add ν ν') (posRight ν ν' b) = Fin.natAdd _ b := Fin.ext rfl
  change Fin.append e e' (Fin.cast (Multiset.card_add ν ν') (posRight ν ν' b)) = e' b
  rw [h, Fin.append_right]

/-- The exponents on the two parts are determined by `e ⊕ e'`. -/
theorem expAppend_inj {e₁ e₂ : Fin (Multiset.card ν) →₀ ℕ}
    {e₁' e₂' : Fin (Multiset.card ν') →₀ ℕ} (h : expAppend e₁ e₁' = expAppend e₂ e₂') :
    e₁ = e₂ ∧ e₁' = e₂' := by
  refine ⟨Finsupp.ext fun a => ?_, Finsupp.ext fun b => ?_⟩
  · have := DFunLike.congr_fun h (posLeft ν ν' a)
    rwa [expAppend_posLeft, expAppend_posLeft] at this
  · have := DFunLike.congr_fun h (posRight ν ν' b)
    rwa [expAppend_posRight, expAppend_posRight] at this

/-- Every family of exponents on the strands of `R(ν + ν')` is `e ⊕ e'`. -/
theorem exists_expAppend_eq (e : Fin (Multiset.card (ν + ν')) →₀ ℕ) :
    ∃ (e₁ : Fin (Multiset.card ν) →₀ ℕ) (e₂ : Fin (Multiset.card ν') →₀ ℕ),
      expAppend e₁ e₂ = e := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun a => e (posLeft ν ν' a),
    Finsupp.equivFunOnFinite.symm fun b => e (posRight ν ν' b), Finsupp.ext fun c => ?_⟩
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [expAppend_posLeft]
    rfl
  · rw [expAppend_posRight]
    rfl

/-- The monomial `x^{e ⊕ e'}` is the product of the monomial `x^e` in the dots of the first
`|ν|` strands and the monomial `x^{e'}` in the dots of the last `|ν'|`. -/
theorem dotMonomial_expAppend (e : Fin (Multiset.card ν) →₀ ℕ)
    (e' : Fin (Multiset.card ν') →₀ ℕ) :
    dotMonomial Q (expAppend e e') =
      ((List.finRange (Multiset.card ν)).map fun a =>
          dotSum Q (posLeft ν ν' a) ^ e a).prod *
        ((List.finRange (Multiset.card ν')).map fun b =>
          dotSum Q (posRight ν ν' b) ^ e' b).prod := by
  rw [dotMonomial, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    List.ofFn_congr (Multiset.card_add ν ν'), List.ofFn_add, List.prod_append]
  congr 2
  · refine congrArg List.ofFn (funext fun a => ?_)
    have h : ∀ (h1 : Multiset.card ν + Multiset.card ν' = Multiset.card (ν + ν'))
        (h2 : Multiset.card ν ≤ Multiset.card ν + Multiset.card ν'),
        Fin.cast h1 (Fin.castLE h2 a) = posLeft ν ν' a := fun _ _ => Fin.ext rfl
    rw [h, expAppend_posLeft]
  · refine congrArg List.ofFn (funext fun b => ?_)
    have h : ∀ (h1 : Multiset.card ν + Multiset.card ν' = Multiset.card (ν + ν')),
        Fin.cast h1 (Fin.natAdd (Multiset.card ν) b) = posRight ν ν' b := fun _ => Fin.ext rfl
    rw [h, expAppend_posRight]

/-- A product of powers of dots of the first `|ν|` strands moves into a diagram with vertical
strands on its right. -/
theorem prod_dotSum_posLeft_pow_mul_juxtFirst (e : Fin (Multiset.card ν) → ℕ)
    (L : List (Fin (Multiset.card ν))) (x : KLRAlgebra Q ν) :
    (L.map fun a => dotSum Q (posLeft ν ν' a) ^ e a).prod * juxtFirst Q ν ν' x =
      juxtFirst Q ν ν' ((L.map fun a => dotSum Q a ^ e a).prod * x) := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, one_mul, one_mul]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, mul_assoc, ih,
      dotSum_posLeft_pow_mul_juxtFirst]

/-- A product of powers of dots of the last `|ν'|` strands moves into a diagram with vertical
strands on its left. -/
theorem prod_dotSum_posRight_pow_mul_juxtSecond (e' : Fin (Multiset.card ν') → ℕ)
    (L : List (Fin (Multiset.card ν'))) (y : KLRAlgebra Q ν') :
    (L.map fun b => dotSum Q (posRight ν ν' b) ^ e' b).prod * juxtSecond Q ν ν' y =
      juxtSecond Q ν ν' ((L.map fun b => dotSum Q b ^ e' b).prod * y) := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, one_mul, one_mul]
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, mul_assoc, ih,
      dotSum_posRight_pow_mul_juxtSecond]

/-- **Two monomials in the dots side by side**: `ι_{ν,ν'}(x^e ⊗ x^{e'}) = x^{e ⊕ e'} 1_{ν,ν'}`. -/
theorem juxt_dotMonomial_tmul_dotMonomial (e : Fin (Multiset.card ν) →₀ ℕ)
    (e' : Fin (Multiset.card ν') →₀ ℕ) :
    juxt Q ν ν' (dotMonomial Q e ⊗ₜ[k] dotMonomial Q e') =
      dotMonomial Q (expAppend e e') * splitIdem Q ν ν' := by
  have h2 : ((List.finRange (Multiset.card ν')).map fun b =>
      dotSum Q (posRight ν ν' b) ^ e' b).prod * splitIdem Q ν ν' =
      juxtSecond Q ν ν' (dotMonomial Q e') := by
    rw [← juxtSecond_one (ν := ν), prod_dotSum_posRight_pow_mul_juxtSecond, mul_one]
    rfl
  have h1 : ∀ y : KLRAlgebra Q ν', ((List.finRange (Multiset.card ν)).map fun a =>
      dotSum Q (posLeft ν ν' a) ^ e a).prod * juxtSecond Q ν ν' y =
      juxtFirst Q ν ν' (dotMonomial Q e) * juxtSecond Q ν ν' y := fun y => by
    calc ((List.finRange (Multiset.card ν)).map fun a =>
          dotSum Q (posLeft ν ν' a) ^ e a).prod * juxtSecond Q ν ν' y
        = ((List.finRange (Multiset.card ν)).map fun a =>
            dotSum Q (posLeft ν ν' a) ^ e a).prod *
            (juxtFirst Q ν ν' 1 * juxtSecond Q ν ν' y) := by
          rw [juxtFirst_one, splitIdem_mul_juxtSecond]
      _ = juxtFirst Q ν ν' (dotMonomial Q e) * juxtSecond Q ν ν' y := by
          rw [← mul_assoc, prod_dotSum_posLeft_pow_mul_juxtFirst, mul_one]
          rfl
  rw [juxt_tmul, dotMonomial_expAppend, mul_assoc, h2, h1]

/-! ### Products of dots, crossings and an idempotent -/

/-- **Two products `x^e τ_l 1_i` side by side**:
`ι_{ν,ν'}(x^e τ_l 1_i ⊗ x^{e'} τ_{l'} 1_{i'}) = x^{e ⊕ e'} τ_{l ++ (|ν| + l')} 1_{ii'}`. -/
theorem juxt_dotMonomial_mul_tauWord_mul_idem {l : List ℕ}
    (hl : ∀ a ∈ l, a + 1 < Multiset.card ν) (l' : List ℕ) (e : Fin (Multiset.card ν) →₀ ℕ)
    (e' : Fin (Multiset.card ν') →₀ ℕ) (i : Seq ν) (i' : Seq ν') :
    juxt Q ν ν' ((dotMonomial Q e * tauWord Q l * idem Q i) ⊗ₜ[k]
        (dotMonomial Q e' * tauWord Q l' * idem Q i')) =
      dotMonomial Q (expAppend e e') * tauWord Q (l ++ l'.map (Multiset.card ν + ·)) *
        idem Q (i.append i') := by
  rw [← Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
    map_mul, juxt_dotMonomial_tmul_dotMonomial, juxt_tauWord_tmul_tauWord' Q hl,
    juxt_idem_tmul_idem, mul_assoc (dotMonomial Q (expAppend e e')), ← mul_assoc (splitIdem Q ν ν'),
    splitIdem_mul_self, ← juxt_tauWord_tmul_tauWord' Q hl, juxt_tauWord_tmul_tauWord Q hl,
    mul_assoc (dotMonomial Q (expAppend e e')), mul_assoc (tauWord Q _),
    splitIdem_mul_idem_append, ← mul_assoc]

end KLRAlgebra
