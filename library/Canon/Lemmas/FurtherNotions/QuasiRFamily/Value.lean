/-
The quasi-R-matrix at a value of the parameter, for every Cartan datum.
-/
import Canon.Lemmas.Links3.QuantumGroup.Specialisation.DualPair
import Canon.Lemmas.FurtherNotions.QuasiRFamily.KacMoody
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Exists
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Restricted
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# The quasi-R-matrix at a value of the parameter

The components of the quasi-R-matrix over `ℚ(X)` have a value at a unit `ζ` of a commutative ring if
their denominators are units at `ζ`.  The denominators are determinants of Lusztig's form on words,
and these do not vanish at an element of a field that is not a root of unity.

* `FurtherNotions.QuasiRFamily.isQuasiRMatrix_unique_restricted`: for every Cartan datum the
  quasi-R-matrix at a unit of a commutative ring is unique.
* `FurtherNotions.QuasiRFamily.isQuasiRMatrix_iff`: in finite type the condition that the components are
  integral follows from the other conditions on the quasi-R-matrix at `ζ`.
* `FurtherNotions.QuasiRFamily.isQuasiRMatrix_map_ofUq`: for every Cartan datum and every element `ζ` of
  a field that is not a root of unity, the quasi-R-matrix of the quantum group that is given at `ζ`
  by generators and relations is the quasi-R-matrix at `ζ`.
-/

open scoped TensorProduct

namespace FurtherNotions.QuasiRFamily

open QuantumGroup QuantumGroup.RestrictedUq

section Words

variable {I F k A A' : Type*} [Field F] [Field k] {x : Fˣ} {q : kˣ} [Ring A] [Algebra F A]
  [Ring A'] [Algebra k A'] {N : AddSubgroup ((A ⊗[F] A) × (A' ⊗[k] A'))}

/-- Pairs of tensors of combinations of monomials, with rational functions as coefficients and with
their values, lie in a group of pairs if the tensors of monomials do. -/
theorem evalRev_tmul_evalRev_mem
    (hN : ∀ c ∈ valueGraph x q, ∀ z ∈ N, (c.1 • z.1, c.2 • z.2) ∈ N) {f e : I → A} {f' e' : I → A'}
    {m : Multiset I} (h : ∀ w w' : List I, (w : Multiset I) = m → (w' : Multiset I) = m →
      ((w.map f).prod ⊗ₜ[F] (w'.map e).prod, (w.map f').prod ⊗ₜ[k] (w'.map e').prod) ∈ N)
    {z z' : (List I →₀ F) × (List I →₀ k)} (hz : z ∈ coeffGraph x q (List I))
    (hz' : z' ∈ coeffGraph x q (List I)) (hm : z.1 ∈ Words.wt F m) (hm' : z'.1 ∈ Words.wt F m)
    (hk : z.2 ∈ Words.wt k m) (hk' : z'.2 ∈ Words.wt k m) :
    (Words.evalRev f z.1 ⊗ₜ[F] Words.evalRev e z'.1,
      Words.evalRev f' z.2 ⊗ₜ[k] Words.evalRev e' z'.2) ∈ N := by
  classical
  have h1 (w : List I) := map_mem_of_mem_coeffGraph hN
    (TensorProduct.mk F A A (Words.evalRev f (Words.comp m (Finsupp.single w (1 : F)))) ∘ₗ
      Words.evalRev e ∘ₗ Words.comp m)
    (TensorProduct.mk k A' A' (Words.evalRev f' (Words.comp m (Finsupp.single w (1 : k)))) ∘ₗ
      Words.evalRev e' ∘ₗ Words.comp m)
    (fun w' => by
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, Words.comp_single]
      split_ifs with hw hw'
      · simp only [Words.evalRev_single, one_smul]
        exact h _ _ (by rwa [Multiset.coe_reverse]) (by rwa [Multiset.coe_reverse])
      all_goals
        simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        exact N.zero_mem) hz'
  have h2 := map_mem_of_mem_coeffGraph hN
    ((TensorProduct.mk F A A).flip (Words.evalRev e (Words.comp m z'.1)) ∘ₗ
      Words.evalRev f ∘ₗ Words.comp m)
    ((TensorProduct.mk k A' A').flip (Words.evalRev e' (Words.comp m z'.2)) ∘ₗ
      Words.evalRev f' ∘ₗ Words.comp m) h1 hz
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    Words.comp_of_mem_wt hm, Words.comp_of_mem_wt hm', Words.comp_of_mem_wt hk,
    Words.comp_of_mem_wt hk'] using h2

end Words

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {ν : I →₀ ℤ}
  {s t : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ⊗[RatFunc ℚ]
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
  {s' t' : RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ}

/-- The specialisation of a tensor of elements of the integral forms. -/
theorem isSpecialization_tmul {x y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (hx : x.1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
    (hxν : x.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.F _ _ _) ν)
    (hy : y.1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C))
    (hyν : y.1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.E _ _ _) ν) :
    IsSpecialization C B ζ ν (x.1 ⊗ₜ y.1) (ofLusztigForm _ B ζ x ⊗ₜ ofLusztigForm _ B ζ y) :=
  ⟨1, fun _ => x, fun _ => y, fun _ => ⟨hx, hxν, hy, hyν⟩, by simp, by simp; rfl⟩

variable (C B ζ ν) in
/-- The specialisation of `0` is `0`. -/
theorem isSpecialization_zero : IsSpecialization C B ζ ν 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simp, by simp; rfl⟩

/-- Specialisations can be added. -/
theorem _root_.QuantumGroup.RestrictedUq.IsSpecialization.add (h : IsSpecialization C B ζ ν s s')
    (h' : IsSpecialization C B ζ ν t t') : IsSpecialization C B ζ ν (s + t) (s' + t') := by
  obtain ⟨n, x, y, h1, rfl, rfl⟩ := h
  obtain ⟨n', x', y', h1', rfl, rfl⟩ := h'
  refine ⟨n + n', Fin.append x x', Fin.append y y', fun s => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa only [Fin.append_left] using h1 s
    · simpa only [Fin.append_right] using h1' s
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rfl

/-- The specialisation of `c t` is `c(ζ) t'`, for `c` in `ℤ[X, X⁻¹]`. -/
theorem _root_.QuantumGroup.RestrictedUq.IsSpecialization.smul (c : laurentSubalgebra ℤ ℚ)
    (h : IsSpecialization C B ζ ν t t') :
    IsSpecialization C B ζ ν ((c : RatFunc ℚ) • t) (specializationHom B ζ c • t') := by
  obtain ⟨n, x, y, h1, rfl, h2⟩ := h
  have h2' : t' = ∑ s, ofLusztigForm _ B ζ (x s) ⊗ₜ[B] ofLusztigForm _ B ζ (y s) := h2
  refine ⟨n, fun s => c • x s, y, fun s => ⟨?_, ?_, (h1 s).2.2⟩, ?_, ?_⟩
  · exact Subalgebra.smul_mem _ (h1 s).1 c
  · exact Submodule.smul_mem _ (c : RatFunc ℚ) (h1 s).2.1
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _
  · rw [h2', Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [TensorProduct.smul_tmul', ← ofLusztigForm_smul]
    rfl

/-- An element has at most one specialisation. -/
theorem _root_.QuantumGroup.RestrictedUq.IsSpecialization.eq (h : IsSpecialization C B ζ ν t s')
    (h' : IsSpecialization C B ζ ν t t') : s' = t' := by
  obtain ⟨n, x, y, hxy, h1, rfl⟩ := h
  obtain ⟨n', x', y', hxy', h1', rfl⟩ := h'
  exact sum_ofLusztigForm_tmul_congr x y x' y' (fun s => (hxy s).1) (fun s => (hxy s).2.2.1)
    (fun s => (hxy' s).1) (fun s => (hxy' s).2.2.1) (h1.symm.trans h1')

/-- **Uniqueness of the quasi-R-matrix at a unit of a commutative ring**, for every Cartan datum: the
value of a component does not depend on the way in which its denominators are cleared. -/
theorem isQuasiRMatrix_unique_restricted
    {Θ Θ' : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ}
    (h : RestrictedUq.IsQuasiRMatrix C B ζ Θ) (h' : RestrictedUq.IsQuasiRMatrix C B ζ Θ') :
    Θ = Θ' := by
  classical
  obtain ⟨Θ₀, h₀, hΘ⟩ := h.exists_isSpecialization_smul
  obtain ⟨Θ₀', h₀', hΘ'⟩ := h'.exists_isSpecialization_smul
  obtain rfl := isQuasiRMatrix_unique Uq.genericParameter_pow_ne_one h₀ h₀'
  funext ν
  obtain ⟨d, hd, h1⟩ := hΘ ν
  obtain ⟨d', hd', h1'⟩ := hΘ' ν
  have h2 := h1.smul d'
  have h2' := h1'.smul d
  rw [smul_smul, smul_smul] at h2 h2'
  rw [mul_comm, mul_comm (specializationHom B ζ d)] at h2'
  exact (hd'.mul hd).smul_left_cancel.1 (h2.eq h2')

/-- **The last condition on the quasi-R-matrix at `ζ` follows from the others**: in finite type the
components over `ℚ(X)` are integral, and their values at `ζ` are their specialisations. -/
theorem isQuasiRMatrix_iff {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ} :
    RestrictedUq.IsQuasiRMatrix C B ζ Θ ↔
      ∃ Θ₀ : (I →₀ ℤ) → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          ⊗[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C),
        Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ ∧
          ∀ ν, ∃ d : laurentSubalgebra ℤ ℚ, IsUnit (specializationHom B ζ d) ∧
            IsSpecialization C B ζ ν ((d : RatFunc ℚ) • Θ₀ ν) (specializationHom B ζ d • Θ ν) := by
  refine ⟨fun h => h.exists_isSpecialization_smul,
    fun ⟨Θ₀, h₀, h⟩ => ⟨Θ₀, ⟨h₀, h⟩, fun ν _ hC => ?_⟩⟩
  classical
  obtain ⟨Θ', h'⟩ := exists_isQuasiRMatrix (B := B) (ζ := ζ) hC.out
  obtain ⟨Θ₁, h₁, hs⟩ := h'.exists_isSpecialization hC.out
  obtain rfl := h₁.eq hC.out Uq.genericParameter_pow_ne_one h₀
  obtain ⟨d, hd, hν⟩ := h ν
  rw [← hd.smul_left_cancel.1 (((hs ν).smul d).eq hν)]
  exact hs ν

section Field

variable {k : Type*} [Field k] {ζ : kˣ}

/-- A rational function that has a value at `ζ` is a quotient of Laurent polynomials, of which the
denominator does not vanish at `ζ`. -/
theorem exists_mul_eq_of_mem_valueGraph {c : RatFunc ℚ × k}
    (hc : c ∈ valueGraph (genericParameter ℚ) ζ) :
    ∃ a b : laurentSubalgebra ℤ ℚ, specializationHom k ζ b ≠ 0 ∧ (b : RatFunc ℚ) * c.1 = a ∧
      specializationHom k ζ b * c.2 = specializationHom k ζ a := by
  obtain ⟨a, b, hb, hb', rfl⟩ := hc
  let e : LaurentPolynomial ℤ → laurentSubalgebra ℤ ℚ :=
    laurentEquivAdjoin (genericParameter ℚ) transcendental_int_ratFunc_X
  have he (f : LaurentPolynomial ℤ) : specializationHom k ζ (e f) = laurentAEval ζ f :=
    adjoinUnitEval_laurentEquivAdjoin _ _ ζ f
  have he' (f : LaurentPolynomial ℤ) : ((e f : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      @laurentAEval ℤ (RatFunc ℚ) _ Field.toCommRing (Ring.toIntAlgebra _)
        (genericParameter ℚ) f :=
    congrArg (fun A : Algebra ℤ (RatFunc ℚ) =>
      @laurentAEval ℤ (RatFunc ℚ) _ _ A (genericParameter ℚ) f) (Subsingleton.elim _ _)
  refine ⟨e a, e b, (he b).trans_ne hb', ?_, ?_⟩
  · rw [he', he']
    exact mul_div_cancel₀ _ hb
  · rw [he, he]
    exact mul_div_cancel₀ _ hb'

/-- A monomial in the `E_i` or in the `F_i`, as an element of the integral form, and its value at
`ζ`. -/
theorem ofLusztigForm_list_prod (g : I → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (w : List I) : ofLusztigForm _ k ζ (w.map g).prod =
      (w.map fun i => ofLusztigForm _ k ζ (g i)).prod := by
  rw [map_list_prod, List.map_map]
  rfl

variable (C ζ ν) in
/-- The pairs of an element of `U⁻_ν ⊗ U⁺_ν` over `ℚ(X)` and of its value at `ζ`: a Laurent
polynomial that does not vanish at `ζ` clears the denominators. -/
def valuePairs : AddSubgroup ((Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      ⊗[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ×
    (RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
      RestrictedUq (RootDatum.rootLattice C) k ζ)) where
  carrier := {p | ∃ d : laurentSubalgebra ℤ ℚ, IsUnit (specializationHom k ζ d) ∧
    IsSpecialization C k ζ ν ((d : RatFunc ℚ) • p.1) (specializationHom k ζ d • p.2)}
  zero_mem' := ⟨1, by simp, by simpa using isSpecialization_zero C k ζ _⟩
  add_mem' := by
    rintro p p' ⟨d, hd, h1⟩ ⟨d', hd', h1'⟩
    refine ⟨d' * d, by simpa using ⟨hd'.ne_zero, hd.ne_zero⟩, ?_⟩
    have h2 := (h1.smul d').add (h1'.smul d)
    convert h2 using 1
    · rw [Prod.fst_add, smul_add, smul_smul, smul_smul, mul_comm (d : RatFunc ℚ)]
      rfl
    · rw [Prod.snd_add, smul_add, smul_smul, smul_smul, map_mul,
        mul_comm (specializationHom k ζ d)]
  neg_mem' := by
    rintro p ⟨d, hd, h1⟩
    refine ⟨-d, by simpa using hd.ne_zero, ?_⟩
    convert h1 using 1
    · simp
    · simp

/-- Multiples by functions and their values of an element and its value. -/
theorem smul_mem_valuePairs (c : RatFunc ℚ × k) (hc : c ∈ valueGraph (genericParameter ℚ) ζ)
    (z : (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      ⊗[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ×
    (RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hz : z ∈ valuePairs C ν ζ) : (c.1 • z.1, c.2 • z.2) ∈ valuePairs C ν ζ := by
  obtain ⟨d, hd, h1⟩ := hz
  obtain ⟨a, b, hb, h2, h2'⟩ := exists_mul_eq_of_mem_valueGraph hc
  refine ⟨d * b, by simpa using ⟨hd.ne_zero, hb⟩, ?_⟩
  convert h1.smul a using 1
  · rw [MulMemClass.coe_mul, smul_smul, smul_smul, mul_assoc, h2, mul_comm]
  · rw [map_mul, smul_smul, smul_smul, mul_assoc, h2', mul_comm]

/-- The value at `ζ` of a tensor of monomials in the `F_i` and in the `E_i`. -/
theorem prod_tmul_prod_mem_valuePairs {w w' : List I} {m : Multiset I}
    (hw : (w : Multiset I) = m) (hw' : (w' : Multiset I) = m) :
    ((w.map (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))).prod ⊗ₜ[RatFunc ℚ]
        (w'.map (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))).prod,
      (w.map fun i => RestrictedUq.F (RootDatum.rootLattice C) k ζ i 1).prod ⊗ₜ[k]
        (w'.map fun i => RestrictedUq.E (RootDatum.rootLattice C) k ζ i 1).prod) ∈
      valuePairs C (Uq.multisetRoot C m) ζ := by
  let R := RootDatum.rootLattice C
  let f : I → Uq.lusztigForm ℤ ℚ R := fun i => ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩
  let e : I → Uq.lusztigForm ℤ ℚ R := fun i => ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩
  have hf (l : List I) : ((l.map f).prod : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      (l.map (Uq.F (RatFunc ℚ) (genericParameter ℚ) R)).prod := by
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => dividedPower_one _ _)
  have he (l : List I) : ((l.map e).prod : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      (l.map (Uq.E (RatFunc ℚ) (genericParameter ℚ) R)).prod := by
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => dividedPower_one _ _)
  have h1 := isSpecialization_tmul (B := k) (ζ := ζ) (ν := Uq.multisetRoot C m)
    (x := (w.map f).prod) (y := (w'.map e).prod)
    (by
      rw [hf]
      exact list_prod_mem fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact Algebra.subset_adjoin ⟨i, 1, (dividedPower_one _ _).symm⟩)
    (by
      rw [hf]
      exact Submodule.subset_span ⟨w, by rw [← Uq.multisetRoot_coe, hw], rfl⟩)
    (by
      rw [he]
      exact list_prod_mem fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact Algebra.subset_adjoin ⟨i, 1, (dividedPower_one _ _).symm⟩)
    (by
      rw [he]
      exact Submodule.subset_span ⟨w', by rw [← Uq.multisetRoot_coe, hw'], rfl⟩)
  refine ⟨1, by simp, ?_⟩
  rw [map_one, one_smul, OneMemClass.coe_one, one_smul]
  rw [hf, he, ofLusztigForm_list_prod, ofLusztigForm_list_prod] at h1
  exact h1

variable [DecidableEq I]

/-- **The value of the quasi-R-matrix at a parameter that is not a root of unity.**  A Laurent
polynomial that does not vanish at `ζ` clears the denominators of a component of the
quasi-R-matrix over `ℚ(X)`, and its value at `ζ` is the component of the quasi-R-matrix of the
quantum group that is given at `ζ` by generators and relations. -/
theorem quasiFamily_mem_valuePairs (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1)
    (h : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) (ν : I →₀ ℤ) :
    (Uq.quasiFamily (genericParameter ℚ) C ν,
      Algebra.TensorProduct.map (ofUq (RootDatum.rootLattice C) k ζ h)
        (ofUq (RootDatum.rootLattice C) k ζ h) (Uq.quasiFamily ζ C ν)) ∈ valuePairs C ν ζ := by
  by_cases hν : ∃ m : Multiset I, Uq.multisetRoot C m = ν
  swap
  · rw [Uq.quasiFamily_of_forall_ne fun m hm => hν ⟨m, hm⟩,
      Uq.quasiFamily_of_forall_ne fun m hm => hν ⟨m, hm⟩, map_zero]
    exact (valuePairs C ν ζ).zero_mem
  obtain ⟨m, rfl⟩ := hν
  obtain ⟨n, b, b', hb, hb', hd, hd'⟩ := exists_isDualPair_of_mem_valueGraph (C := C)
    (x := genericParameter ℚ) (v := genericParameter ℚ) (q := ζ) (p := ζ)
    (by convert transcendental_int_ratFunc_X; exacts [Subsingleton.elim _ _, rfl])
    (fun n => zpow_mem_valueGraph n) hζ m
  have h1 (s : Fin n) := evalRev_tmul_evalRev_mem (N := valuePairs C (Uq.multisetRoot C m) ζ)
    smul_mem_valuePairs (fun w w' => prod_tmul_prod_mem_valuePairs) (hb' s) (hb s) (hd.mem' s)
    (hd.mem s) (hd'.mem' s) (hd'.mem s)
  have h2 : ((-1, -1) : RatFunc ℚ × k) ∈ valueGraph (genericParameter ℚ) ζ :=
    neg_mem (one_mem _)
  have h3 := smul_mem_valuePairs _ (pow_mem h2 m.card) _
    (sum_mem (t := Finset.univ) fun s _ => h1 s)
  rw [quasiFamily_eq_sum Uq.genericParameter_pow_ne_one hd, quasiFamily_eq_sum hζ hd', map_smul,
    map_sum]
  convert h3 using 2
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    rw [Algebra.TensorProduct.map_tmul, Words.map_evalRev, Words.map_evalRev]
    simp only [ofUq_F, ofUq_E]

/-- **The quasi-R-matrix at a parameter that is not a root of unity**, for every Cartan datum: it is
the quasi-R-matrix of the quantum group that is given at `ζ` by generators and relations. -/
theorem isQuasiRMatrix_map_ofUq (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1)
    (h : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    {Θ : (I →₀ ℤ) → Uq k ζ (RootDatum.rootLattice C) ⊗[k] Uq k ζ (RootDatum.rootLattice C)}
    (hΘ : Uq.IsQuasiRMatrix k ζ C Θ) :
    RestrictedUq.IsQuasiRMatrix C k ζ fun ν =>
      Algebra.TensorProduct.map (ofUq (RootDatum.rootLattice C) k ζ h)
        (ofUq (RootDatum.rootLattice C) k ζ h) (Θ ν) := by
  obtain rfl := isQuasiRMatrix_unique hζ hΘ (isQuasiRMatrix_quasiFamily hζ)
  exact isQuasiRMatrix_iff.2 ⟨_, isQuasiRMatrix_quasiFamily Uq.genericParameter_pow_ne_one,
    quasiFamily_mem_valuePairs hζ h⟩

end Field

end FurtherNotions.QuasiRFamily
