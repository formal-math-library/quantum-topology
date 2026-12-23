/-
The quasi-K-matrix, Lusztig's elements and the factor `ξ` in the completion of a quantum group.
-/
import Canon.FurtherTheorems.QuasiKMatrix
import Canon.Lemmas.FurtherTheory.SymmetricPair.Operators
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Unique
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Universal
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.WeightExponent
import Canon.Lemmas.QuantumGroup.SymmetricPair.TwistingCharacter

/-!
# The factors of the universal K-matrix

* `FurtherTheorems.QuasiKMatrix.lusztigElement_eq_of_wordProd_eq`: Lusztig's element depends only on
  the element of the Weyl group.
* `FurtherTheorems.QuasiKMatrix.isQuasiKMatrix_iff`: the quasi-K-matrices are the sums of the solutions
  of the recursion.
* `FurtherTheorems.QuasiKMatrix.existsUnique_isQuasiKMatrix`: existence and uniqueness.
* `FurtherTheorems.QuasiKMatrix.isWeightScalar_iff_forall`: the factors `ξ` are the functions on the
  weights with `ξ(λ + μ) = ξ(λ) ξ(μ) q ^ (-(λ + Θ λ, μ))` and given values at the simple roots.
* `FurtherTheorems.QuasiKMatrix.exists_isWeightScalar`: the factor `ξ` exists.
* `FurtherTheorems.QuasiKMatrix.isUniversalKMatrix_of_factors`: the product is a universal K-matrix.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [hfin : Fact C.IsFiniteType]

section Generic

variable {q : kˣ} [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- Lusztig's element of a word acts on an object by the operator of the word. -/
theorem lusztigElement_apply (w : List I) (M : OIntRep C q) :
    (lusztigElement C q w).1.1 M = wordOp M w := by
  induction w with
  | nil => exact (wordOp_nil M).symm
  | cons i w ih =>
    rw [wordOp_cons, ← ih, ← lusztigT_eq_braidOp]
    rfl

/-- Conjugation by Lusztig's element of a word is its braid automorphism. -/
theorem lusztigElement_mul_ofUq (w : List I) (u : Uq k q (RootDatum.rootLattice C)) :
    (lusztigElement C q w : completion C q) * ofUq C q u =
      ofUq C q (Uq.braidWord k q hfin.out hq.out w u) * lusztigElement C q w :=
  Subtype.ext (funext fun M => by
    have := M.finiteDimensional
    have h := wordOp_mul hfin.out M w u
    rw [← lusztigElement_apply] at h
    exact h)

variable {σ' : RatFunc ℚ →+* k} (hσ' : σ' RatFunc.X = q)
include hσ'

/-- Reduced words of one element of the Weyl group have the same Lusztig element. -/
theorem lusztigElement_eq_of_wordProd_eq {u v : List I} (hu : C.IsReducedWord u)
    (hv : C.IsReducedWord v) (h : C.wordProd u = C.wordProd v) :
    lusztigElement C q u = lusztigElement C q v :=
  Units.ext (Subtype.ext (funext fun M => by
    have := M.finiteDimensional
    rw [lusztigElement_apply, lusztigElement_apply]
    exact FurtherTheory.SymmetricPair.prod_map_eq_of_forall_append_singleton
      (fun hb hb' => Uq.prod_map_braidElt_append_singleton (fun i => isSl2WeightModule M i)
        (fun _ => rfl) hfin.out hσ' hb hb') hu hv h))

variable {X : Set I} {τ : Equiv.Perm I} {σ : {σ : I → k // C.IsTwistingCharacter X τ σ}}
  {c t : {i // i ∉ X} → k}

omit hσ' in
/-- The generators `B_i` in `𝒰`. -/
theorem coidealElement_eq (i : {i // i ∉ X}) : coidealElement q X τ σ c t i =
    ofUq C q (Uq.coidealGen k q C X τ (C.longestWordOf X) (fun i => -σ.1 (τ i) * c i) t i) := by
  have h := lusztigElement_mul_ofUq (q := q) (C.longestWordOf X)
    (Uq.E k q (RootDatum.rootLattice C) (τ i))
  rw [← Uq.braidImageE_eq_braidWord] at h
  rw [coidealElement, Uq.coidealGen_of_notMem i.2]
  simp only [map_add, map_smul, map_mul]
  rw [(Units.mul_inv_eq_iff_eq_mul _).2 h, sub_eq_add_neg, ← neg_smul, neg_mul, mul_comm (c i)]

omit hσ' in
/-- The elements `B̄_i` in `𝒰`. -/
theorem coidealElementBar_eq (i : {i // i ∉ X}) : coidealElementBar q X τ σ c t i =
    ofUq C q (Uq.coidealGenBar k q C X τ (C.longestWordOf X) (fun i => -σ.1 (τ i) * c i) t i) := by
  have h := lusztigElement_mul_ofUq (q := q) (C.longestWordOf X)
    ((Uq.braidWord k q hfin.out hq.out (C.longestWordOf X)).symm
      (Uq.E k q (RootDatum.rootLattice C) (τ i)))
  rw [AlgEquiv.apply_symm_apply, Uq.braidWord_symm_apply, Uq.sigma_E,
    ← Uq.braidImageE_eq_braidWord] at h
  rw [coidealElementBar, Uq.coidealGenBar_of_notMem i.2,
    Uq.coidealBarCoeff_of_notMem (mt (σ.2.1.apply_mem_iff i).1 i.2), Uq.coidealBarRoot]
  simp only [map_add, map_smul, map_mul]
  rw [mul_assoc (↑(lusztigElement C q (C.longestWordOf X))⁻¹ : completion C q),
    (Units.inv_mul_eq_iff_eq_mul _).2 h.symm, sub_eq_add_neg, ← neg_smul, σ.2.1.involutive]
  congr 3
  rw [CartanDatum.satakeTheta]
  ring

/-- The quasi-K-matrix is the sum of a solution of the recursion. -/
theorem isQuasiKMatrix_iff [CharZero k] (hd : ∀ i, C.d (τ i) = C.d i)
    (ht : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0) {𝔛 : completion C q} :
    IsQuasiKMatrix X τ σ c t 𝔛 ↔ ∃ x, Uq.IsQuasiKFamily k q C X τ (C.longestWordOf X)
      (fun i => -σ.1 (τ i) * c i) t x ∧
        ∀ (M : OIntRep C q) (v : M.V), 𝔛.1 M v = ∑ᶠ μ, M.ρ (x μ) v := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  constructor
  · rintro ⟨⟨x, h0, hx, h𝔛⟩, -, hFj, -, hB⟩
    refine ⟨x, isQuasiKFamily_of_mul two_ne_zero hσ' hF hw h0 (fun μ => ?_) (fun μ => (hx μ).2)
      (fun M v => (h𝔛 M v).2) fun i => ?_, fun M v => (h𝔛 M v).2⟩
    · have h := (hx μ).1
      rwa [← Subalgebra.mem_toSubmodule, ← Uq.posSub_eq_posPart] at h
    · by_cases hi : i ∈ X
      · rw [Uq.coidealGen_of_mem hi, Uq.coidealGenBar_of_mem hi, hFj i hi]
      · have h := hB ⟨i, hi⟩
        rwa [coidealElement_eq, coidealElementBar_eq] at h
  · rintro ⟨x, hx, h𝔛⟩
    obtain ⟨Z, hZ, -, hB, hEj, hFj, hK, -⟩ := exists_quasiK hfin.out hF hw ht hx
    obtain rfl : 𝔛 = Z :=
      Subtype.ext (funext fun M => LinearMap.ext fun v => (h𝔛 M v).trans (hZ M v).symm)
    refine ⟨⟨x, hx.apply_zero, fun μ => ⟨?_, hx.mem_gradedPart μ⟩, fun M v =>
      ⟨finite_support_rho hx.mem_gradedPart hx.apply_of_not_nonneg M v, h𝔛 M v⟩⟩,
      fun j hj => (hEj j hj).eq, fun j hj => (hFj j hj).eq, fun β hβ => (hK β hβ).eq, fun i => ?_⟩
    · rw [← Subalgebra.mem_toSubmodule, ← Uq.posSub_eq_posPart]
      exact hx.mem_posSub μ
    · rw [coidealElement_eq, coidealElementBar_eq, hB]

/-- **The quasi-K-matrix exists and is unique** for admissible parameters. -/
theorem existsUnique_isQuasiKMatrix [CharZero k] (hd : ∀ i, C.d (τ i) = C.d i)
    (hct : C.IsAdmissibleParameters X τ (fun i => -σ.1 (τ i) * c i) t) :
    ∃! 𝔛 : completion C q, IsQuasiKMatrix X τ σ c t 𝔛 := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  have h := fun 𝔛 : completion C q => isQuasiKMatrix_iff (c := c) (σ := σ) (𝔛 := 𝔛) hσ' hd
    fun j hj => (hct.2.2 j hj).1
  obtain ⟨x, hx⟩ := Uq.exists_isQuasiKFamily hσ' hfin.out hF hw hct
  obtain ⟨𝔛, h𝔛⟩ := exists_completion_finsum hx.mem_gradedPart hx.apply_of_not_nonneg
  refine ⟨𝔛, (h 𝔛).2 ⟨x, hx, h𝔛⟩, fun Z hZ => ?_⟩
  obtain ⟨y, hy, hZ⟩ := (h Z).1 hZ
  obtain rfl := isQuasiKFamily_unique hfin.out hq.out hF hw hx hy
  exact Subtype.ext (funext fun M => LinearMap.ext fun v => (hZ M v).trans (h𝔛 M v).symm)

end Generic

section Root

variable [CharZero k] {s : kˣ} [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)] {X : Set I}
  {τ : Equiv.Perm I} {σ : {σ : I → k // C.IsTwistingCharacter X τ σ}} {c t : {i // i ∉ X} → k}

omit [CharZero k] in
open Classical in
/-- The factors `ξ` are the elements of `𝒰` that multiply the vectors of weight `λ` by a scalar
`f(λ)` such that `f(λ + μ) = f(λ) f(μ) q ^ (-(λ + Θ λ, μ))` and `f(α_i) = γ_i q ^ (-(α_i, Θ α_i))`,
where `γ_i = 1` for `i` in `X` and `γ_i = c_i σ (τ i)` for the other `i`. -/
theorem isWeightScalar_iff_forall (hd : ∀ i, C.d (τ i) = C.d i) {ξ : completion C (s ^ C.index)} :
    IsWeightScalar X τ σ c ξ ↔ ∃ f : (I → ℤ) → kˣ,
      (∀ (M : OIntRep C (s ^ C.index)) (x : I → ℤ), ∀ v ∈ M.weightPiece x, ξ.1 M v = f x • v) ∧
      (∀ x y, f (x + y) = f x * f y *
        s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ (C.longestWordOf X) x) y)) ∧
      ∀ i, (f (C.simpleRoot i) : k) = (if h : i ∈ X then 1 else c ⟨i, h⟩ * σ.1 (τ i)) *
        ((s ^ C.index) ^ (-(RootDatum.rootLattice C).pairing i
          (C.satakeTheta X τ (.single i 1))) : kˣ) := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  have hadd : ∀ e : (I → ℤ) → ℤ, (∀ x, 4 * e x = weightExponent C τ (C.longestWordOf X) x) →
      (∀ x y, e (x + y) = e x + e y +
        -C.scaledWeightForm (x + C.satakeThetaWeight τ (C.longestWordOf X) x) y) ∧
      ∀ i, e (C.simpleRoot i) = C.index *
        -(RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (.single i 1)) := fun e he => by
    refine ⟨fun x y => ?_, fun i => ?_⟩
    · have h := weightExponent_add (C.index_ne_zero hfin.out) hF hw x y
      rw [← he, ← he, ← he] at h
      omega
    · have h := weightExponent_simpleRoot hF hw i
      rw [← he, ← mul_neg, ← mul_neg] at h
      exact mul_left_cancel₀ four_ne_zero h
  constructor
  · rintro ⟨γ, e, h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := hadd e h2
    refine ⟨fun x => γ (.ofAdd x) * s ^ e x, h3, fun x y => ?_, fun i => ?_⟩
    · change γ (.ofAdd (x + y)) * s ^ e (x + y) =
        γ (.ofAdd x) * s ^ e x * (γ (.ofAdd y) * s ^ e y) * _
      rw [h4, ofAdd_add, map_mul, zpow_add, zpow_add]
      ac_rfl
    · rw [Units.val_mul, h1, h5, zpow_mul]
  · rintro ⟨f, h1, h2, h3⟩
    choose e he using fun x => four_dvd_weightExponent hF hw x
    obtain ⟨h4, h5⟩ := hadd e fun x => (he x).symm
    refine ⟨MonoidHom.mk' (fun x => f x.toAdd * s ^ (-e x.toAdd)) fun x y => ?_, e, fun i => ?_,
      fun x => (he x).symm, fun M x v hv => ?_⟩
    · rw [toAdd_mul, h2, h4, mul_assoc (_ * _) (s ^ _) (s ^ _), ← zpow_add, mul_mul_mul_comm,
        ← zpow_add]
      congr 2
      ring
    · change ((f (C.simpleRoot i) * s ^ (-e (C.simpleRoot i)) : kˣ) : k) = _
      rw [Units.val_mul, h3, h5, mul_assoc, ← Units.val_mul, ← zpow_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, mul_one]
    · rw [h1 M x v hv]
      change f x • v = (f x * s ^ (-e x) * s ^ e x) • v
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

omit [CharZero k] in
/-- The factor `ξ` exists over an algebraically closed field. -/
theorem exists_isWeightScalar [IsAlgClosed k] (hd : ∀ i, C.d (τ i) = C.d i) (hc : ∀ i, c i ≠ 0) :
    ∃ ξ : completion C (s ^ C.index), IsWeightScalar X τ σ c ξ := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (s : k)
  obtain ⟨γ, ξ, hγX, hγ, hξ, hξα⟩ := exists_scalar (s := s) ⟨r, hr⟩ (C.index_ne_zero hfin.out) hF hw
    (b := fun i => c i * σ.1 (τ i)) (fun i => mul_ne_zero (hc i) (σ.2.2.1 _)) fun i =>
      IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2
        (C.index_ne_zero hfin.out)))
  refine ⟨diagonal C _ fun x => (ξ x : k), (isWeightScalar_iff_forall hd).2
    ⟨ξ, fun M x v hv => diag_apply _ hv, hξ, fun i => ?_⟩⟩
  have e : C.simpleRoot i = C.toWeight (single i 1 : I →₀ ℤ) := by
    rw [single_eq_pi_single, C.toWeight_single]
  rw [e, hξα, Units.val_mul]
  congr 1
  split_ifs with h
  · rw [hγX i h, Units.val_one]
  · exact hγ ⟨i, h⟩

/-- **The universal K-matrix of Balagović and Kolb**: for the quasi-K-matrix `𝔛` of `B_{c,s}`, with
parameters that `φ = τ₀ τ` preserves, and any factor `ξ` the product `𝔛 ξ T_(w_X)⁻¹ T_(w₀)⁻¹` is a
`φ`-universal K-matrix. -/
theorem isUniversalKMatrix_of_factors {σ' : RatFunc ℚ →+* k}
    (hσ' : σ' RatFunc.X = ((s ^ C.index : kˣ) : k)) (hd : ∀ i, C.d (τ i) = C.d i)
    (hct : C.IsAdmissibleParameters X τ (fun i => -σ.1 (τ i) * c i) t) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) (hφ : C.IsFormAutomorphism (τ₀.trans τ))
    (hcφ : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X),
      -σ.1 (τ i) * c i = -σ.1 (τ ((τ₀.trans τ) i)) * c ⟨_, h⟩)
    (htφ : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X), t i = t ⟨_, h⟩)
    {𝔛 ξ : completion C (s ^ C.index)} {w w₀ : List I} (h𝔛 : IsQuasiKMatrix X τ σ c t 𝔛)
    (hξ : IsWeightScalar X τ σ c ξ) (hw : C.IsLongestWordIn X w) (hw₀ : C.IsLongestWord w₀) :
    IsUniversalKMatrix (hφ.equiv k _)
      (Uq.symmetricPairSubalgebra k (s ^ C.index) C X τ σ c t)
      (𝔛 * ξ * ((lusztigElement C _ w)⁻¹).val * ((lusztigElement C _ w₀)⁻¹).val) := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw' := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  obtain ⟨x, hx, h𝔛⟩ := (isQuasiKMatrix_iff hσ' hd fun j hj => (hct.2.2 j hj).1).1 h𝔛
  obtain ⟨f, hξf, hf, hfα⟩ := (isWeightScalar_iff_forall hd).1 hξ
  obtain rfl : ξ = diagonal C _ fun x => (f x : k) :=
    Subtype.ext (funext fun M => ext_weightPiece fun x v hv =>
      (hξf M x v hv).trans (diag_apply (fun x => (f x : k)) hv).symm)
  have e : ∀ i, C.simpleRoot i = C.toWeight (single i 1 : I →₀ ℤ) := fun i => by
    rw [single_eq_pi_single, C.toWeight_single]
  have h1 : ∀ i, (s ^ C.index) ^ (-(RootDatum.rootLattice C).pairing i
      (C.satakeTheta X τ (single i 1))) * (s ^ C.index) ^ (RootDatum.rootLattice C).pairing i
      (C.thetaWord τ (C.longestWordOf X) (single i 1)) = 1 := fun i =>
    (zpow_add _ _ _).symm.trans ((congrArg _ (neg_add_cancel _)).trans (zpow_zero _))
  rw [lusztigElement_eq_of_wordProd_eq hσ' hw.2.1 hw'.2.1 (hw.wordProd_eq hw'),
    Uq.symmetricPairSubalgebra_eq]
  refine isUniversalKMatrix_mul hσ' hF hw' hct hτ₀ hφ hw₀ hcφ htφ hx h𝔛
    (γ := fun i => f (C.toWeight (single i 1 : I →₀ ℤ)) * (s ^ C.index) ^
      ((RootDatum.rootLattice C).pairing i (C.thetaWord τ (C.longestWordOf X) (single i 1))))
    (fun j hj => Units.ext ?_) (fun i => ?_) hf (fun i => ?_) (lusztigElement_apply _)
    (lusztigElement_apply _)
  · rw [Units.val_mul, ← e, hfα, dif_pos hj, one_mul, ← Units.val_mul, h1]
  · rw [Units.val_mul, ← e, hfα, dif_neg i.2, mul_assoc, ← Units.val_mul, h1, Units.val_one,
      mul_one, neg_mul, neg_neg, mul_comm]
  · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

end Root

end FurtherTheorems.QuasiKMatrix
