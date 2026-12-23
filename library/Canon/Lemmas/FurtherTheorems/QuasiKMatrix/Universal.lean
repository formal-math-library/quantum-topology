/-
The universal K-matrix as a product.
-/
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Scalar
import Canon.Lemmas.QuantumGroup.KMatrix.Coproduct
import Canon.Lemmas.QuantumGroup.KMatrix.Intertwiner
import Canon.Lemmas.QuantumGroup.KMatrix.LongestBraid
import Canon.Lemmas.QuantumGroup.KMatrix.LongestRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.OppositionInvolution
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiK
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKExists
import Canon.Lemmas.QuantumGroup.KMatrix.Reflection

/-!
# The universal K-matrix as a product

Let `Υ` be the quasi-K-matrix of a quantum symmetric pair for the parameters moved by `φ = τ₀ τ`,
`ξ` a function on the weights with its functional equation and its values on the simple roots, and
`T`, `T₀` Lusztig's elements of longest words in `X` and in the whole Weyl group.  Then
`Υ ξ T⁻¹ T₀⁻¹` is a `φ`-universal K-matrix.

## Main results

* `FurtherTheorems.QuasiKMatrix.exists_unit_wordOp`: the unit of `𝒰` of a word.
* `FurtherTheorems.QuasiKMatrix.isUniversalKMatrix_mul`: the product is a universal K-matrix.
* `FurtherTheorems.QuasiKMatrix.exists_isUniversalKMatrix_highest`: one exists when `s` is a square and
  the negatives of the parameters `c_i` have roots of order the index.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [hfin : Fact C.IsFiniteType]

section Units

variable {q : kˣ} [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- Lusztig's operators of a word form a unit of `𝒰`. -/
theorem exists_unit_wordOp (w : List I) :
    ∃ T : (completion C q)ˣ, ∀ M, T.1.1 M = wordOp M w := by
  have hfd := fun M : OIntRep C q => M.finiteDimensional
  have hT : (fun M => wordOp M w) ∈ completion C q := fun M N f hf => by
    have := hfd M
    have := hfd N
    exact comp_wordOp hf w
  exact ⟨(isUnit_completion (X := ⟨_, hT⟩) fun M => by
    have := hfd M
    exact isUnit_wordOp M w).unit, fun _ => rfl⟩

omit [DecidableEq I] in
/-- The inverse of a unit of `𝒰` is taken in each object. -/
theorem inv_apply (T : (completion C q)ˣ) (M : OIntRep C q) :
    (↑T⁻¹ : completion C q).1 M = Ring.inverse (T.1.1 M) :=
  (Ring.inverse_unit (Units.map ((Pi.evalMonoidHom (fun A : OIntRep C q => Module.End k A.V) M).comp
    (completion C q).val.toMonoidHom) T)).symm

end Units

variable [CharZero k] {s : kˣ} [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- **The universal K-matrix** `Υ ξ T_(w_X)⁻¹ T_(w₀)⁻¹` of `B_{c,s}`, for the quasi-K-matrix `Υ`
for the parameters moved by `φ = τ₀ τ` and any function `ξ` with its functional equation and values
on the simple roots. -/
theorem isUniversalKMatrix_mul {σ : RatFunc ℚ →+* k}
    (hσ : σ RatFunc.X = ((s ^ C.index : kˣ) : k)) {X : Set I} {τ : Equiv.Perm I}
    (hadm : C.IsFormAdmissiblePair X τ) {w : List I} (hw : C.IsLongestWordIn X w)
    {c t : {i // i ∉ X} → k} (hct : C.IsWordAdmissibleParameters X τ w c t) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) (hφ : C.IsFormAutomorphism (τ₀.trans τ)) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) {cφ tφ : {i // i ∉ X} → k}
    (hcφ : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X), cφ i = c ⟨_, h⟩)
    (htφ : ∀ (i : {i // i ∉ X}) (h : (τ₀.trans τ) i ∉ X), tφ i = t ⟨_, h⟩)
    {x : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (hx : Uq.IsQuasiKFamily k (s ^ C.index) C X τ w cφ tφ x) {Υ : completion C (s ^ C.index)}
    (hΥ : ∀ (M : OIntRep C (s ^ C.index)) (v : M.V), Υ.1 M v = ∑ᶠ μ, M.ρ (x μ) v)
    {γ : I → kˣ} (hγX : ∀ j ∈ X, γ j = 1) (hγ : ∀ i : {i // i ∉ X}, (γ i : k) = -cφ i)
    {ξ : (I → ℤ) → kˣ} (hξ : ∀ x y, ξ (x + y) = ξ x * ξ y *
      s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y))
    (hξα : ∀ i, ξ (C.toWeight (single i 1 : I →₀ ℤ)) = γ i * (s ^ C.index) ^
      (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1))))
    {T T₀ : (completion C (s ^ C.index))ˣ} (hT : ∀ M, T.1.1 M = wordOp M w)
    (hT₀ : ∀ M, T₀.1.1 M = wordOp M w₀) :
    IsUniversalKMatrix (hφ.equiv k _) (Uq.wordSubalgebra k (s ^ C.index) C X τ w c t)
      (Υ * diagonal C (s ^ C.index) (fun x => (ξ x : k)) * ↑T⁻¹ * ↑T₀⁻¹) := by
  classical
  have hC := hfin.out
  have hX := hadm.oppositionInvolution_mem_iff hC hτ₀
  have hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C))
      (Uq.wordSubalgebra k (s ^ C.index) C X τ w c t) :=
    Uq.isRightCoideal_of_isAdmissiblePair hσ hC hadm.toIsAdmissiblePair hw
  have hR := (isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix
  have hφX : ∀ i : {i // i ∉ X}, (τ₀.trans τ) i ∉ X := fun i h =>
    i.2 ((hadm.trans_mem_iff hC hτ₀ i).1 h)
  have hct' : C.IsWordAdmissibleParameters X τ w cφ tφ :=
    hadm.isAdmissibleParameters_trans hC hτ₀ hw hct
      (fun i j h => (hcφ i (hφX i)).trans (congrArg c (Subtype.ext h)))
      fun i j h => (htφ i (hφX i)).trans (congrArg t (Subtype.ext h))
  obtain ⟨Υ', hΥ', hΥu, hΥB, hΥE, -, hΥK, hΥv, hΥt⟩ :=
    exists_quasiK hC hadm hw (fun j hj => (hct'.2.2 j hj).1) hx
  obtain rfl : Υ = Υ' :=
    Subtype.ext (funext fun M => LinearMap.ext fun v => (hΥ M v).trans (hΥ' M v).symm)
  have hmul : ∀ {u : List I} {S : (completion C (s ^ C.index))ˣ}, (∀ M, S.1.1 M = wordOp M u) →
      ∀ y, S.1 * ofUq C (s ^ C.index) y =
        ofUq C (s ^ C.index) (Uq.braidWord k _ hC hq.out u y) * S.1 := fun {u S} hS y =>
    Subtype.ext (funext fun M => by
      have := M.finiteDimensional
      have h := wordOp_mul hC M u y
      rw [← hS] at h
      exact h)
  have hξ' := scalar_add_toWeight hadm hw hξ
  set K := Υ * diagonal C (s ^ C.index) (fun x => (ξ x : k)) * ↑T⁻¹ * ↑T₀⁻¹ with hK
  have hKi : K = Υ * diagonal C (s ^ C.index) (fun x => (ξ x : k)) * Ring.inverse T.1 *
      Ring.inverse T₀.1 := by
    rw [hK, Ring.inverse_unit, Ring.inverse_unit]
  have hKu : IsUnit K :=
    ((hΥu.mul (isUnit_diagonal fun x => (ξ x).ne_zero)).mul (Units.isUnit _)).mul (Units.isUnit _)
  have hKB : ∀ b ∈ Uq.wordSubalgebra k (s ^ C.index) C X τ w c t,
      K * ofUq C (s ^ C.index) b =
        ofUq C (s ^ C.index) (Uq.diagramHom k (s ^ C.index) (τ₀.trans τ) hφ.toIsDiagramAutomorphism
            hφ.d_apply b) * K := fun b hb => by
    rw [hKi]
    exact kMatrix_mul_ofUq hC hσ hadm hw hct hτ₀.involutive hX
      (hτ₀.comm hadm.isFormAutomorphism) (hτ₀.wordProd_single hw₀)
      (Uq.braidWord_longest_E hσ hC hq.out hτ₀ hw₀) (Uq.braidWord_longest_F hσ hC hq.out hτ₀ hw₀)
      (Uq.braidWord_longest_comm hσ hC hq.out hτ₀ hw₀ hX hw) hφ
      (hadm.thetaWord_mapDomain_trans hC hτ₀ hw) hcφ htφ hγX hγ hξ' hξα
      (scalar_neg_single hξ' hξα)
      (fun i _ => scalar_neg_thetaWord hξ' hξα hadm hw hγX i) T.isUnit T₀.isUnit
      (hmul hT) (hmul hT₀) hΥB (fun β hβ => (hΥK β hβ).symm) (fun j hj => (hΥE j hj).symm) hb
  refine ⟨hKu, hKB, fun M N => ?_, hB⟩
  rw [Supplements.braidingHom_val, Supplements.braidingHom_val, braiding_eq_exchange,
    braiding_eq_exchange]
  refine (kMatrix_comul_eq two_ne_zero hC hσ hR hadm hw
    hτ₀.isFormAutomorphism hφ (hτ₀.weightWord_eq hw₀)
    (fun M N a b => LinearMap.congr_fun (hR.mul_wordOp_tensor hC hσ hτ₀ hw₀ M N) (a ⊗ₜ[k] b))
    hξ hΥv hΥt (fun A => ?_) hKu hKB M N).trans (rTensor_comp_exchange _ M N).symm
  rw [← hT, ← hT₀, ← inv_apply, ← inv_apply]
  rfl

/-- **A universal K-matrix exists** for `B_{c,s}` when `s` is a square and every `-c_i` has a root
of order the index, and it can be taken to carry `T_(w₀) T_(w_X) v` to a multiple of `v` for every
highest weight vector `v`. -/
theorem exists_isUniversalKMatrix_highest {σ : RatFunc ℚ →+* k}
    (hσ : σ RatFunc.X = ((s ^ C.index : kˣ) : k)) {X : Set I} {τ : Equiv.Perm I}
    (hadm : C.IsFormAdmissiblePair X τ) {w : List I} (hw : C.IsLongestWordIn X w)
    {c t : {i // i ∉ X} → k} (hct : C.IsWordAdmissibleParameters X τ w c t) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) (hφ : C.IsFormAutomorphism (τ₀.trans τ)) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) (hs : IsSquare (s : k))
    (hc : ∀ i, ∃ r : k, r ^ C.index.natAbs = -c i) :
    ∃ K, IsUniversalKMatrix (hφ.equiv k _) (Uq.wordSubalgebra k (s ^ C.index) C X τ w c t) K ∧
      ∀ (M : OIntRep C (s ^ C.index)) (x : I → ℤ), ∀ v ∈ M.weightPiece x,
        (∀ i, M.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0) →
          ∃ a : kˣ, K.1 M (wordOp M w₀ (wordOp M w v)) = (a : k) • v := by
  have hC := hfin.out
  have hφX : ∀ i : {i // i ∉ X}, (τ₀.trans τ) i ∉ X := fun i h =>
    i.2 ((hadm.trans_mem_iff hC hτ₀ i).1 h)
  have hct' : C.IsWordAdmissibleParameters X τ w (fun i => c ⟨_, hφX i⟩) fun i => t ⟨_, hφX i⟩ :=
    hadm.isAdmissibleParameters_trans hC hτ₀ hw hct
      (fun i j h => congrArg c (Subtype.ext h)) fun i j h => congrArg t (Subtype.ext h)
  obtain ⟨γ, ξ, hγX, hγ, hξ, hξα⟩ := exists_scalar hs (C.index_ne_zero hC) hadm hw
    (fun i => neg_ne_zero.2 (hct'.1 i)) fun i => hc _
  obtain ⟨x, hx⟩ := Uq.exists_isQuasiKFamily hσ hC hadm hw hct'
  obtain ⟨Υ, hΥ, -, -, -, -, -, hΥv, -⟩ :=
    exists_quasiK hC hadm hw (fun j hj => (hct'.2.2 j hj).1) hx
  obtain ⟨T, hT⟩ := exists_unit_wordOp (C := C) (q := s ^ C.index) w
  obtain ⟨T₀, hT₀⟩ := exists_unit_wordOp (C := C) (q := s ^ C.index) w₀
  refine ⟨_, isUniversalKMatrix_mul hσ hadm hw hct hτ₀ hφ hw₀ (fun _ _ => rfl) (fun _ _ => rfl) hx
    hΥ hγX hγ hξ hξα hT hT₀, fun M y v hv hE => ⟨ξ y, ?_⟩⟩
  have := M.finiteDimensional
  rw [kMatrix_apply_wordOp (fun M => ?_) M hv, hΥv M v hE]
  rw [← hT, ← hT₀, ← inv_apply, ← inv_apply]
  rfl

end FurtherTheorems.QuasiKMatrix
