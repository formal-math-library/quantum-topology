import Canon.Lemmas.Lie.CasimirTensorSum
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.Lie.AdjointSquare
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The Casimir tensor on the square of a top vector

Let `g` be a finite-dimensional Lie algebra over a field of characteristic zero with Chevalley
generators of the type of a Cartan datum `C` of finite type, and let `e` be a vector of weight
`θ` for the `hᵢ` such that the weight space of `2θ` in `g ⊗ g` is the line of `e ⊗ e`.  Every
invariant of `U(g) ⊗ U(g)` multiplies `e ⊗ e` by a scalar.  For the Casimir tensor of an
invariant form with `B(hᵢ, hᵢ) c dᵢ = 1` the scalar is `κ = 2 c ∑ dᵢ cᵢⱼ dⱼ θᵢ θⱼ`, where `(cᵢⱼ)`
is the inverse of the matrix `(dᵢ aᵢⱼ)`; it is not zero when `θ ≠ 0`.  This `κ` is the exponent
of the scalar by which the universal R-matrix of the `h`-adic quantum group at `q = e^{-c h}`
acts on the square of a highest weight vector of weight `θ`.

## Main definitions

* `QuantumGroup.UhB.rMatrix.topScalar C c θ`: the scalar `κ = 2 c ∑ dᵢ cᵢⱼ dⱼ θᵢ θⱼ`.
-/

universe u

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The diagonal copy of `g` in `U(g) ⊗ U(g)` acts on `g ⊗ g` as `g` does on the tensor product
of two copies of its adjoint module. -/
theorem adjointSq_diag_apply (x : g) (z : g ⊗[k] g) : adjointSq k g (diag k g 2 x) z = ⁅x, z⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, lie_zero]
  | tmul a b => rw [adjointSq_diag, TensorProduct.LieModule.lie_tmul_right]
  | add z₁ z₂ h₁ h₂ => rw [map_add, lie_add, h₁, h₂]

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] [CharZero K] {g : Type u} [LieRing g] [LieAlgebra K g]
  {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The scalar `κ = 2 c ∑_{i,j} d_i c_ij d_j θ_i θ_j`, where `(c_ij)` is the inverse of the
matrix `(d_i a_ij)`: twice the value on the weight `θ`, given by its values `θ_i` on the
coroots, of the quadratic form of the Cartan part of the universal R-matrix at `q = e^{-c h}`. -/
noncomputable def rMatrix.topScalar (c : K) (θ : I → ℤ) : K :=
  2 * c * algebraMap ℚ K (∑ i, ∑ j, C.d i * rMatrix.invPairing C i j * C.d j * θ i * θ j)

omit [DecidableEq I] in
/-- The square length of an element of the root lattice is its value under the quadratic form of
the matrix `(d_i a_ij)`. -/
private theorem rMatrix.topScalar_rootNorm_eq (β : I → ℤ) :
    C.rootNorm β = β ⬝ᵥ (Matrix.of fun i j => C.pairing i j).mulVec β := by
  simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight,
    CartanDatum.simpleRoot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Matrix.of_apply, CartanDatum.pairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- For a Cartan datum of finite type the matrix `(d_i a_ij)` has nonzero determinant. -/
private theorem rMatrix.topScalar_det_ne_zero (hC : C.IsFiniteType) :
    (Matrix.of fun i j => C.pairing i j).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := hC v hv0
  rw [rMatrix.topScalar_rootNorm_eq, hv, dotProduct_zero] at h
  exact lt_irrefl _ h

/-- For a Cartan datum of finite type, the value on a nonzero vector of the quadratic form of
the inverse of the matrix `(d_i a_ij)` is positive. -/
private theorem rMatrix.topScalar_sum_pos (hC : C.IsFiniteType) {θ : I → ℤ} (hθ : θ ≠ 0) :
    0 < ∑ i, ∑ j, (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j * θ i * θ j := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix I I ℤ, A = Matrix.of fun i j => C.pairing i j := ⟨_, rfl⟩
  have hdet : A.det ≠ 0 := hA ▸ rMatrix.topScalar_det_ne_zero C hC
  obtain ⟨v, hv⟩ : ∃ v : I → ℤ, v = fun i => (C.d i : ℤ) * θ i := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : I → ℤ, β = A.adjugate.mulVec v := ⟨_, rfl⟩
  -- `A β = det A • v`, so `β ≠ 0` and `(β, β) = det A * (v, adj A v)`
  have hAβ : A.mulVec β = A.det • v := by
    rw [hβ, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero] at hAβ
    apply hθ
    funext i
    have h1 : A.det * ((C.d i : ℤ) * θ i) = 0 := by
      have h2 := congrFun hAβ i
      rw [hv] at h2
      simpa using h2.symm
    have hd : (C.d i : ℤ) ≠ 0 := by
      have := C.d_pos i
      positivity
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 hdet
    · exact (mul_eq_zero.mp h3).resolve_left hd
  have hnorm : C.rootNorm β = A.det * (v ⬝ᵥ A.adjugate.mulVec v) := by
    rw [rMatrix.topScalar_rootNorm_eq, ← hA, hAβ, dotProduct_smul, smul_eq_mul, ← hβ,
      dotProduct_comm]
  have hpos : 0 < C.rootNorm β := hC β hβ0
  -- the inverse over the rationals is the adjugate divided by the determinant
  have hinv : rMatrix.invPairing C = ((A.det : ℚ))⁻¹ • A.adjugate.map (Int.castRingHom ℚ) := by
    have hmap : (Matrix.of fun i j => (C.pairing i j : ℚ)) = A.map (Int.castRingHom ℚ) := by
      rw [hA]
      rfl
    have h1 : (A.map (Int.castRingHom ℚ)).adjugate = A.adjugate.map (Int.castRingHom ℚ) :=
      (RingHom.map_adjugate (Int.castRingHom ℚ) A).symm
    have h2 : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) A).symm
    rw [rMatrix.invPairing, hmap, Matrix.inv_def, h1, h2, Ring.inverse_eq_inv']
  have hsum : ∑ i, ∑ j, (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j * θ i * θ j =
      ((A.det : ℚ))⁻¹ * ((v ⬝ᵥ A.adjugate.mulVec v : ℤ) : ℚ) := by
    rw [hinv, hv]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hdetQ : (A.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  have hnormQ : ((C.rootNorm β : ℤ) : ℚ) =
      (A.det : ℚ) * ((v ⬝ᵥ A.adjugate.mulVec v : ℤ) : ℚ) := by
    rw [hnorm, Int.cast_mul]
  have hposQ : (0 : ℚ) < (C.rootNorm β : ℤ) := Int.cast_pos.mpr hpos
  have heq : ((A.det : ℚ))⁻¹ * ((v ⬝ᵥ A.adjugate.mulVec v : ℤ) : ℚ) =
      ((C.rootNorm β : ℤ) : ℚ) / (A.det : ℚ) ^ 2 := by
    rw [hnormQ]
    field_simp
  rw [hsum, heq]
  exact div_pos hposQ (by positivity)

/-- For a Cartan datum of finite type, the scalar `κ` of a nonzero weight is not zero. -/
theorem rMatrix.topScalar_ne_zero (hC : C.IsFiniteType) {c : K} (hc : c ≠ 0) {θ : I → ℤ}
    (hθ : θ ≠ 0) : rMatrix.topScalar C c θ ≠ 0 := by
  have hpos := rMatrix.topScalar_sum_pos C hC hθ
  rw [rMatrix.topScalar]
  refine mul_ne_zero (mul_ne_zero two_ne_zero hc) ?_
  rw [Ne, map_eq_zero_iff _ (algebraMap ℚ K).injective]
  exact hpos.ne'

variable {C}

omit [CharZero K] [Fintype I] [DecidableEq I] in
/-- An invariant of `U(g) ⊗ U(g)` multiplies the square `e ⊗ e` of a vector of
weight `θ` by a scalar, when the weight space of `2θ` in `g ⊗ g` is the line of `e ⊗ e`. -/
theorem exists_adjointSq_tmul_top {hh : I → g} {e : g} {θ : I → ℤ}
    (he : ∀ i, ⁅hh i, e⁆ = (θ i : K) • e)
    (h2line : ∀ z : g ⊗[K] g, (∀ i, ⁅hh i, z⁆ = ((2 * θ i : ℤ) : K) • z) →
      ∃ a : K, z = a • (e ⊗ₜ[K] e))
    {x : ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K g} (hx : x ∈ invariants K g 2) :
    ∃ a : K, adjointSq K g x (e ⊗ₜ[K] e) = a • (e ⊗ₜ[K] e) := by
  refine h2line _ fun i => ?_
  rw [invariants, Subalgebra.mem_centralizer_iff] at hx
  have hcomm : diag K g 2 (hh i) * x = x * diag K g 2 (hh i) := hx _ ⟨hh i, rfl⟩
  rw [← adjointSq_diag_apply, ← Module.End.mul_apply, ← map_mul, hcomm, map_mul,
    Module.End.mul_apply, adjointSq_diag_apply, TensorProduct.LieModule.lie_tmul_right, he,
    TensorProduct.smul_tmul, ← two_smul K, TensorProduct.tmul_smul, smul_smul, map_smul]
  push_cast
  rfl

omit [CharZero K] [DecidableEq I] in
/-- For an invariant symmetric form `B` on a Lie algebra with Chevalley generators,
`B(hᵢ, hⱼ) = aᵢⱼ B(eᵢ, fᵢ)`, where `[hⱼ, eᵢ] = aᵢⱼ eᵢ`. -/
theorem lieBasis_form_h_h {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)
    (B : LinearMap.BilinForm K g) (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (i j : I) :
    B (b.h i) (b.h j) = (b.A i j : K) * B (b.e i) (b.f i) := by
  rw [← (b.sl2 i).lie_e_f, hinv, ← lie_skew (b.e i) (b.h j), b.lie_h_e, map_neg, neg_neg,
    map_zsmul, hsymm.eq (b.f i) (b.e i), zsmul_eq_mul]

/-- For an invariant symmetric form with `B(hᵢ, hᵢ) c dᵢ = 1` the matrix
`B(hᵢ, hⱼ) = aⱼᵢ / (2 c dᵢ)` has the inverse `(2 c dᵢ cᵢⱼ dⱼ)`: if `B(hᵢ, ∑ aⱼ hⱼ) = β θᵢ` for all
`i`, then `∑ aⱼ θⱼ = β κ` with `κ = 2 c ∑ dᵢ cᵢⱼ dⱼ θᵢ θⱼ`. -/
theorem sum_mul_eq_mul_topScalar (hC : C.IsFiniteType) {𝔥 : LieSubalgebra K g}
    (b : LieAlgebra.Basis I 𝔥) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm K g) (hsymm : B.IsSymm) (hinv : B.lieInvariant g) {c : K}
    (hBd : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1) {θ : I → ℤ} {a : I → K} {β : K}
    (ha : ∀ i, B (b.h i) (∑ j, a j • b.h j) = β * (θ i : K)) :
    ∑ j, a j * (θ j : K) = β * rMatrix.topScalar C c θ := by
  -- the Gram matrix of the `hᵢ`
  have hG : ∀ i j, B (b.h i) (b.h j) = (C.cartan i j : K) * B (b.e j) (b.f j) := fun i j => by
    rw [hsymm.eq, lieBasis_form_h_h b B hsymm hinv, hb]
  have hx : ∀ i, 2 * (c * C.d i) * B (b.e i) (b.f i) = 1 := fun i => by
    have h := hBd i
    rw [hG, C.cartan_diag] at h
    push_cast at h
    linear_combination h
  -- the inverse of the matrix `(dᵢ aᵢⱼ)`, over `K`
  have hM : ∀ k j, ∑ i, (C.d i : K) * algebraMap ℚ K (rMatrix.invPairing C i k) *
      (C.cartan i j : K) = if k = j then 1 else 0 := fun k j => by
    have h := congrArg (algebraMap ℚ K)
      (rMatrix.sum_invPairing_mul_cartan hC.isUnit_det_pairing k j)
    rw [map_sum] at h
    simp only [map_mul, map_natCast, map_intCast] at h
    rw [h]
    split_ifs <;> simp
  -- `aₖ B(eₖ, fₖ) = β ∑ᵢ cᵢₖ dᵢ θᵢ`
  have key : ∀ k, a k * B (b.e k) (b.f k) =
      β * ∑ i, algebraMap ℚ K (rMatrix.invPairing C i k) * (C.d i : K) * (θ i : K) := fun k => by
    have h1 : ∀ i, algebraMap ℚ K (rMatrix.invPairing C i k) * (C.d i : K) * (β * (θ i : K)) =
        ∑ j, a j * B (b.e j) (b.f j) * ((C.d i : K) * algebraMap ℚ K (rMatrix.invPairing C i k) *
          (C.cartan i j : K)) := fun i => by
      rw [← ha i, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, hG]
      ring
    rw [Finset.mul_sum]
    calc a k * B (b.e k) (b.f k)
        = ∑ j, a j * B (b.e j) (b.f j) * (if k = j then 1 else 0) := by
          rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
            (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, mul_one]
      _ = ∑ i, β * (algebraMap ℚ K (rMatrix.invPairing C i k) * (C.d i : K) * (θ i : K)) := by
          simp_rw [← hM, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← h1 i]
          ring
  calc ∑ j, a j * (θ j : K)
      = ∑ j, 2 * (c * C.d j) * (θ j : K) * (a j * B (b.e j) (b.f j)) :=
        Finset.sum_congr rfl fun j _ => by linear_combination (-(a j * (θ j : K))) * hx j
    _ = β * rMatrix.topScalar C c θ := by
        simp_rw [key, rMatrix.topScalar, map_sum, map_mul, map_natCast, map_intCast,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- The Casimir tensor of an invariant symmetric nondegenerate form with
`B(hᵢ, hᵢ) c dᵢ = 1` multiplies the square `e ⊗ e` of a vector of weight `θ` by
`κ = 2 c ∑ dᵢ cᵢⱼ dⱼ θᵢ θⱼ`, when the `ad hᵢ` are simultaneously diagonalisable with integral
weights, the weight space of `0` in `g` is spanned by the `hᵢ` and the weight space of `2θ` in
`g ⊗ g` is the line of `e ⊗ e`. -/
theorem adjointSq_legPair_casimirTensor_tmul_top [Module.Finite K g] (hC : C.IsFiniteType)
    {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) {c : K} (hBd : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1)
    {e : g} {θ : I → ℤ}
    (hdiag : ⨆ ν : I → ℤ, ⨅ i, Module.End.eigenspace (LieAlgebra.ad K g (b.h i)) (ν i : K) = ⊤)
    (hzero : ∀ v : g, (∀ i, ⁅b.h i, v⁆ = 0) → v ∈ Submodule.span K (Set.range b.h))
    (he : ∀ i, ⁅b.h i, e⁆ = (θ i : K) • e)
    (h2line : ∀ z : g ⊗[K] g, (∀ i, ⁅b.h i, z⁆ = ((2 * θ i : ℤ) : K) • z) →
      ∃ a : K, z = a • (e ⊗ₜ[K] e)) :
    adjointSq K g (legPair K g 2 0 1 (LieAlgebra.casimirTensor B)) (e ⊗ₜ[K] e) =
      rMatrix.topScalar C c θ • (e ⊗ₜ[K] e) := by
  classical
  by_cases he0 : e = 0
  · subst he0
    rw [TensorProduct.zero_tmul, map_zero, smul_zero]
  obtain ⟨t, ht⟩ : ∃ t, t = LieAlgebra.casimirTensor B := ⟨_, rfl⟩
  rw [← ht]
  have htinv : ∀ x : g, ⁅x, t⁆ = 0 := fun x => by
    rw [ht]
    exact LieAlgebra.lie_casimirTensor_of_lieInvariant B hinv x
  -- the tensor `t` acts on `e ⊗ e` by a scalar `κ'`
  obtain ⟨κ', hκ'⟩ := exists_adjointSq_tmul_top he h2line
    (legPair_mem_invariants K g 2 0 1 htinv)
  -- the action of a two-tensor on `e ⊗ e` is the tensor square of `x ↦ ⁅x, e⁆`
  obtain ⟨φ, hφ⟩ : ∃ φ : g →ₗ[K] g, φ = -(LieAlgebra.ad K g e) := ⟨_, rfl⟩
  have hφa : ∀ x, φ x = ⁅x, e⁆ := fun x => by
    rw [hφ, LinearMap.neg_apply, LieAlgebra.ad_apply, lie_skew]
  have hΦ : ∀ s : g ⊗[K] g, adjointSq K g (legPair K g 2 0 1 s) (e ⊗ₜ[K] e) =
      TensorProduct.map φ φ s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
    | tmul x x' => rw [adjointSq_legPair_tmul, TensorProduct.map_tmul, hφa, hφa]
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, map_add]
  -- contraction of the first factor with `B · y`
  have hcontr : ∀ y : g, (κ' * B e y) • e = ⁅⁅e, y⁆, e⁆ := by
    intro y
    have key : ∀ s : g ⊗[K] g,
        TensorProduct.lid K g (LinearMap.rTensor g (B.flip y) (TensorProduct.map φ φ s)) =
          φ (TensorProduct.lid K g (LinearMap.rTensor g (B.flip ⁅e, y⁆) s)) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul x x' =>
        have h1 : B ⁅x, e⁆ y = B x ⁅e, y⁆ := by
          rw [← lie_skew x e, map_neg, LinearMap.neg_apply, hinv e x y, neg_neg]
        rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul,
          LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply, hφa, h1]
      | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have h3 := congrArg
      (fun z => TensorProduct.lid K g (LinearMap.rTensor g (B.flip y) z)) hκ'
    rw [hΦ, key, ht, LieAlgebra.contract_casimirTensor B hB, hφa, map_smul,
      LinearMap.rTensor_tmul, map_smul, TensorProduct.lid_tmul,
      LinearMap.BilinForm.flip_apply, smul_smul] at h3
    exact h3.symm
  -- a joint eigenvector `y` of the `ad hᵢ` with `B e y ≠ 0`
  have hBe : B e ≠ 0 := fun h0 => he0 (hB.1 (h0.trans (map_zero B).symm))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, B e y₀ ≠ 0 := by
    by_contra hcon
    exact hBe (LinearMap.ext fun y => by_contra fun h => hcon ⟨y, h⟩)
  obtain ⟨ν, y, hy, hBy⟩ : ∃ ν : I → ℤ,
      ∃ y ∈ ⨅ i, Module.End.eigenspace (LieAlgebra.ad K g (b.h i)) (ν i : K), B e y ≠ 0 := by
    by_contra hcon
    have hmem : y₀ ∈ ⨆ ν : I → ℤ,
        ⨅ i, Module.End.eigenspace (LieAlgebra.ad K g (b.h i)) (ν i : K) := by
      rw [hdiag]
      exact Submodule.mem_top
    exact hy₀ (Submodule.iSup_induction _ (motive := fun y => B e y = 0) hmem
      (fun ν y hy => by_contra fun h => hcon ⟨ν, y, hy, h⟩) (map_zero _)
      (fun y₁ y₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]))
  have hyi : ∀ i, ⁅b.h i, y⁆ = (ν i : K) • y := fun i => by
    have h1 := (Submodule.mem_iInf _).1 hy i
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at h1
    exact h1
  -- its weight is `-θ`
  have hν : ∀ i, ((ν i : ℤ) : K) = -(θ i : K) := by
    intro i
    have h1 := hinv (b.h i) e y
    simp only [he i, hyi i, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : ((θ i : K) + (ν i : K)) * B e y = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hBy
  -- so `⁅e, y⁆` has weight zero and is a combination of the `hᵢ`
  have hw0 : ∀ i, ⁅b.h i, ⁅e, y⁆⁆ = 0 := fun i => by
    rw [leibniz_lie, he i, hyi i, hν i, smul_lie, lie_smul, neg_smul, add_neg_cancel]
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hzero _ hw0)
  have hwe : ⁅⁅e, y⁆, e⁆ = (∑ j, a j * (θ j : K)) • e := by
    rw [← ha]
    simp only [sum_lie, smul_lie, he, smul_smul, ← Finset.sum_smul]
  have hBw : ∀ i, B (b.h i) (∑ j, a j • b.h j) = B e y * (θ i : K) := by
    intro i
    rw [ha]
    have h1 := hinv e (b.h i) y
    rw [← lie_skew e (b.h i), he i, map_neg, LinearMap.neg_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at h1
    linear_combination h1
  -- the Gram matrix of the `hᵢ` identifies the scalar
  have hκ := sum_mul_eq_mul_topScalar hC b hb B hsymm hinv hBd hBw
  have h5 := hcontr y
  rw [hwe, hκ] at h5
  have h6 : κ' * B e y = B e y * rMatrix.topScalar C c θ := by
    by_contra hne
    have h7 : (κ' * B e y - B e y * rMatrix.topScalar C c θ) • e = 0 := by
      rw [sub_smul, h5, sub_self]
    exact he0 ((smul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 hne))
  have h8 : κ' = rMatrix.topScalar C c θ :=
    mul_right_cancel₀ hBy (h6.trans (mul_comm _ _))
  rw [hκ', h8]

end UhB

end QuantumGroup
