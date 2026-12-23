/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Centre.FlagEndomorphisms
import Canon.Lemmas.FurtherProofs.TwistedModuli.Extensions
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatGluing
import Canon.Lemmas.FurtherProofs.TwistedModuli.Tensor

/-!
# Tensor products of a family of extensions with a fixed flat bundle

The tensor products of the bundles of a family of extensions with a fixed flat bundle have trivial
determinant if the degrees cancel.  They form a family of bundles for the special linear group.

## Main definitions

* `TwistedModuli.tensorHom`: tensor products of matrices with the identity.

## Main results

* `TwistedModuli.IsScalarFrame.exists_isGluedBy`: **the family of tensor products**.
* `TwistedModuli.IsTwistedFlat.isFlatAt`: flat members of the family.
* `TwistedModuli.IsEquivalent.exists_hom`: isomorphic members of the family.
-/

noncomputable section

open Matrix UpperHalfPlane HopfAlgebra FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open HopfAlgebra.SpecialLinearFunctions UnitaryBundles TensorProduct
open FurtherProofs.LaszloSection
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups Kronecker

namespace TwistedModuli

/-! ### Families of matrices -/

section Families

universe u

variable {k : Type u} [Field k]

/-- A family of functions over a vector space is determined by its members. -/
theorem eq_of_forall_map_aeval {κ A : Type*} [Infinite k] [CommRing A] [Algebra k A]
    {s t : MvPolynomial κ k ⊗[k] A}
    (h : ∀ v : κ → k, Algebra.TensorProduct.map (MvPolynomial.aeval v) (AlgHom.id k A) s =
      Algebra.TensorProduct.map (MvPolynomial.aeval v) (AlgHom.id k A) t) : s = t := by
  let b := Module.Free.chooseBasis k A
  have h1 (v : κ → k) (s : MvPolynomial κ k ⊗[k] A) (i) : MvPolynomial.eval v
      ((Algebra.TensorProduct.basis _ b).repr s i) = (Algebra.TensorProduct.basis k b).repr
        (Algebra.TensorProduct.map (MvPolynomial.aeval v) (AlgHom.id k A) s) i := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul p a => simp
  exact (Algebra.TensorProduct.basis _ b).repr.injective <| Finsupp.ext fun i =>
    MvPolynomial.funext fun v => by rw [h1, h1, h]

/-- **An affine space of matrices with determinant one** is a point of the special linear group over
the polynomials. -/
theorem exists_point_of_matrices [Infinite k] {A : Type*} [CommRing A] [Algebra k A] {κ : Type*}
    [Fintype κ] {L : ℕ} (B₀ : Matrix (Fin L) (Fin L) A) (B : κ → Matrix (Fin L) (Fin L) A)
    (h : ∀ v : κ → k, (B₀ + ∑ p, v p • B p).det = 1) :
    ∃ γ : Points k (SpecialLinearFunctions k L) (MvPolynomial κ k ⊗[k] A), ∀ v : κ → k,
      (pointMatrix (.refl k _) γ).map (Algebra.TensorProduct.map (MvPolynomial.aeval v)
        (AlgHom.id k A)) = (B₀ + ∑ p, v p • B p).map Algebra.TensorProduct.includeRight := by
  let Q : Matrix (Fin L) (Fin L) (MvPolynomial κ k ⊗[k] A) :=
    of fun i l => 1 ⊗ₜ B₀ i l + ∑ p, MvPolynomial.X p ⊗ₜ B p i l
  have hQ (v : κ → k) : Q.map (Algebra.TensorProduct.map (MvPolynomial.aeval v) (AlgHom.id k A)) =
      (B₀ + ∑ p, v p • B p).map Algebra.TensorProduct.includeRight := by
    ext i l
    simp [Q, Matrix.sum_apply, tmul_add, tmul_sum, smul_tmul']
  obtain ⟨γ, hγ⟩ := exists_pointMatrix_eq (.refl k _) (M := Q) <| eq_of_forall_map_aeval fun v => by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hQ, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, h,
      map_one, map_one]
  exact ⟨γ, hγ ▸ hQ⟩

/-- The gluing matrices of the family of extensions are an affine space. -/
theorem familyMatrix_eq {C : TwoChartCurve k} {m N : ℕ} (τ : C.A) (w : Fin N → C.A)
    (v : Fin m × Fin N → k) : familyMatrix τ w v =
      familyMatrix τ w 0 + ∑ p, v p • single p.1.castSucc (Fin.last m) (w p.2) := by
  ext i l
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [familyMatrix, extensionMatrix, updateCol_apply, Matrix.smul_apply, Matrix.single_apply]
  by_cases hl : l = Fin.last m
  · subst hl
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simp [Fintype.sum_prod_type, Fin.castSucc_inj]
    · simp [Fin.castSucc_ne_last]
  · simp [hl, Ne.symm hl]

end Families

/-! ### Tensor products -/

section Tensor

variable {g n r L : ℕ}

/-- The tensor product of a matrix with the identity, with the pairs of indices numbered by `e`. -/
def tensorHom (e : Fin n × Fin r ≃ Fin L) :
    Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin L) (Fin L) ℂ where
  toFun X := reindex e e (X ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))
  map_one' := by simp
  map_mul' X Y := by
    rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul,
      one_mul]
  map_zero' := by simp
  map_add' X Y := by
    rw [add_kronecker]
    rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one, reindex_apply]
    exact congrArg (fun X : Matrix (Fin L) (Fin L) ℂ => c • X) (submatrix_one_equiv _)

theorem det_tensorHom (e : Fin n × Fin r ≃ Fin L) (X : Matrix (Fin n) (Fin n) ℂ) :
    (tensorHom e X).det = X.det ^ r := by
  have h : (tensorHom e X).det = _ := det_reindex_self e _
  rw [h, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin]

variable {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {ζ' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)} {j : RelatorGroup g →* SL(2, ℝ)}
  {ρ₀ ρ : centralHolonomyVariety g _ ζ} {D : Set ℍ}

/-- The tensor product of a homomorphism with the identity of a fixed bundle. -/
theorem IsFlatHom.tensor {ζ'' : Subgroup.center (specialUnitaryGroup (Fin L) ℂ)}
    {f : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ} (h : IsFlatHom j ρ₀ ρ f)
    {e : Fin n × Fin r ≃ Fin L} (hz : kroneckerHom e (ζ, ζ') = ζ'')
    (σ : centralHolonomyVariety g _ ζ') :
    IsFlatHom j (combine hz σ ρ₀) (combine hz σ ρ) fun z => tensorHom e (f z) := by
  refine ⟨fun a b => ?_, fun x z z' hz' => ?_⟩
  · obtain ⟨k, hk⟩ := h.exists_hasPoles (e.symm a).1 (e.symm b).1
    exact ⟨_, hk.mul (hasPoles_const ((1 : Matrix (Fin r) (Fin r) ℂ) (e.symm a).2 (e.symm b).2))⟩
  · have h1 (M M' : Matrix (Fin n) (Fin n) ℂ) (S S' : Matrix (Fin r) (Fin r) ℂ) :
        reindex e e (M ⊗ₖ S) * reindex e e (M' ⊗ₖ S') = reindex e e ((M * M') ⊗ₖ (S * S')) := by
      rw [mul_kronecker_mul, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv]
    refine (h1 _ (ρ₀.1 (some x)).1 _ (σ.1 (some x)).1).trans (Eq.trans ?_
      (h1 (ρ.1 (some x)).1 _ (σ.1 (some x)).1 _).symm)
    rw [h.apply_smul x z z' hz', one_mul, mul_one]

variable {e : Fin n × Fin r ≃ Fin L} {E : Type} [CommRing E] [Algebra ℂ E]
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}

/-- The values of a matrix at a member of a family. -/
theorem map_lift_eq {R : Type} [CommRing R] [Algebra ℂ R] (Q : Matrix (Fin L) (Fin L) (R ⊗[ℂ] E))
    (χ : R →ₐ[ℂ] ℂ) (v : E →ₐ[ℂ] ℂ) :
    Q.map (Algebra.TensorProduct.lift χ v fun _ _ => .all _ _) =
      (Q.map (Algebra.TensorProduct.map χ (AlgHom.id ℂ E))).map
        (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) v fun _ _ => .all _ _) := by
  have h := lift_comp_eq χ (AlgHom.id ℂ ℂ) v
  rw [AlgHom.id_comp] at h
  rw [h, Matrix.map_map]
  rfl

/-- The determinant of an endomorphism of a tensor product. -/
theorem det_eq_one_of_map_eq (hv : IsChart j D v) {a : {z // z ∉ D} → GL (Fin n) ℂ}
    {α β : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ} {X : Matrix (Fin n) (Fin n) E}
    {B : Matrix (Fin L) (Fin L) E}
    (hB : ∀ z, B.map (v z) = α z * tensorHom e ((a z).1 * X.map (v z) * (a z)⁻¹.1) * β z)
    (hα : ∀ z, (α z).det = 1) (hβ : ∀ z, (β z).det = 1) (hX : X.det = 1) : B.det = 1 :=
  hv.eq_of_forall fun z => by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hB, det_mul, det_mul, hα, hβ, det_tensorHom,
      det_units_conj, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hX, map_one, one_pow, one_mul,
      one_mul]

/-- Products of conjugate matrices. -/
theorem mul_eq_mul_of_conj {A₀ A₁ Q Q' E₀ E₁ F₀ F₁ P P' : Matrix (Fin L) (Fin L) ℂ}
    (h₀ : IsUnit A₀.det) (h₁ : IsUnit A₁.det) (hQ : Q * A₁ = A₀ * P) (hQ' : Q' * A₁ = A₀ * P')
    (hE₀ : E₀ = A₀ * F₀ * A₀⁻¹) (hE₁ : E₁ = A₁ * F₁ * A₁⁻¹) (h : P * F₁ = F₀ * P') :
    Q * E₁ = E₀ * Q' := by
  refine ((isUnit_iff_isUnit_det _).2 h₁).mul_right_cancel ?_
  rw [mul_assoc E₀, hQ', hE₀, hE₁, mul_assoc, nonsing_inv_mul_cancel_right _ _ h₁, ← mul_assoc, hQ,
    mul_assoc, h, mul_assoc _ _⁻¹, nonsing_inv_mul_cancel_left _ _ h₀, mul_assoc]

variable [NeZero L] {τ₁ τ : centralHolonomyVariety g _ (specialUnitaryCentre L 0)}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Flat bundles of degree zero are trivial over a chart. -/
theorem exists_isFlatHom_trivial (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hD : D.Nonempty)
    (hDh : ∀ γ z, mirrorHom h γ • z ∈ D ↔ z ∈ D) (hτ₁ : surfaceHom τ₁ = 1) :
    ∃ f : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ, IsFlatHom (mirrorHom h) τ₁ τ f ∧
      ∀ z, (f z).det = 1 := by
  obtain ⟨k, A, hA, -⟩ := exists_isPolarFrame (N := L) hg hh hD hDh 1
  have hA := hA (surfaceHom τ)
  refine ⟨fun z => A (surfaceHom τ) z, ⟨fun a b => ⟨k, hA.hasPoles a b⟩, fun x z z' hz => ?_⟩,
    fun z => hA.det_eq_one z z.2⟩
  have h1 := hA.apply_smul (.of x) z
  rw [surfaceHom_of, hz] at h1
  rw [← surfaceHom_of, hτ₁]
  exact (mul_one _).trans h1

variable {σ : centralHolonomyVariety g _ ζ'}

/-- The endomorphisms of a tensor product, in frames with trivial determinant. -/
theorem IsScalarFrame.exists_map_eq (hτ₁ : surfaceHom τ₁ = 1) (hv : IsChart j D v)
    {a : {z // z ∉ D} → GL (Fin n) ℂ} (ha : IsScalarFrame j ρ₀ a)
    (hz : kroneckerHom e (ζ, ζ') = specialUnitaryCentre L 0)
    {α β : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ} (hα : IsFlatHom j (combine hz σ ρ₀) τ₁ α)
    (hβ : IsFlatHom j τ₁ (combine hz σ ρ₀) β) (X : Matrix (Fin n) (Fin n) E) :
    ∃ B : Matrix (Fin L) (Fin L) E, ∀ z,
      B.map (v z) = α z * tensorHom e ((a z).1 * X.map (v z) * (a z)⁻¹.1) * β z := by
  have h1 := (hα.mul ((ha.isFlatHom hv X).tensor hz σ)).mul hβ
  obtain ⟨F, hF⟩ := h1.exists_matrix
  choose B hB using fun i j => hv.exists_eq_of_generators (F i j) fun x z z' hz => by
    have h2 := h1.apply_smul x z z' hz
    rw [← surfaceHom_of, hτ₁] at h2
    have h3 := (mul_one _).symm.trans (h2.trans (one_mul _))
    exact congrFun (congrFun ((congrFun hF z').symm.trans (h3.trans (congrFun hF z))) i) j
  exact ⟨of B, fun z => (Matrix.ext fun i j => hB i j z).trans (congrFun hF z).symm⟩

variable {C : TwoChartCurve ℂ} {U : Cover j C} {e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ}
  {G : GL (Fin n) C.A} {hz : kroneckerHom e (ζ, ζ') = specialUnitaryCentre L 0}
  {α₀ : {z // z ∉ U.D₀} → Matrix (Fin L) (Fin L) ℂ}
  {α₁ : {z // z ∉ U.D₁} → Matrix (Fin L) (Fin L) ℂ} {R : Type} [CommRing R] [Algebra ℂ R]
  {T : TwoChartTorsor (SpecialLinearFunctions ℂ L) C R}
  {γ : Points ℂ (SpecialLinearFunctions ℂ L) (R ⊗[ℂ] C.A)} {χ : R →ₐ[ℂ] ℂ}
  {M : Matrix (Fin n) (Fin n) C.A}

/-- The tensor product of the bundle of `ρ` with that of `σ` is a member of the family. -/
theorem IsTwistedFlat.isFlatAt (hM : IsTwistedFlat U ρ₀ e₀ G ρ M) (hτ₁ : surfaceHom τ₁ = 1)
    (h₀ : IsFlatHom j (combine hz σ ρ₀) τ₁ α₀) (h₁ : IsFlatHom j (combine hz σ ρ₀) τ₁ α₁)
    (d₀ : ∀ z, (α₀ z).det = 1) (d₁ : ∀ z, (α₁ z).det = 1) (hγ : T.IsGluedBy γ)
    (hQ : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, (pointMatrix (.refl ℂ _) γ).map
      (Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) * α₁ ⟨z, fun h => z.2 (.inr h)⟩ =
        α₀ ⟨z, fun h => z.2 (.inl h)⟩ * tensorHom e ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
          (M * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1)) :
    U.IsFlatAt (unitaryPoint L) (surfaceHom (combine hz σ ρ)) T χ := by
  obtain ⟨f₀, f₁, hf₀, hf₁, δ₀, δ₁, hf⟩ := hM
  refine (isFlatAt_iff_exists_isFlatHom hτ₁ hγ).2 ⟨_, _, h₀.mul ((hf₀.inv δ₀).tensor hz σ),
    h₁.mul ((hf₁.inv δ₁).tensor hz σ), fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [det_mul, d₀, det_tensorHom, det_nonsing_inv, δ₀, Ring.inverse_one, one_pow, one_mul]
  · rw [det_mul, d₁, det_tensorHom, det_nonsing_inv, δ₁, Ring.inverse_one, one_pow, one_mul]
  · rw [← mul_assoc, hQ, mul_assoc, ← map_mul]
    refine congrArg (α₀ _ * tensorHom e ·) (inv_eq_right_inv ?_)
    rw [← mul_assoc, ← hf, mul_nonsing_inv _ (δ₁ _ ▸ isUnit_one)]

variable {e₁ : {z // z ∉ U.D₁} → GL (Fin n) ℂ} {χ' : R →ₐ[ℂ] ℂ} {M' : Matrix (Fin n) (Fin n) C.A}

/-- Matrices that glue isomorphic bundles differ by matrices of determinant one. -/
theorem IsEquivalent.exists_det_eq_one (hn : n ≠ 0) (h : IsEquivalent M M') (hM : M.det = G.1.det)
    (hM' : M'.det = G.1.det) :
    ∃ (X₀ : Matrix (Fin n) (Fin n) C.A₀) (X₁ : Matrix (Fin n) (Fin n) C.A₁),
      X₀.det = 1 ∧ X₁.det = 1 ∧ M * X₁.map C.i₁ = X₀.map C.i₀ * M' := by
  obtain ⟨u₀, u₁, hu⟩ := h
  have h1 : C.i₀ u₀.1.det = C.i₁ u₁.1.det := by
    have h1 := congrArg det hu
    rw [det_mul, det_mul, hM, hM', mul_comm] at h1
    rw [AlgHom.map_det, AlgHom.map_det]
    exact (((isUnit_iff_isUnit_det _).1 G.isUnit).mul_right_cancel h1).symm
  obtain ⟨c, hc₀, hc₁⟩ := MainEquivalence.exists_algebraMap_eq_of_global h1
  have hc : c ≠ 0 := by
    rintro rfl
    exact ((isUnit_iff_isUnit_det _).1 u₀.isUnit).ne_zero (hc₀.symm.trans (map_zero _))
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero hn)
  refine ⟨d • u₀.1, d • u₁.1, ?_, ?_, ?_⟩
  · rw [det_smul_of_tower, Fintype.card_fin, hd, ← hc₀, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hc, map_one]
  · rw [det_smul_of_tower, Fintype.card_fin, hd, ← hc₁, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hc, map_one]
  · have h₀ : (d • u₀.1).map C.i₀ = d • u₀.1.map C.i₀ := map_smul C.i₀.mapMatrix d u₀.1
    have h₁ : (d • u₁.1).map C.i₁ = d • u₁.1.map C.i₁ := map_smul C.i₁.mapMatrix d u₁.1
    rw [h₀, h₁, mul_smul_comm, hu, smul_mul_assoc]

/-- Matrices that glue isomorphic bundles belong to isomorphic members of the family. -/
theorem IsEquivalent.exists_hom (h : IsEquivalent M M') (hM : M.det = G.1.det)
    (hM' : M'.det = G.1.det) (he : IsProjectiveFrame U ρ₀ e₀ e₁ G) (hτ₁ : surfaceHom τ₁ = 1)
    (h₀ : IsFlatHom j (combine hz σ ρ₀) τ₁ α₀) (h₁ : IsFlatHom j (combine hz σ ρ₀) τ₁ α₁)
    (d₀ : ∀ z, (α₀ z).det = 1) (d₁ : ∀ z, (α₁ z).det = 1) (hγ : T.IsGluedBy γ)
    (hQ : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, (pointMatrix (.refl ℂ _) γ).map
      (Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) * α₁ ⟨z, fun h => z.2 (.inr h)⟩ =
        α₀ ⟨z, fun h => z.2 (.inl h)⟩ * tensorHom e ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
          (M * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1))
    (hQ' : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, (pointMatrix (.refl ℂ _) γ).map
      (Algebra.TensorProduct.lift χ' (U.v z) fun _ _ => .all _ _) * α₁ ⟨z, fun h => z.2 (.inr h)⟩ =
        α₀ ⟨z, fun h => z.2 (.inl h)⟩ * tensorHom e ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
          (M' * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1)) :
    ∃ T₀ : TwoChartTorsor (SpecialLinearFunctions ℂ L) C ℂ,
      Nonempty (TwoChartTorsor.Hom χ T T₀) ∧ Nonempty (TwoChartTorsor.Hom χ' T T₀) := by
  have hn : n ≠ 0 := (Fin.pos (e.symm 0).1).ne'
  obtain ⟨X₀, X₁, hX₀, hX₁, hX⟩ := h.exists_det_eq_one hn hM hM'
  obtain ⟨E₀, hE₀⟩ := he.isScalarFrame₀.exists_map_eq hτ₁ U.isChart₀ hz h₀ (h₀.inv d₀) X₀
  obtain ⟨E₁, hE₁⟩ := he.isScalarFrame₁.exists_map_eq hτ₁ U.isChart₁ hz h₁ (h₁.inv d₁) X₁
  have i₀ z : ((α₀ z)⁻¹).det = 1 := by rw [det_nonsing_inv, d₀, Ring.inverse_one]
  have i₁ z : ((α₁ z)⁻¹).det = 1 := by rw [det_nonsing_inv, d₁, Ring.inverse_one]
  have δ₀ : E₀.det = 1 := det_eq_one_of_map_eq U.isChart₀ hE₀ d₀ i₀ hX₀
  have δ₁ : E₁.det = 1 := det_eq_one_of_map_eq U.isChart₁ hE₁ d₁ i₁ hX₁
  have hV (z : {z // z ∉ U.D₀ ∪ U.D₁}) :
      (pointMatrix (.refl ℂ _) γ).map (Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) *
        E₁.map (U.v₁ ⟨z, fun h => z.2 (.inr h)⟩) = E₀.map (U.v₀ ⟨z, fun h => z.2 (.inl h)⟩) *
        (pointMatrix (.refl ℂ _) γ).map
          (Algebra.TensorProduct.lift χ' (U.v z) fun _ _ => .all _ _) := by
    obtain ⟨r, hr⟩ := he.eq_smul z
    have h2 (X : Matrix (Fin n) (Fin n) ℂ) : (e₁ ⟨z, fun h => z.2 (.inr h)⟩).1 * X *
        (e₁ ⟨z, fun h => z.2 (.inr h)⟩)⁻¹.1 = (e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
          (G.1.map (U.v z) * X * G⁻¹.1.map (U.v z)) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1 := by
      rw [conj_eq_of_eq_smul (b := e₀ _ * Units.map (U.v z).mapMatrix.toMonoidHom G) hr,
        _root_.mul_inv_rev, ← map_inv]
      simp only [Units.val_mul, mul_assoc]
      rfl
    refine mul_eq_mul_of_conj (d₀ _ ▸ isUnit_one) (d₁ _ ▸ isUnit_one) (hQ z) (hQ' z) (hE₀ _)
      (hE₁ _) ?_
    have h5 : X₀.map (U.v₀ ⟨z, fun h => z.2 (.inl h)⟩) = (X₀.map C.i₀).map (U.v z) :=
      Matrix.ext fun a b => (U.apply_i₀ z _).symm
    have h6 : X₁.map (U.v₁ ⟨z, fun h => z.2 (.inr h)⟩) = (X₁.map C.i₁).map (U.v z) :=
      Matrix.ext fun a b => (U.apply_i₁ z _).symm
    have h7 : G⁻¹.1.map (U.v z) * G.1.map (U.v z) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul]
      exact map_one (U.v z).mapMatrix
    have h8 := congrArg (fun X => X.map (U.v z)) hX
    rw [Matrix.map_mul, Matrix.map_mul] at h8
    rw [h2, h5, h6, ← map_mul, ← map_mul, Matrix.map_mul, Matrix.map_mul]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (G⁻¹.1.map _), h7, one_mul, ← mul_assoc (M.map _), h8, mul_assoc]
  obtain ⟨ε, hε⟩ := exists_pointMatrix_eq (.refl ℂ (SpecialLinearFunctions ℂ L))
    (M := E₀.map (Algebra.TensorProduct.includeRight : C.A₀ →ₐ[ℂ] ℂ ⊗[ℂ] C.A₀)) (by
      rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, δ₀, map_one])
  obtain ⟨δ, hδ⟩ := exists_pointMatrix_eq (.refl ℂ (SpecialLinearFunctions ℂ L))
    (M := E₁.map (Algebra.TensorProduct.includeRight : C.A₁ →ₐ[ℂ] ℂ ⊗[ℂ] C.A₁)) (by
      rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, δ₁, map_one])
  obtain ⟨T₀, hT₀⟩ := TwoChartTorsor.exists_isGluedBy (C := C)
    (paramMap (SpecialLinearFunctions ℂ L) C.A χ' γ)
  refine ⟨T₀, (hγ.nonempty_hom_iff hT₀).2 ⟨ε, δ⁻¹, ?_⟩, (hγ.nonempty_hom_iff hT₀).2 ⟨1, 1, by simp⟩⟩
  rw [map_inv, eq_mul_inv_iff_mul_eq]
  refine pointMatrix_injective (.refl ℂ _) (Matrix.ext fun a b => U.isChart.tensor.eq_of_forall
    fun z => ?_)
  have h1 (χ : R →ₐ[ℂ] ℂ) : (pointMatrix (.refl ℂ _) (paramMap (SpecialLinearFunctions ℂ L) C.A χ
      γ)).map (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z) fun _ _ => .all _ _) =
        (pointMatrix (.refl ℂ _) γ).map
          (Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) := (map_lift_eq _ χ _).symm
  have h2 : (pointMatrix (.refl ℂ _) (pointsMap ℂ (SpecialLinearFunctions ℂ L)
      ((C.res₀ ℂ).restrictScalars ℂ) ε)).map (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z)
        fun _ _ => .all _ _) = E₀.map (U.v₀ ⟨z, fun h => z.2 (.inl h)⟩) := by
    rw [pointMatrix_pointsMap, hε, Matrix.map_map, Matrix.map_map]
    exact congrArg E₀.map (funext fun a => by simp [U.apply_i₀])
  have h3 : (pointMatrix (.refl ℂ _) (pointsMap ℂ (SpecialLinearFunctions ℂ L)
      ((C.res₁ ℂ).restrictScalars ℂ) δ)).map (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z)
        fun _ _ => .all _ _) = E₁.map (U.v₁ ⟨z, fun h => z.2 (.inr h)⟩) := by
    rw [pointMatrix_pointsMap, hδ, Matrix.map_map, Matrix.map_map]
    exact congrArg E₁.map (funext fun a => by simp [U.apply_i₁])
  have h4 := hV z
  rw [← h1, ← h1, ← h2, ← h3, ← Matrix.map_mul, ← Matrix.map_mul, ← pointMatrix_mul,
    ← pointMatrix_mul] at h4
  exact congrFun (congrFun h4 a) b

end Tensor

section Family

variable {g m N r L : ℕ} [NeZero L] {ζ : Subgroup.center (specialUnitaryGroup (Fin (m + 1)) ℂ)}
  {ζ' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)} {j : RelatorGroup g →* SL(2, ℝ)}
  {ρ₀ : centralHolonomyVariety g _ ζ} {τ₁ : centralHolonomyVariety g _ (specialUnitaryCentre L 0)}
  {σ : centralHolonomyVariety g _ ζ'} {e : Fin (m + 1) × Fin r ≃ Fin L}
  {C : TwoChartCurve ℂ} {U : Cover j C} {e₀ : {z // z ∉ U.D₀} → GL (Fin (m + 1)) ℂ}
  {G : GL (Fin (m + 1)) C.A} {hz : kroneckerHom e (ζ, ζ') = specialUnitaryCentre L 0}
  {α₀ : {z // z ∉ U.D₀} → Matrix (Fin L) (Fin L) ℂ}
  {α₁ : {z // z ∉ U.D₁} → Matrix (Fin L) (Fin L) ℂ}

/-- **The tensor products of the extensions with a fixed flat bundle** are a family of bundles with
trivial determinant. -/
theorem IsScalarFrame.exists_isGluedBy (he : IsScalarFrame j ρ₀ e₀) (w : Fin N → C.A)
    (hτ₁ : surfaceHom τ₁ = 1) (h₀ : IsFlatHom j (combine hz σ ρ₀) τ₁ α₀)
    (h₁ : IsFlatHom j (combine hz σ ρ₀) τ₁ α₁) (d₀ : ∀ z, (α₀ z).det = 1)
    (d₁ : ∀ z, (α₁ z).det = 1) :
    ∃ (T : TwoChartTorsor (SpecialLinearFunctions ℂ L) C (MvPolynomial (Fin m × Fin N) ℂ))
      (γ : Points ℂ (SpecialLinearFunctions ℂ L) (MvPolynomial (Fin m × Fin N) ℂ ⊗[ℂ] C.A)),
      T.IsGluedBy γ ∧ ∀ (v : Fin m × Fin N → ℂ) (z : {z // z ∉ U.D₀ ∪ U.D₁}),
        (pointMatrix (.refl ℂ _) γ).map (Algebra.TensorProduct.lift (MvPolynomial.aeval v) (U.v z)
          fun _ _ => .all _ _) * α₁ ⟨z, fun h => z.2 (.inr h)⟩ =
        α₀ ⟨z, fun h => z.2 (.inl h)⟩ * tensorHom e ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
          (familyMatrix G.1.det w v * G⁻¹.1).map (U.v z) *
            (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1) := by
  have i₁ z : ((α₁ z)⁻¹).det = 1 := by rw [det_nonsing_inv, d₁, Ring.inverse_one]
  choose B hB using (he.restrict Set.subset_union_left).exists_map_eq hτ₁ U.isChart hz
    (h₀.restrict Set.subset_union_left) ((h₁.inv d₁).restrict Set.subset_union_right)
  have hB' (v : Fin m × Fin N → ℂ) (z : {z // z ∉ U.D₀ ∪ U.D₁}) :
      (B (familyMatrix G.1.det w 0 * G⁻¹.1) + ∑ p, v p • B (single p.1.castSucc (Fin.last m)
        (w p.2) * G⁻¹.1)).map (U.v z) = α₀ ⟨z, fun h => z.2 (.inl h)⟩ *
          tensorHom e ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
            (familyMatrix G.1.det w v * G⁻¹.1).map (U.v z) *
              (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1) * (α₁ ⟨z, fun h => z.2 (.inr h)⟩)⁻¹ := by
    rw [familyMatrix_eq _ _ v, add_mul, Finset.sum_mul, ← AlgHom.mapMatrix_apply,
      ← AlgHom.mapMatrix_apply]
    simp only [smul_mul_assoc, map_add, map_sum, map_smul, AlgHom.mapMatrix_apply, hB, add_mul,
      mul_add, Finset.sum_mul, Finset.mul_sum, mul_smul_comm]
  obtain ⟨γ, hγ⟩ := exists_point_of_matrices (B (familyMatrix G.1.det w 0 * G⁻¹.1))
    (fun p : Fin m × Fin N => B (single p.1.castSucc (Fin.last m) (w p.2) * G⁻¹.1)) fun v =>
      det_eq_one_of_map_eq U.isChart (hB' v) (fun z => d₀ _) (fun z => i₁ _) (by
        rw [det_mul, familyMatrix, det_extensionMatrix, ← det_mul, Units.mul_inv, det_one])
  obtain ⟨T, hT⟩ := TwoChartTorsor.exists_isGluedBy (C := C) γ
  refine ⟨T, γ, hT, fun v z => ?_⟩
  rw [map_lift_eq, hγ, Matrix.map_map, ← nonsing_inv_mul_cancel_right
    (α₁ ⟨z, fun h => z.2 (.inr h)⟩) (α₀ _ * _) (d₁ _ ▸ isUnit_one), ← hB']
  exact congrArg (Matrix.map _ · * _) (funext fun a => by simp)

end Family

end TwistedModuli
