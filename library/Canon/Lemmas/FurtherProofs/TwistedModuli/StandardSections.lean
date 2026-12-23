/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.Extensions
import Canon.Lemmas.FurtherProofs.TwistedModuli.IndependentSections

/-!
# Extensions with given standard sections

An extension of a line bundle by a trivial bundle on a curve has standard sections, and they are
independent at every point.  Conversely, independent sections of a bundle make it an extension, and
its coordinates depend algebraically on the sections.

## Main definitions

* `TwistedModuli.IsExtension`: a bundle is an extension, with given standard sections.

## Main results

* `TwistedModuli.exists_forall_isExtension`: independent sections with parameters.
* `TwistedModuli.IsExtension.ext`: the sections determine the coordinates of the extension.
-/

open Matrix ClassicalLanglands.Picard TensorProduct
open Algebra.TensorProduct (includeLeft includeRight lTensor)

noncomputable section

namespace TwistedModuli

universe u

/-! ### Matrices that differ in the last column -/

section

variable {R R' F : Type*} [CommRing R] [CommRing R'] [FunLike F R R'] [RingHomClass F R R'] {m : ℕ}

theorem map_extensionMatrix (f : F) (τ : R) (c : Fin m → R) :
    (extensionMatrix τ c).map f = extensionMatrix (f τ) (f ∘ c) := by
  rw [extensionMatrix, map_updateCol, Matrix.map_one _ (map_zero f) (map_one f), Fin.comp_snoc]
  rfl

theorem mul_extensionMatrix (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (τ : R) (c : Fin m → R) :
    U * extensionMatrix τ c = U.updateCol (Fin.last m) (U *ᵥ Fin.snoc c τ) := by
  rw [extensionMatrix, mul_updateCol, Matrix.mul_one]

theorem extensionMatrix_mul (τ σ : R) (c d : Fin m → R) :
    extensionMatrix τ c * extensionMatrix σ d = extensionMatrix (τ * σ) (d + σ • c) := by
  rw [mul_extensionMatrix, extensionMatrix, updateCol_idem]
  congr 1
  ext i
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last => simp [one_apply, (Fin.castSucc_ne_last _).symm]
  | cast i => simp [one_apply, mul_comm]

theorem submatrix_mul_extensionMatrix (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (τ : R)
    (c : Fin m → R) :
    (U * extensionMatrix τ c).submatrix id Fin.castSucc = U.submatrix id Fin.castSucc := by
  rw [mul_extensionMatrix]
  ext i j
  exact updateCol_ne (Fin.castSucc_ne_last j)

/-- Matrices that differ in the last column. -/
theorem exists_eq_mul_extensionMatrix {U V : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hU : U.det = 1)
    (h : V.submatrix id Fin.castSucc = U.submatrix id Fin.castSucc) :
    ∃ c, V = U * extensionMatrix V.det c := by
  let c : Fin (m + 1) → R := U.adjugate *ᵥ V.col (Fin.last m)
  have h1 : V = U * extensionMatrix (c (Fin.last m)) (Fin.init c) := by
    rw [mul_extensionMatrix, Fin.snoc_init_self, mulVec_mulVec, mul_adjugate, hU, one_smul,
      one_mulVec]
    ext i j
    induction j using Fin.lastCases with
    | last => simp
    | cast j => exact (congrFun₂ h i j).trans (updateCol_ne (Fin.castSucc_ne_last j)).symm
  refine ⟨Fin.init c, ?_⟩
  conv_rhs => rw [h1, det_mul, hU, one_mul, det_extensionMatrix]
  exact h1

end

variable {k : Type u} [Field k] {C : TwoChartCurve k} {m N h : ℕ}

/-- **A matrix of functions with one more row than columns** that are independent at every point is
part of a matrix with determinant one. -/
theorem exists_det_eq_one_of_forall {B : Type*} [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] {S : Matrix (Fin (m + 1)) (Fin m) B}
    (hS : ∀ x : B →ₐ[k] k, LinearIndependent k (S.map x).col) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) B, U.submatrix id Fin.castSucc = S ∧ U.det = 1 := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) B := of fun i => Fin.snoc (S i) 0
  let e : (Fin (m + 1) → B) →ₗ[B] B := LinearMap.proj (Fin.last m) ∘ₗ cramer U
  have he (w : Fin (m + 1) → B) : e w = (U.updateCol (Fin.last m) w).det := cramer_apply U w _
  suffices h : LinearMap.range e = ⊤ by
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 h 1
    refine ⟨U.updateCol (Fin.last m) w, ?_, (he w).symm.trans hw⟩
    ext i j
    simp [U]
  by_contra h
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨x, hx⟩ := Unicity.exists_algHom_ker_eq (k := k) J
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span k (Set.range (S.map x).col) := by
    by_contra! h1
    have h2 := finrank_range_le_card (R := k) (b := (S.map x).col)
    rw [Set.finrank, Submodule.eq_top_iff'.2 h1, finrank_top] at h2
    simp at h2
  have h1 := linearIndependent_finSnoc.2 ⟨hS x, hw⟩
  have h2 : Fin.snoc (S.map x).col w =
      ((U.updateCol (Fin.last m) (algebraMap k B ∘ w)).map x).col := by
    funext j i
    induction j using Fin.lastCases <;> simp [U]
  rw [h2, linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det, ← AlgHom.mapMatrix_apply,
    ← AlgHom.map_det, ← he] at h1
  exact h1.ne_zero (hx.ge (hle ⟨_, rfl⟩))

/-! ### Standard sections -/

/-- The bundles glued by `M` and `M'` are isomorphic, and the first standard vectors, as sections of
the second one, are the sections `S₀`, `S₁` of the first one. -/
def IsExtension (M M' : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A)
    (S₀ : Matrix (Fin (m + 1)) (Fin m) C.A₀) (S₁ : Matrix (Fin (m + 1)) (Fin m) C.A₁) : Prop :=
  ∃ (u₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₀) (u₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₁),
    u₀.det = 1 ∧ u₁.det = 1 ∧ u₀.submatrix id Fin.castSucc = S₀ ∧
      u₁.submatrix id Fin.castSucc = S₁ ∧ M * u₁.map C.i₁ = u₀.map C.i₀ * M'

namespace IsExtension

variable {τ : C.A} {w : Fin N → C.A} {M M' : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A}
  {S₀ : Matrix (Fin (m + 1)) (Fin m) C.A₀} {S₁ : Matrix (Fin (m + 1)) (Fin m) C.A₁}
  {x x' : Fin m × Fin N → k}

theorem isEquivalent (h : IsExtension M M' S₀ S₁) : IsEquivalent M M' := by
  obtain ⟨u₀, u₁, h₀, h₁, -, -, h⟩ := h
  exact ⟨.mk'' u₀ (h₀ ▸ isUnit_one), .mk'' u₁ (h₁ ▸ isUnit_one), h⟩

/-- **The standard sections determine the coordinates** of an extension. -/
theorem ext (hw : IsComplementBasis τ w) (h : IsExtension M (familyMatrix τ w x) S₀ S₁)
    (h' : IsExtension M (familyMatrix τ w x') S₀ S₁) : x = x' := by
  obtain ⟨u₀, u₁, h₀, h₁, hS₀, hS₁, h⟩ := h
  obtain ⟨v₀, v₁, h₀', h₁', hS₀', hS₁', h'⟩ := h'
  obtain ⟨a₀, ha₀⟩ := exists_eq_mul_extensionMatrix h₀ (hS₀'.trans hS₀.symm)
  obtain ⟨a₁, ha₁⟩ := exists_eq_mul_extensionMatrix h₁ (hS₁'.trans hS₁.symm)
  have hu : IsUnit (u₀.map C.i₀) :=
    IsUnit.map C.i₀.mapMatrix ((isUnit_iff_isUnit_det u₀).2 (h₀ ▸ isUnit_one))
  rw [ha₀, ha₁, h₀', h₁', Matrix.map_mul, Matrix.map_mul, map_extensionMatrix, map_extensionMatrix,
    ← Matrix.mul_assoc, h, familyMatrix, familyMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    extensionMatrix_mul, extensionMatrix_mul] at h'
  have h1 (i : Fin m) : C.i₁ (a₁ i) + ∑ l, x (i, l) • w l =
      ∑ l, x' (i, l) • w l + τ * C.i₀ (a₀ i) := by
    simpa [extensionMatrix] using congrFun₂ (hu.mul_left_cancel h') i.castSucc (Fin.last m)
  ext ⟨i, l⟩
  refine congrFun ((hw (∑ l, x (i, l) • w l)).unique (y₁ := fun l => x (i, l))
    (y₂ := fun l => x' (i, l)) ⟨0, 0, by simp⟩ ⟨a₀ i, -a₁ i, ?_⟩) l
  rw [map_neg]
  linear_combination h1 i

/-- The standard sections of an extension. -/
theorem mem_globalSections (h : IsExtension M (familyMatrix τ w x) S₀ S₁) (j : Fin m) :
    (S₀.col j, S₁.col j) ∈ globalSections M := by
  obtain ⟨u₀, u₁, -, -, rfl, rfl, h⟩ := h
  refine TwistedModuli.mem_globalSections.2 (funext fun i => ?_)
  refine Eq.trans ?_ (congrFun₂ h i j.castSucc).symm
  exact (congrFun₂ (submatrix_mul_extensionMatrix (u₀.map C.i₀) τ
    fun i => ∑ l, x (i, l) • w l) i j).symm

/-- An isomorphism with constant determinant makes the multiples of an extension extensions with
given standard sections. -/
theorem of_det_eq {r : k} (hr : r ≠ 0) {u₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₀}
    {u₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₁} (h₀ : u₀.det = algebraMap k _ r)
    (h₁ : u₁.det = algebraMap k _ r) (h : M * u₁.map C.i₁ = u₀.map C.i₀ * familyMatrix τ w x) :
    IsExtension M (familyMatrix τ w (r⁻¹ • x)) (u₀.submatrix id Fin.castSucc)
      (u₁.submatrix id Fin.castSucc) := by
  refine ⟨u₀ * extensionMatrix (algebraMap k _ r⁻¹) 0, u₁ * extensionMatrix (algebraMap k _ r⁻¹) 0,
    ?_, ?_, submatrix_mul_extensionMatrix .., submatrix_mul_extensionMatrix .., ?_⟩
  · rw [det_mul, det_extensionMatrix, h₀, ← map_mul, mul_inv_cancel₀ hr, map_one]
  · rw [det_mul, det_extensionMatrix, h₁, ← map_mul, mul_inv_cancel₀ hr, map_one]
  · rw [Matrix.map_mul, Matrix.map_mul, map_extensionMatrix, map_extensionMatrix,
      ← Matrix.mul_assoc, h, familyMatrix, familyMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
      extensionMatrix_mul, extensionMatrix_mul, AlgHom.commutes, AlgHom.commutes, mul_comm]
    congr 2
    ext i
    simp [Finset.smul_sum, mul_smul]

/-- Multiples of the standard sections belong to multiples of the extension. -/
theorem smul (h : IsExtension M (familyMatrix τ w x) S₀ S₁) {r : k} (hr : r ≠ 0) :
    IsExtension M (familyMatrix τ w ((r ^ (m + 1))⁻¹ • x)) (r • S₀) (r • S₁) := by
  obtain ⟨u₀, u₁, h₀, h₁, rfl, rfl, h⟩ := h
  refine of_det_eq (u₀ := r • u₀) (u₁ := r • u₁) (pow_ne_zero _ hr) ?_ ?_ ?_
  · rw [← algebraMap_smul C.A₀, det_smul, h₀, mul_one, Fintype.card_fin, map_pow]
  · rw [← algebraMap_smul C.A₁, det_smul, h₁, mul_one, Fintype.card_fin, map_pow]
  · rw [Matrix.map_smul _ r (map_smul C.i₁ r), Matrix.map_smul _ r (map_smul C.i₀ r),
      Matrix.mul_smul, Matrix.smul_mul, h]

end IsExtension

/-! ### Independent sections with parameters -/

section Parameters

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The functions at a value of the parameters. -/
def evalParameter (A : Type*) [CommRing A] [Algebra k A] (y : R →ₐ[k] k) : R ⊗[k] A →ₐ[k] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId k A).comp y) (AlgHom.id k A) fun _ _ => Commute.all _ _

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem evalParameter_lTensor (i : A →ₐ[k] B) (y : R →ₐ[k] k) (a : R ⊗[k] A) :
    evalParameter B y (lTensor (S := k) R i a) = i (evalParameter A y a) := by
  have : (evalParameter B y).comp (lTensor R i) = i.comp (evalParameter A y) := by
    ext <;> simp [evalParameter]
  exact congrArg (· a) this

theorem map_evalParameter {n : ℕ} (E : Matrix (Fin n) (Fin h) A) (S : Matrix (Fin h) (Fin m) R)
    (y : R →ₐ[k] k) :
    (E.map (includeRight : A →ₐ[k] R ⊗[k] A) *
      S.map (includeLeft : R →ₐ[k] R ⊗[k] A)).map (evalParameter A y) =
        E * (S.map y).map (algebraMap k A) := by
  rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map]
  congr 1 <;> ext i j <;> simp [evalParameter, Algebra.ofId_apply]

theorem exists_det_eq_one_tensor [IsAlgClosed k] [Algebra.FiniteType k R] [Algebra.FiniteType k A]
    {E : Matrix (Fin (m + 1)) (Fin h) A} {S : Matrix (Fin h) (Fin m) R}
    (hS : ∀ (y : R →ₐ[k] k) (x : A →ₐ[k] k), LinearIndependent k (E.map x * S.map y).col) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] A), U.submatrix id Fin.castSucc =
      E.map (includeRight : A →ₐ[k] R ⊗[k] A) * S.map (includeLeft : R →ₐ[k] R ⊗[k] A) ∧
        U.det = 1 := by
  have : Algebra.FiniteType k (R ⊗[k] A) := .trans (S := R) inferInstance inferInstance
  refine exists_det_eq_one_of_forall (k := k) fun z => ?_
  rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map]
  exact hS (z.comp includeLeft) (z.comp includeRight)

theorem exists_eq_sum_tmul {τ : C.A} {w : Fin N → C.A} (hw : IsComplementBasis τ w)
    (a : R ⊗[k] C.A) : ∃ (x : Fin N → R) (a₀ : R ⊗[k] C.A₀) (a₁ : R ⊗[k] C.A₁),
      a = ∑ l, x l ⊗ₜ w l + lTensor (S := k) R C.i₁ a₁ + 1 ⊗ₜ τ * lTensor (S := k) R C.i₀ a₀ := by
  induction a with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨x, a₀, a₁, rfl⟩ := ha
    obtain ⟨y, b₀, b₁, rfl⟩ := hb
    refine ⟨x + y, a₀ + b₀, a₁ + b₁, ?_⟩
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, map_add, mul_add]
    abel
  | tmul r a =>
    obtain ⟨x, ⟨a₀, a₁, hx⟩, -⟩ := hw a
    refine ⟨fun l => x l • r, r ⊗ₜ a₀, r ⊗ₜ a₁, ?_⟩
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, ← TensorProduct.tmul_add]
    rw [← hx]

/-- **The extension with given independent standard sections** depends algebraically on them. -/
theorem exists_forall_isExtension [IsAlgClosed k] [Algebra.FiniteType k R] {w : Fin N → C.A}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A} (hw : IsComplementBasis M.det w)
    {B₀ : Matrix (Fin (m + 1)) (Fin h) C.A₀} {B₁ : Matrix (Fin (m + 1)) (Fin h) C.A₁}
    (hB : B₀.map C.i₀ = M * B₁.map C.i₁) {S : Matrix (Fin h) (Fin m) R}
    (hS : ∀ y : R →ₐ[k] k, IsIndependent B₀ B₁ (S.map y)) :
    ∃ x : Fin m × Fin N → R, ∀ y : R →ₐ[k] k, IsExtension M (familyMatrix M.det w (y ∘ x))
      (B₀ * (S.map y).map (algebraMap k _)) (B₁ * (S.map y).map (algebraMap k _)) := by
  have := C.finiteType₀
  have := C.finiteType₁
  obtain ⟨U₀, hB₀, hU₀⟩ := exists_det_eq_one_tensor fun y x => (hS y).1 x
  obtain ⟨U₁, hB₁, hU₁⟩ := exists_det_eq_one_tensor fun y x => (hS y).2 x
  let V := M.map (includeRight : C.A →ₐ[k] R ⊗[k] C.A) * U₁.map (lTensor (S := k) R C.i₁)
  have hV : V.det = 1 ⊗ₜ M.det := by
    rw [det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
      ← AlgHom.map_det, hU₁, map_one, mul_one]
    rfl
  have hr {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (i : A →ₐ[k] B)
      (E : Matrix (Fin (m + 1)) (Fin h) A) : (E.map (includeRight : A →ₐ[k] R ⊗[k] A) *
        S.map (includeLeft : R →ₐ[k] R ⊗[k] A)).map (lTensor (S := k) R i) =
          (E.map i).map (includeRight : B →ₐ[k] R ⊗[k] B) *
            S.map (includeLeft : R →ₐ[k] R ⊗[k] B) := by
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map]
    congr 1
    ext i j
    simp
  obtain ⟨c, hc⟩ := exists_eq_mul_extensionMatrix (U := U₀.map (lTensor (S := k) R C.i₀)) (V := V)
    (by rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hU₀, map_one]) (by
      change M.map _ * (U₁.submatrix id Fin.castSucc).map (lTensor (S := k) R C.i₁) =
        (U₀.submatrix id Fin.castSucc).map (lTensor (S := k) R C.i₀)
      rw [hB₀, hB₁, hr, hr, hB, Matrix.map_mul, Matrix.mul_assoc])
  choose x a₀ a₁ hx using fun i => exists_eq_sum_tmul hw (c i)
  refine ⟨fun p => x p.1 p.2, fun y =>
    ⟨U₀.map (evalParameter C.A₀ y) * extensionMatrix 1 (evalParameter C.A₀ y ∘ a₀),
      U₁.map (evalParameter C.A₁ y) * extensionMatrix 1 (-(evalParameter C.A₁ y ∘ a₁)),
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [det_mul, det_extensionMatrix, mul_one, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hU₀,
      map_one]
  · rw [det_mul, det_extensionMatrix, mul_one, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hU₁,
      map_one]
  · rw [submatrix_mul_extensionMatrix, submatrix_map, hB₀, map_evalParameter]
  · rw [submatrix_mul_extensionMatrix, submatrix_map, hB₁, map_evalParameter]
  · have hy {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (i : A →ₐ[k] B)
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] A)) :
        (U.map (lTensor (S := k) R i)).map (evalParameter B y) =
          (U.map (evalParameter A y)).map i :=
      Matrix.ext fun _ _ => evalParameter_lTensor i y _
    have hM : (M.map (includeRight : C.A →ₐ[k] R ⊗[k] C.A)).map (evalParameter C.A y) = M := by
      ext i j
      simp [evalParameter]
    have h1 := congrArg (fun U => U.map (evalParameter C.A y)) hc
    dsimp only [V] at h1
    rw [Matrix.map_mul, Matrix.map_mul, map_extensionMatrix, hM, hy, hy, hV] at h1
    rw [Matrix.map_mul, Matrix.map_mul, map_extensionMatrix, map_extensionMatrix,
      ← Matrix.mul_assoc, h1, familyMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
      extensionMatrix_mul, extensionMatrix_mul]
    congr 2
    · simp [evalParameter]
    · ext i
      have h2 := congrArg (evalParameter C.A y) (hx i)
      simp only [map_add, map_mul, evalParameter_lTensor, map_sum] at h2
      simp only [map_one, one_smul, Pi.add_apply, Pi.neg_apply, Function.comp_apply, map_neg, h2,
        Pi.smul_apply, smul_eq_mul]
      simp only [evalParameter, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
        Algebra.ofId_apply, ← Algebra.smul_def, map_one, one_mul, AlgHom.id_apply]
      ring

end Parameters

end TwistedModuli
