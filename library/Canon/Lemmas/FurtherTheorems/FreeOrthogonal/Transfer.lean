import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.Lemmas.FurtherTheorems.FreeOrthogonal.Cast
import Canon.Lemmas.QuantumGroup.CompactMatrix.Coefficient
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepFrames
import Canon.Lemmas.QuantumGroup.Haar.Irreducible
import Canon.QuantumGroup.Woronowicz
import Mathlib.RingTheory.Flat.Basic

/-!
# Isomorphic compact quantum groups are monoidally equivalent

The entries of a finite-dimensional unitary corepresentation lie in the algebra of matrix
coefficients, so a map of these algebras which respects the comultiplications carries
corepresentations to corepresentations.  This functor is the identity on the matrices of the
intertwiners, and it is an equivalence when the map is bijective.

## Main definitions

* `FurtherTheorems.CompactQuantumGroup.CoefficientMap Δ Δ'`: the maps of coefficient algebras.

## Main results

* `FurtherTheorems.CompactQuantumGroup.IsIsomorphic.isMonoidallyEquivalent`
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix TensorCat CompactMatrixQuantumGroup CStarMinTensor
open scoped TensorProduct

universe u v

namespace FurtherTheorems.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {B : Type v} [CStarAlgebra B]

/-- The `*`-algebra of matrix coefficients. -/
abbrev coefficients (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : StarSubalgebra ℂ A :=
  StarAlgebra.adjoin ℂ (matrixCoefficients Δ : Set A)

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {Δ' : B →⋆ₐ[ℂ] CStarMinTensor B B}

/-- The entries of a corepresentation are matrix coefficients. -/
theorem FdCorep.mat_mem_matrixCoefficients (V : FdCorep Δ) (i j : Fin V.dim) :
    V.mat i j ∈ matrixCoefficients Δ := by
  refine Submodule.span_mono ?_ (QuantumHaar.mem_irredSpan V.isUnitaryCorepMatrix.comul_apply
    V.isUnitaryCorepMatrix.mem_unitary i j)
  rintro _ ⟨m, v, hv, hvu, hi, i, j, rfl⟩
  exact ⟨m, v, ⟨hvu, hv⟩, ⟨Fin.pos_iff_nonempty.2 hi.nonempty, fun T hT => hi.eq_smul_one T hT⟩,
    i, j, rfl⟩

/-- The matrix of a corepresentation, with entries in the algebra of matrix coefficients. -/
def FdCorep.coeffMat (V : FdCorep Δ) : Matrix (Fin V.dim) (Fin V.dim) (coefficients Δ) :=
  Matrix.of fun i j => ⟨V.mat i j, StarAlgebra.subset_adjoin ℂ _ (V.mat_mem_matrixCoefficients i j)⟩

/-- The matrix in the algebra of matrix coefficients is unitary. -/
theorem FdCorep.coeffMat_unitary (V : FdCorep Δ) :
    V.coeffMatᴴ * V.coeffMat = 1 ∧ V.coeffMat * V.coeffMatᴴ = 1 :=
  ⟨Matrix.ext fun i j => Subtype.val_injective (by
      simpa [FdCorep.coeffMat, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
        congrFun (congrFun (Unitary.mem_iff.1 V.isUnitaryCorepMatrix.mem_unitary).1 i) j),
    Matrix.ext fun i j => Subtype.val_injective (by
      simpa [FdCorep.coeffMat, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
        congrFun (congrFun (Unitary.mem_iff.1 V.isUnitaryCorepMatrix.mem_unitary).2 i) j)⟩

variable (Δ Δ') in
/-- A map of algebras of matrix coefficients which respects the comultiplications. -/
structure CoefficientMap where
  /-- The map of algebras. -/
  toHom : coefficients Δ →⋆ₐ[ℂ] coefficients Δ'
  comul_toHom : ∀ (a : coefficients Δ) (k : ℕ) (b c : Fin k → coefficients Δ),
    Δ a = ∑ i, tmul (b i : A) (c i : A) →
      Δ' (toHom a) = ∑ i, tmul (toHom (b i) : B) (toHom (c i) : B)

namespace CoefficientMap

variable (φ : CoefficientMap Δ Δ')

/-- The map, with values in the C*-algebra. -/
def toAlgebra : coefficients Δ →⋆ₐ[ℂ] B := (coefficients Δ').subtype.comp φ.toHom

/-- The image of a corepresentation. -/
def mapCorep (V : FdCorep Δ) : FdCorep Δ' where
  dim := V.dim
  mat := V.coeffMat.map φ.toAlgebra
  isUnitaryCorepMatrix :=
    { mem_unitary := by
        obtain ⟨h₁, h₂⟩ := V.coeffMat_unitary
        rw [Unitary.mem_iff, star_eq_conjTranspose,
          ← conjTranspose_map _ fun a => map_star φ.toAlgebra a, ← Matrix.map_mul,
          ← Matrix.map_mul, h₁, h₂]
        simp
      comul_apply := fun i j => φ.comul_toHom _ _ _ _ (V.isUnitaryCorepMatrix.comul_apply i j) }

/-- Intertwiners stay intertwiners. -/
theorem mem_intertwiners_mapCorep {V W : FdCorep Δ} {T : Matrix (Fin W.dim) (Fin V.dim) ℂ}
    (hT : T ∈ FreeOrth.intertwiners V.mat W.mat) :
    T ∈ FreeOrth.intertwiners (φ.mapCorep V).mat (φ.mapCorep W).mat := by
  have h : FreeOrth.scalarMat (coefficients Δ) T * V.coeffMat =
      W.coeffMat * FreeOrth.scalarMat (coefficients Δ) T :=
    Matrix.ext fun i j => Subtype.val_injective (by
      simpa [FdCorep.coeffMat, Matrix.mul_apply, FreeOrth.scalarMat] using
        congrFun (congrFun hT i) j)
  have h' := congrArg (fun M => M.map φ.toAlgebra) h
  simp only [Matrix.map_mul] at h'
  rwa [FreeOrth.map_scalarMat] at h'

/-- The functor of a map of algebras of matrix coefficients. -/
def functor : FdCorep Δ ⥤ FdCorep Δ' where
  obj := φ.mapCorep
  map f := ⟨f.1, φ.mem_intertwiners_mapCorep f.2⟩

/-- The functor is monoidal: both sides of each comparison have the same matrix. -/
instance : φ.functor.Monoidal :=
  (FdCorep.coreMonoidalOfCast φ.functor (FdCorep.castIso rfl (by
      ext i j
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      exact ((one_apply_eq i).trans ((map_one φ.toAlgebra).symm.trans
        (congrArg φ.toAlgebra (Subtype.ext (one_apply_eq i).symm))))))
    (fun V W => FdCorep.castIso rfl (by
      ext p q
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
      refine (finKron_apply _ _ _ _ _ _).trans ((map_mul φ.toAlgebra (V.coeffMat i j)
        (W.coeffMat k l)).symm.trans ?_)
      exact congrArg φ.toAlgebra (Subtype.ext (finKron_apply V.mat W.mat i k j l).symm)))
    ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => Subtype.ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl))
    (fun _ _ => Subtype.ext (castMat_mul_eq_mul_castMat rfl rfl _ _ rfl))
    (fun X Y Z => ⟨mul_assoc X.dim Y.dim Z.dim, rfl⟩) (fun X => ⟨one_mul X.dim, rfl⟩)
    (fun X => ⟨mul_one X.dim, rfl⟩)).toMonoidal

instance : φ.functor.Additive := ⟨rfl⟩

instance : φ.functor.Linear ℂ := ⟨fun _ _ => rfl⟩

/-- The functor is unitary. -/
theorem isUnitaryMonoidalFunctor_functor : IsUnitaryMonoidalFunctor φ.functor :=
  ⟨fun _ _ _ => rfl, fun _ _ => Subtype.ext (conjTranspose_castMat rfl),
    Subtype.ext (conjTranspose_castMat rfl)⟩

/-- The functor of a bijective map is an equivalence. -/
theorem functor_isEquivalence (ψ : CoefficientMap Δ' Δ) (hl : ∀ a, ψ.toHom (φ.toHom a) = a)
    (hr : ∀ a, φ.toHom (ψ.toHom a) = a) : φ.functor.IsEquivalence where
  faithful := ⟨fun {V W} _ _ h =>
    Subtype.ext (congrArg (fun t : φ.mapCorep V ⟶ φ.mapCorep W => t.1) h)⟩
  full := ⟨fun {V W} g => by
    have e : ∀ X : FdCorep Δ, (ψ.mapCorep (φ.mapCorep X)).mat = X.mat := fun X =>
      Matrix.ext fun i j => congrArg Subtype.val (hl (X.coeffMat i j))
    have hg := ψ.mem_intertwiners_mapCorep (V := φ.mapCorep V) (W := φ.mapCorep W) g.2
    rw [e, e] at hg
    exact ⟨⟨g.1, hg⟩, rfl⟩⟩
  essSurj := ⟨fun W => ⟨ψ.mapCorep W, ⟨FdCorep.castIso rfl (Matrix.ext fun i j =>
    congrArg Subtype.val (hr (W.coeffMat i j)))⟩⟩⟩

end CoefficientMap

/-- The algebraic tensor square of a `*`-subalgebra `S` of `A` inside `A ⊗ A`. -/
def tensorInclusion (S : StarSubalgebra ℂ A) : S ⊗[ℂ] S →ₐ[ℂ] CStarMinTensor A A :=
  (ofAlgTensor A A).toAlgHom.comp
    (Algebra.TensorProduct.map S.subtype.toAlgHom S.subtype.toAlgHom)

/-- The value of the inclusion on an elementary tensor. -/
theorem tensorInclusion_tmul {S : StarSubalgebra ℂ A} (x y : S) :
    tensorInclusion S (x ⊗ₜ y) = tmul (x : A) (y : A) := rfl

/-- The inclusion is injective. -/
theorem tensorInclusion_injective (S : StarSubalgebra ℂ A) :
    Function.Injective (tensorInclusion S) :=
  ofAlgTensor_injective.comp
    (TensorProduct.map_injective_of_flat_flat S.subtype.toAlgHom.toLinearMap
      S.subtype.toAlgHom.toLinearMap Subtype.val_injective Subtype.val_injective)

/-- The inclusion respects the involutions. -/
theorem tensorInclusion_star {S : StarSubalgebra ℂ A} (z : S ⊗[ℂ] S) :
    tensorInclusion S (star z) = star (tensorInclusion S z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.star_tmul, tensorInclusion_tmul, tensorInclusion_tmul, star_tmul]
    rfl
  | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]

/-- The comultiplication maps the matrix coefficients into their algebraic tensor square. -/
theorem exists_tensorInclusion_eq (a : coefficients Δ) :
    ∃ z, tensorInclusion (coefficients Δ) z = Δ a := by
  obtain ⟨a, ha⟩ := a
  change ∃ z, tensorInclusion (coefficients Δ) z = Δ a
  induction ha using StarAlgebra.adjoin_induction with
  | mem x hx =>
    change x ∈ Submodule.comap Δ.toAlgHom.toLinearMap
      (LinearMap.range (tensorInclusion (coefficients Δ)).toLinearMap)
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨m, v, hv, -, i, j, rfl⟩
    let V : FdCorep Δ := ⟨m, v, hv⟩
    exact ⟨∑ k, V.coeffMat i k ⊗ₜ V.coeffMat k j, by
      simpa [tensorInclusion_tmul, V, FdCorep.coeffMat] using (hv.comul_apply i j).symm⟩
  | algebraMap r =>
    exact ⟨algebraMap ℂ _ r, (AlgHom.commutes _ r).trans (AlgHomClass.commutes Δ r).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨z + w, by rw [map_add, map_add, hz, hw]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨z * w, by rw [map_mul, map_mul, hz, hw]⟩
  | star x _ hx =>
    obtain ⟨z, hz⟩ := hx
    exact ⟨star z, by rw [tensorInclusion_star, map_star, hz]⟩

/-- The inverse of an isomorphism of coefficient algebras respects the comultiplications. -/
theorem comul_symm {φ : coefficients Δ ≃⋆ₐ[ℂ] coefficients Δ'}
    (hφ : ∀ (a : coefficients Δ) (k : ℕ) (b c : Fin k → coefficients Δ),
      Δ a = ∑ i, tmul (b i : A) (c i : A) → Δ' (φ a) = ∑ i, tmul (φ (b i) : B) (φ (c i) : B))
    (a : coefficients Δ') (k : ℕ) (b c : Fin k → coefficients Δ')
    (hab : Δ' a = ∑ i, tmul (b i : B) (c i : B)) :
    Δ (φ.symm a) = ∑ i, tmul (φ.symm (b i) : A) (φ.symm (c i) : A) := by
  obtain ⟨z, hz⟩ := exists_tensorInclusion_eq (φ.symm a)
  obtain ⟨l, p, q, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  simp only [map_sum, tensorInclusion_tmul] at hz
  have h' := hφ _ l p q hz.symm
  rw [φ.apply_symm_apply, hab] at h'
  have hx : (∑ i, b i ⊗ₜ[ℂ] c i) = ∑ i, φ (p i) ⊗ₜ[ℂ] φ (q i) :=
    tensorInclusion_injective _ (by simpa only [map_sum, tensorInclusion_tmul] using h')
  let ψ := φ.symm.toStarAlgHom.toAlgHom
  have hy := congrArg (fun z => tensorInclusion _ (Algebra.TensorProduct.map ψ ψ z)) hx
  simp only [map_sum, Algebra.TensorProduct.map_tmul, tensorInclusion_tmul] at hy
  rw [← hz]
  simpa [ψ] using hy.symm

/-- **Isomorphic compact quantum groups are monoidally equivalent.** -/
theorem IsIsomorphic.isMonoidallyEquivalent (h : IsIsomorphic Δ Δ') :
    IsMonoidallyEquivalent Δ Δ' := by
  obtain ⟨e, he⟩ := h
  let φ : CoefficientMap Δ Δ' := ⟨e.toStarAlgHom, he⟩
  exact ⟨φ.functor, inferInstance, inferInstance, inferInstance,
    φ.functor_isEquivalence ⟨e.symm.toStarAlgHom, comul_symm he⟩ e.symm_apply_apply
      e.apply_symm_apply, φ.isUnitaryMonoidalFunctor_functor⟩

section Matrix

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{v} m}

variable (G) in
/-- The matrix coefficients of a compact matrix quantum group generate the `*`-algebra of the
entries of its fundamental matrix. -/
theorem coefficients_comul : coefficients G.comul = G.coefficientAlgebra := by
  refine le_antisymm (StarAlgebra.adjoin_le ?_) (StarAlgebra.adjoin_le ?_)
  · refine (Submodule.span_le (p := G.coefficientAlgebra.toSubalgebra.toSubmodule)).2 ?_
    rintro _ ⟨k, v, hv, -, i, j, rfl⟩
    exact mem_coefficientAlgebra_of_isCorepMat (.of_comul hv.mem_unitary hv.comul_apply) i j
  · rintro _ ⟨p, rfl⟩
    exact StarAlgebra.subset_adjoin ℂ _
      (FdCorep.mat_mem_matrixCoefficients ⟨n, G.fund, G.fund_mem_unitary, G.comul_fund⟩ p.1 p.2)

/-- Isomorphic compact matrix quantum groups have isomorphic comultiplications. -/
theorem IsIsomorphic.of_matrix (h : CompactMatrixQuantumGroup.IsIsomorphic G H) :
    IsIsomorphic G.comul H.comul := by
  have hG := coefficients_comul G
  have hH := coefficients_comul H
  rw [coefficients] at hG hH
  rw [IsIsomorphic, hG, hH]
  exact h

end Matrix

end FurtherTheorems.CompactQuantumGroup
