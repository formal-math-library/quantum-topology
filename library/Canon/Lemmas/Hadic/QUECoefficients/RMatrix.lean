/-
The coefficients of the universal R-matrix of a quasitriangular QUE algebra.
-/
import Canon.Hadic.QUEAlgebraPair
import Canon.Lemmas.Hadic.QUECoefficients

/-!
# Quasitriangular QUE algebras in coefficients

Let a `QUEAlgebra` consist of the coefficients of the structure maps of a topological Hopf algebra
`A`.  An element `R` of the completed tensor square of `A` is a series with coefficients in
`U(g) ⊗ U(g)`.

* `QUEAlgebra.IsCoefficients.isQuasitriangular_iff`: `R` is a universal R-matrix of `A` with
  `R ≡ 1` modulo `h` exactly when its coefficients make the `QUEAlgebra` quasitriangular.
* `QUEAlgebra.IsCoefficients.isQuasitriangularQUEAlgebra_iff`: the same for a QUE algebra `A` over a
  field.
-/

open PowerSeries FormalHom FormalHom.Series Hadic
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul seriesProd)

namespace QUEAlgebra.IsCoefficients

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {A : Type*} [Ring A]
  [Algebra k⟦X⟧ A] {Q : QUEAlgebra k g} {e : Coordinates k (UniversalEnvelopingAlgebra k g) A}
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The unit of the completed tensor square. -/
theorem unit_tensor (h : Q.IsCoefficients e Δ ε S) :
    tensorEquiv e e (ofHom (seriesComp (seriesTensor Q.unit Q.unit)
      (seriesConst (TensorProduct.lid k k).symm.toLinearMap)) (oneSeries k)) = 1 := by
  rw [ofHom_seriesComp, ofHom_lid_symm, ofHom_seriesTensor_tmul, tensorEquiv_tmul, ← h.unit,
    tmul_one_one]

/-- The product of the completed tensor square. -/
theorem mul_tensor (h : Q.IsCoefficients e Δ ε S)
    (s t : Series (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    tensorEquiv e e s * tensorEquiv e e t =
      tensorEquiv e e (ofHom (seriesPairMul Q.mul Q.mul) (FormalHom.Series.tmul k s t)) :=
  tensorEquiv_mul e e h.mul h.mul s t

/-- The first inclusion in the completed tensor square. -/
theorem inl_apply (h : Q.IsCoefficients e Δ ε S) (x : Series (UniversalEnvelopingAlgebra k g)) :
    inl k A A (e x) = tensorEquiv e e (ofHom (seriesComp (seriesTensor (seriesConst LinearMap.id)
      Q.unit) (seriesConst (TensorProduct.rid k _).symm.toLinearMap)) x) := by
  rw [ofHom_seriesComp, ofHom_rid_symm, ofHom_seriesTensor_tmul, tensorEquiv_tmul, ← h.unit,
    ofHom_seriesConst_id]
  rfl

/-- The second inclusion in the completed tensor square. -/
theorem inr_apply (h : Q.IsCoefficients e Δ ε S) (x : Series (UniversalEnvelopingAlgebra k g)) :
    inr k A A (e x) = tensorEquiv e e (ofHom (seriesComp (seriesTensor Q.unit
      (seriesConst LinearMap.id)) (seriesConst (TensorProduct.lid k _).symm.toLinearMap)) x) := by
  rw [ofHom_seriesComp, ofHom_lid_symm, ofHom_seriesTensor_tmul, tensorEquiv_tmul, ← h.unit,
    ofHom_seriesConst_id]
  rfl

variable (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)

/-- An element of the completed tensor square is invertible if its coefficients are those of an
invertible one. -/
theorem isUnit_iff (h : Q.IsCoefficients e Δ ε S) :
    IsUnit (tensorEquiv e e (Series.mk R)) ↔ ∃ R',
      seriesProd (seriesPairMul Q.mul Q.mul) (ofSeq R) (ofSeq R') =
          seriesComp (seriesTensor Q.unit Q.unit)
            (seriesConst (TensorProduct.lid k k).symm.toLinearMap) ∧
        seriesProd (seriesPairMul Q.mul Q.mul) (ofSeq R') (ofSeq R) =
          seriesComp (seriesTensor Q.unit Q.unit)
            (seriesConst (TensorProduct.lid k k).symm.toLinearMap) := by
  simp only [eq_iff_ofHom_oneSeries, ofHom_seriesProd, ofHom_ofSeq,
    ← (tensorEquiv e e).injective.eq_iff, ← h.mul_tensor, h.unit_tensor]
  rw [isUnit_iff_exists]
  exact ⟨fun ⟨b, h₁, h₂⟩ => ⟨((tensorEquiv e e).symm b).coeff, by
    rwa [mk_coeff, LinearEquiv.apply_symm_apply], by
    rwa [mk_coeff, LinearEquiv.apply_symm_apply]⟩, fun ⟨R', h₁, h₂⟩ => ⟨_, h₁, h₂⟩⟩

/-- The equation `R Δ(x) = Δᵒᵖ(x) R`, in coefficients. -/
theorem mul_comul_iff (h : Q.IsCoefficients e Δ ε S) :
    (∀ a : A, tensorEquiv e e (Series.mk R) * Δ a =
        completedTensorComm k A A (Δ a) * tensorEquiv e e (Series.mk R)) ↔
      seriesComp (seriesPairMul Q.mul Q.mul) (seriesComp (seriesTensor (ofSeq R) Q.comul)
          (seriesConst (TensorProduct.lid k _).symm.toLinearMap)) =
        seriesComp (seriesPairMul Q.mul Q.mul) (seriesComp (seriesTensor
            (seriesComp (seriesConst (TensorProduct.comm k _ _).toLinearMap) Q.comul) (ofSeq R))
          (seriesConst (TensorProduct.rid k _).symm.toLinearMap)) := by
  rw [← ofHom_injective.eq_iff, LinearMap.ext_iff, e.surjective.forall]
  refine forall_congr' fun x => ?_
  rw [ofHom_seriesComp, ofHom_seriesComp, ofHom_lid_symm, ofHom_seriesTensor_tmul, ofHom_ofSeq,
    ofHom_seriesComp, ofHom_seriesComp, ofHom_rid_symm, ofHom_seriesTensor_tmul, ofHom_ofSeq,
    ← (tensorEquiv e e).injective.eq_iff, ← h.mul_tensor, ← h.mul_tensor, ofHom_seriesComp,
    ← completedTensorComm_tensorEquiv, ← h.comul]

/-- The equation `(Δ ⊗ id) R = R₁₃ R₂₃`, in coefficients. -/
theorem comul_fst_iff (h : Q.IsCoefficients e Δ ε S) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (tensorEquiv e e (Series.mk R)) =
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (tensorEquiv e e (Series.mk R)) *
          completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (tensorEquiv e e (Series.mk R)) ↔
      seriesComp (seriesTensor Q.comul (seriesConst LinearMap.id)) (ofSeq R) =
        seriesProd (seriesPairMul (seriesPairMul Q.mul Q.mul) Q.mul)
          (seriesComp (seriesTensor (seriesComp (seriesTensor (seriesConst LinearMap.id) Q.unit)
            (seriesConst (TensorProduct.rid k _).symm.toLinearMap)) (seriesConst LinearMap.id))
              (ofSeq R))
          (seriesComp (seriesTensor (seriesComp (seriesTensor Q.unit (seriesConst LinearMap.id))
            (seriesConst (TensorProduct.lid k _).symm.toLinearMap)) (seriesConst LinearMap.id))
              (ofSeq R)) := by
  have hid := id_apply_coordinates e
  refine (completedTensorMap_eq_mul_iff e e (tensorEquiv e e) e h.mul_tensor h.mul h.comul
    h.inl_apply h.inr_apply hid hid hid (Series.mk R)).trans ?_
  rw [eq_iff_ofHom_oneSeries, ofHom_seriesProd, ofHom_seriesComp, ofHom_seriesComp,
    ofHom_seriesComp, ofHom_ofSeq]

/-- The equation `(id ⊗ Δ) R = R₁₃ R₁₂`, in coefficients. -/
theorem comul_snd_iff (h : Q.IsCoefficients e Δ ε S) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (tensorEquiv e e (Series.mk R)) =
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (tensorEquiv e e (Series.mk R)) *
          completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (tensorEquiv e e (Series.mk R)) ↔
      seriesComp (seriesTensor (seriesConst LinearMap.id) Q.comul) (ofSeq R) =
        seriesProd (seriesPairMul Q.mul (seriesPairMul Q.mul Q.mul))
          (seriesComp (seriesTensor (seriesConst LinearMap.id)
            (seriesComp (seriesTensor Q.unit (seriesConst LinearMap.id))
              (seriesConst (TensorProduct.lid k _).symm.toLinearMap))) (ofSeq R))
          (seriesComp (seriesTensor (seriesConst LinearMap.id)
            (seriesComp (seriesTensor (seriesConst LinearMap.id) Q.unit)
              (seriesConst (TensorProduct.rid k _).symm.toLinearMap))) (ofSeq R)) := by
  have hid := id_apply_coordinates e
  refine (completedTensorMap_eq_mul_iff e e e (tensorEquiv e e) h.mul h.mul_tensor hid hid hid
    h.comul h.inr_apply h.inl_apply (Series.mk R)).trans ?_
  rw [eq_iff_ofHom_oneSeries, ofHom_seriesProd, ofHom_seriesComp, ofHom_seriesComp,
    ofHom_seriesComp, ofHom_ofSeq]

/-- An element of the completed tensor square is `1` modulo `h` if its constant term is `1`. -/
theorem exists_eq_one_add_iff (h : Q.IsCoefficients e Δ ε S) :
    (∃ c : completedTensor k A A, tensorEquiv e e (Series.mk R) = 1 + (X : k⟦X⟧) • c) ↔
      R 0 = 1 := by
  have h₁ := exists_eq_add_X_smul_iff (tensorEquiv e e) (Series.mk R)
    (ofHom (seriesComp (seriesTensor Q.unit Q.unit)
      (seriesConst (TensorProduct.lid k k).symm.toLinearMap)) (oneSeries k))
  rw [h.unit_tensor, ofHom_mk_single, coeff_mk] at h₁
  refine h₁.trans (Eq.congr_right ?_)
  simp [seriesComp, seriesTensor, seriesConst, Q.unit_zero, Algebra.TensorProduct.one_def]

/-- **Universal R-matrices in coefficients.**  Let the QUE algebra `Q` consist of the coefficients
of the structure maps of a topological Hopf algebra `A`, and let `R` be the element of the completed
tensor square of `A` with given coefficients in `U(g) ⊗ U(g)`.  The coefficients make `Q` a
quasitriangular QUE algebra exactly when `R` is a universal R-matrix of `A` and `R ≡ 1` modulo
`h`. -/
theorem isQuasitriangular_iff (h : Q.IsCoefficients e Δ ε S) :
    Q.IsQuasitriangular R ↔ IsUniversalRMatrix k Δ (tensorEquiv e e (Series.mk R)) ∧
      ∃ c : completedTensor k A A, tensorEquiv e e (Series.mk R) = 1 + (X : k⟦X⟧) • c :=
  ⟨fun H => ⟨⟨(h.isUnit_iff R).2 H.exists_inverse, (h.mul_comul_iff R).2 H.mul_comul,
    (h.comul_fst_iff R).2 H.comul_fst, (h.comul_snd_iff R).2 H.comul_snd⟩,
      (h.exists_eq_one_add_iff R).2 H.apply_zero⟩,
    fun H => ⟨(h.isUnit_iff R).1 H.1.isUnit, (h.mul_comul_iff R).1 H.1.mul_comul,
      (h.comul_fst_iff R).1 H.1.comul_fst, (h.comul_snd_iff R).1 H.1.comul_snd,
      (h.exists_eq_one_add_iff R).1 H.2⟩⟩

end QUEAlgebra.IsCoefficients

/-- **Quasitriangular QUE algebras in coefficients.**  Let the `QUEAlgebra` `Q` consist of the
coefficients of the structure maps of a QUE algebra `A` over a field, and let `R` be the element of
the completed tensor square of `A` with given coefficients in `U(g) ⊗ U(g)`.  The coefficients make
`Q` quasitriangular exactly when `(A, R)` is a quasitriangular QUE algebra. -/
theorem QUEAlgebra.IsCoefficients.isQuasitriangularQUEAlgebra_iff {k : Type*} [Field k] {g : Type*}
    [LieRing g] [LieAlgebra k g] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Q : QUEAlgebra k g}
    {e : Coordinates k (UniversalEnvelopingAlgebra k g) A} {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} (h : Q.IsCoefficients e Δ ε S)
    (hA : IsQUEAlgebra k Δ ε S)
    (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    Q.IsQuasitriangular R ↔
      IsQuasitriangularQUEAlgebra k Δ ε S (tensorEquiv e e (Series.mk R)) :=
  (h.isQuasitriangular_iff R).trans
    ⟨fun H => ⟨hA, H.1, H.2⟩, fun H => ⟨H.isUniversalRMatrix, H.exists_eq_one_add_X_smul⟩⟩
