/-
Two maps of the moduli algebra that agree on the transparent entries differ by the small quantum
group.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SmallFamily
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Generation
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication

/-!
# The quotient of the matrices of a loop under two maps

Let `π₁`, `π₂` be algebra maps of the moduli algebra that agree on the entries of the loops on the
objects fixed by the small quantum group `u_q`.  For the images `X₁`, `X₂` of the matrix of a loop
on an object `V`, the matrix `X₁⁻¹ X₂` is the action on `V` of an element of `u_q` with
coefficients.

* `FurtherTheorems.PuncturedSurface.exists_map_loopMatrix_eq`: the element.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {C : Type*} [Ring C] [Algebra ℂ C]

/-- Intertwined matrices at the vectors. -/
theorem applyMatrix_of_intertwines {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] {F : U →ₗ[ℂ] W} {X : Module.End ℂ U ⊗[ℂ] C} {Y : Module.End ℂ W ⊗[ℂ] C}
    (h : EndIntertwines F X Y) (u : U) :
    applyMatrix Y (F u) = F.rTensor C (applyMatrix X u) := by
  let L := (LinearMap.applyₗ (R := ℂ) (M := U) (M₂ := W) u).rTensor C
  have h1 : ∀ X : Module.End ℂ U ⊗[ℂ] C, L (afterMap C F X) = F.rTensor C (applyMatrix X u) :=
    fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => rfl
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have h2 : ∀ Y : Module.End ℂ W ⊗[ℂ] C, L (beforeMap C F Y) = applyMatrix Y (F u) :=
    fun Y => by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => rfl
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [← h1, ← h2, h]

/-- The images of intertwined matrices are intertwined. -/
theorem intertwines_map {U W A : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] [Ring A] [Algebra ℂ A] (π : A →ₐ[ℂ] C) {F : U →ₗ[ℂ] W}
    {X : Module.End ℂ U ⊗[ℂ] A} {Y : Module.End ℂ W ⊗[ℂ] A} (h : EndIntertwines F X Y) :
    EndIntertwines F (Algebra.TensorProduct.map (AlgHom.id ℂ _) π X)
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) π Y) := by
  have h1 : ∀ X : Module.End ℂ U ⊗[ℂ] A,
      afterMap C F (Algebra.TensorProduct.map (AlgHom.id ℂ _) π X) =
        π.toLinearMap.lTensor _ (afterMap A F X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  have h2 : ∀ Y : Module.End ℂ W ⊗[ℂ] A,
      beforeMap C F (Algebra.TensorProduct.map (AlgHom.id ℂ _) π Y) =
        π.toLinearMap.lTensor _ (beforeMap A F Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [EndIntertwines, h1, h2, h]

variable (π₁ π₂ : moduliAlgebra D g →ₐ[ℂ] C) (l : SurfaceLoop g)

/-- The matrix `X₁⁻¹ X₂`, for the images of the matrix of a loop under two maps. -/
def loopQuotient (V : FreeLusztigRep G ℂ q) : Module.End ℂ V.obj.V ⊗[ℂ] C :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁ (loopMatrix D g l.inv V) *
    Algebra.TensorProduct.map (AlgHom.id ℂ _) π₂ (loopMatrix D g l V)

/-- The quotient multiplied by the image under `π₁` is the image under `π₂`. -/
theorem map_loopMatrix_mul_loopQuotient (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁ (loopMatrix D g l V) * loopQuotient π₁ π₂ l V =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) π₂ (loopMatrix D g l V) := by
  rw [loopQuotient, ← mul_assoc, ← map_mul, loopMatrix_mul_loopMatrix_inv, map_one, one_mul]

variable {π₁ π₂}

/-- The matrices `X₁⁻¹ X₂` are a small family. -/
theorem isSmallFamily_loopQuotient (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (h : ∀ t ∈ transparentSubalgebra D g, π₁ t = π₂ t) :
    IsSmallFamily fun V => applyMatrix (loopQuotient π₁ π₂ l V) where
  natural f v := applyMatrix_of_intertwines ((intertwines_map π₁
    (intertwines_loopMatrix l.inv f)).mul (intertwines_map π₂ (intertwines_loopMatrix l f))) v
  transparent T V hT t v := by
    have : Module.Finite ℂ T.obj.V := T.property.1
    have : Module.Finite ℂ V.obj.V := V.property.1
    refine Eq.trans ?_ (applyMatrix_rightFactor _ t v)
    have h1 : ∀ m : SurfaceLoop g,
        Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁ (loopMatrix D g m T) =
          Algebra.TensorProduct.map (AlgHom.id ℂ _) π₂ (loopMatrix D g m T) := fun m =>
      eq_of_coef (Module.finBasis ℂ T.obj.V) fun i j => by
        rw [coef, coef, entriesOf_map, entriesOf_map]
        exact h _ (entrySpan_le_transparentSubalgebra m T hT ⟨_, rfl⟩)
    have h2 : leftFactor V.obj.V (loopMatrix D g l T) *
          rightFactor T.obj.V (loopMatrix D g l.inv V) =
        rightFactor T.obj.V (loopMatrix D g l.inv V) * leftFactor V.obj.V (loopMatrix D g l T) :=
      leftFactor_comm_rightFactor fun v φ w ψ =>
        (commute_coef_loopMatrix hq (RibbonDatum.bicharacter_nsmul_left hD) l l.inv T V hT
          v φ w ψ).eq
    suffices h3 : (show Module.End ℂ (T.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] C from
        loopQuotient π₁ π₂ l (ModuliGenerators.tensorObj T V)) =
          rightFactor T.obj.V (loopQuotient π₁ π₂ l V) from
      congrArg (fun X => applyMatrix X (t ⊗ₜ[ℂ] v)) h3
    have h4 := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁)
      (loopMatrix_tensor hq (RibbonDatum.bicharacter_nsmul_left hD) l.inv T V hT)
    have h5 := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) π₂)
      (loopMatrix_tensor hq (RibbonDatum.bicharacter_nsmul_left hD) l T V hT)
    have h6 := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁) h2
    have h7 := congrArg (leftFactor V.obj.V) (congrArg
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁) (loopMatrix_inv_mul_loopMatrix (D := D) l T))
    refine (congrArg₂ (· * ·) h4 h5).trans ?_
    simp only [map_mul, map_one, map_leftFactor, map_rightFactor] at h6 h7 ⊢
    rw [← h1, loopQuotient, map_mul, ← mul_assoc, mul_assoc (leftFactor _ _), ← h6, ← mul_assoc,
      h7.trans (leftFactor V.obj.V).toRingHom.map_one, one_mul]

/-- **Two maps that agree on the transparent entries differ by the small quantum group** on the
matrices of a loop. -/
theorem exists_map_loopMatrix_eq (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (h : ∀ t ∈ transparentSubalgebra D g, π₁ t = π₂ t) :
    ∃ t : G.smallSubalgebra q ⊗[ℂ] C, ∀ V : FreeLusztigRep G ℂ q,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) π₂ (loopMatrix D g l V) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) π₁ (loopMatrix D g l V) *
          Algebra.TensorProduct.map (V.obj.ρ.comp (G.smallSubalgebra q).val) (AlgHom.id ℂ C) t := by
  obtain ⟨t, ht⟩ := (isSmallFamily_loopQuotient l hq hD h).exists_eq_smallAct hq
  refine ⟨t, fun V => ?_⟩
  have : Module.Finite ℂ V.obj.V := V.property.1
  rw [← map_loopMatrix_mul_loopQuotient]
  congr 1
  refine matrix_ext_apply fun v => (ht V v).trans ?_
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u c => rfl
  | add s t hs ht => rw [map_add, map_add, map_add, LinearMap.add_apply, hs, ht]

end FurtherTheorems.PuncturedSurface

end
