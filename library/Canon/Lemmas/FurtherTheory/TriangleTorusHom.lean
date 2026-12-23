/-
The algebra map from the stated skein algebra of a triangle to its quantum torus with prescribed
values on the corner arcs, and the Chekhov–Fock algebras at inverse parameters.
-/
import Canon.Lemmas.QuantumTrace.FaceSplit
import Canon.Lemmas.QuantumTrace.TriangleTraceExists

/-!
# The triangle map to the Chekhov–Fock algebra

On the stated skein algebra of a smooth ideal triangle at the parameter `r` there is exactly one
algebra map to the Chekhov–Fock algebra at `r` with the corner values on the twelve corner arcs.

The Chekhov–Fock algebras at inverse parameters are opposite to each other, with the same Weyl
ordered monomials, and the splitting over the faces of a triangulation is the same for both.
-/

open MulOpposite Skein Surface
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherTheory

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- On the stated skein algebra of a smooth ideal triangle at the parameter `r` there is exactly
one algebra map to the Chekhov–Fock algebra at `r` that sends every vertical arc from the side
`k + 1`, with the state `ε`, to the side `k`, with the state `ε'`, to its corner value. -/
theorem existsUnique_algHom_cornerValue (r : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃! φ : StatedSkein o R r →ₐ[R] ChekhovFock R r τ.side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        φ (StatedSkein.mk o R r K) = IsQuantumTrace.cornerValue r τ.side () k ε ε' := by
  obtain ⟨trT, h⟩ := exists_algHom_cornerValue (R := R) r hτ
  refine ⟨(ChekhovFock.balanced r τ.side).val.comp trT, h, fun f hf =>
    algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ => ?_⟩
  have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
  exact ⟨fun hK => (hf _ _ _ K p₁ p₂ hK h₁' h₂).trans (h _ _ _ K p₁ p₂ hK h₁' h₂).symm,
    fun hK => (hf _ _ _ K p₁ p₂ hK h₁' h₂).trans (h _ _ _ K p₁ p₂ hK h₁' h₂).symm⟩

section Transpose

variable {F E : Type*} [Fintype F] (w : Rˣ) (side : F → Fin 3 → E)

/-- **The opposite of the Chekhov–Fock algebra is the one at the inverse parameter**, with the
same Weyl ordered monomials. -/
theorem exists_algEquiv_op_monomial :
    ∃ θ : (ChekhovFock R w side)ᵐᵒᵖ ≃ₐ[R] ChekhovFock R w⁻¹ side,
      ∀ k, θ (op (ChekhovFock.monomial w side k)) = ChekhovFock.monomial w⁻¹ side k := by
  let g : ChekhovFock R w⁻¹ side →ₐ[R] (ChekhovFock R w side)ᵐᵒᵖ :=
    QuantumTorus.lift (fun a => op (ChekhovFock.monomial w side a))
      (fun a b => by
        rw [← op_mul, ChekhovFock.monomial_mul_monomial, op_smul, edgeForm_antisymm side b a,
          inv_zpow, zpow_neg, add_comm])
      (by rw [ChekhovFock.monomial_zero, op_one])
  have hg : ∀ k, g (ChekhovFock.monomial w⁻¹ side k) = op (ChekhovFock.monomial w side k) :=
    fun k => by
      rw [ChekhovFock.monomial_eq_e]
      exact QuantumTorus.lift_e _ _ _ k
  have hf : ∀ k, AlgHom.opComm (ChekhovFock.transposeOp w side)
      (op (ChekhovFock.monomial w side k)) = ChekhovFock.monomial w⁻¹ side k :=
    fun k => congrArg unop (ChekhovFock.transposeOp_monomial w side k)
  refine ⟨AlgEquiv.ofAlgHom (AlgHom.opComm (ChekhovFock.transposeOp w side)) g
    (QuantumTorus.algHom_ext fun a => ?_)
    (AlgHom.opComm.symm.injective (QuantumTorus.algHom_ext fun a => ?_)), hf⟩
  · rw [← ChekhovFock.monomial_eq_e]
    exact (congrArg _ (hg a)).trans (hf a)
  · rw [← ChekhovFock.monomial_eq_e]
    exact congrArg op ((congrArg g (hf a)).trans (hg a))

/-- The linear map from the Chekhov–Fock algebra to the one at the inverse parameter that fixes
the Weyl ordered monomials.  It reverses products. -/
def torusTranspose : ChekhovFock R w side →ₗ[R] ChekhovFock R w⁻¹ side :=
  (opLinearEquiv R).symm.toLinearMap ∘ₗ (ChekhovFock.transposeOp w side).toLinearMap

/-- The transposition fixes the Weyl ordered monomials. -/
theorem torusTranspose_monomial (k : E → ℤ) :
    torusTranspose w side (ChekhovFock.monomial w side k) =
      ChekhovFock.monomial (R := R) w⁻¹ side k :=
  congrArg unop (ChekhovFock.transposeOp_monomial w side k)

/-- **Splitting and transposition commute**: the transposition in the tori of all the faces, after
the splitting at `w`, is the splitting at `w⁻¹` after the transposition. -/
theorem map_torusTranspose_faceSplit {E' : Type*} {side' : Unit → Fin 3 → E'}
    (h : Function.Injective (side' ())) (x : ChekhovFock R w side) :
    PiTensorProduct.map (fun _ : F => torusTranspose (R := R) w side')
        (ChekhovFock.faceSplit w side h x) =
      ChekhovFock.faceSplit w⁻¹ side h (torusTranspose w side x) := by
  have key : PiTensorProduct.map (fun _ : F => torusTranspose (R := R) w side') ∘ₗ
        (ChekhovFock.faceSplit w side h).toLinearMap =
      (ChekhovFock.faceSplit w⁻¹ side h).toLinearMap ∘ₗ torusTranspose w side := by
    refine QuantumTorus.linearMap_ext fun k => ?_
    rw [← ChekhovFock.monomial_eq_e, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, torusTranspose_monomial,
      ChekhovFock.faceSplit_monomial, ChekhovFock.faceSplit_monomial, PiTensorProduct.map_tprod]
    exact congrArg _ (funext fun _ => torusTranspose_monomial w side' _)
  exact LinearMap.congr_fun key x

end Transpose

/-- **From the opposite algebra to the algebra.**  An algebra map on the stated skein algebra of a
triangle to the Chekhov–Fock algebra at `w⁻¹` with the corner values is the transposition of the
algebra map on the opposite of the stated skein algebra to the balanced Chekhov–Fock algebra at
`w` with the corner values. -/
theorem eq_torusTranspose_of_cornerValue (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o)
    {φ : StatedSkein o R w⁻¹ →ₐ[R] ChekhovFock R w⁻¹ τ.side}
    (hφ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      φ (StatedSkein.mk o R w⁻¹ K) = IsQuantumTrace.cornerValue w⁻¹ τ.side () k ε ε')
    {T : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w τ.side}
    (hT : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      (T (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w τ.side) =
        IsQuantumTrace.cornerValue w τ.side () k ε ε')
    (x : StatedSkein o R w⁻¹) :
    φ x = torusTranspose w τ.side (T (op x)) := by
  obtain ⟨g, hg, hgv⟩ := exists_algHom_unop_transposeOp_of_cornerValue T hT
  exact (DFunLike.congr_fun ((existsUnique_algHom_cornerValue w⁻¹ hτ).unique hφ
    (y₂ := (ChekhovFock.balanced w⁻¹ τ.side).val.comp g) hgv) x).trans (hg x)

end FurtherTheory
