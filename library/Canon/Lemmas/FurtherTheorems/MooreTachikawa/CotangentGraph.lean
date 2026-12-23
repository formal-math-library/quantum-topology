/-
Functions on the graph of a moment map in the product with a cotangent bundle.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitLeft

/-!
# The graph of a moment map

On `T*G × X` the closed subscheme where the fibre coordinate of `T*G ≅ G × 𝔤*` is the value of the
moment map of `X` is isomorphic to `X × G`.

## Main definitions

* `FurtherTheorems.MooreTachikawa.fromGraph`: functions on `X × G` as functions on `T*G × X`.
* `FurtherTheorems.MooreTachikawa.toUnit`: restriction to the copy of `X` over the unit of `G`.

## Main results

* `FurtherTheorems.MooreTachikawa.toGraph_eq_zero_iff`: the ideal of the subscheme.
-/

noncomputable section

open TensorProduct ComplexAlgebraicGroup

namespace FurtherTheorems.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] (e : G.CotangentFunctions ≃ₐ[ℂ] A) (φ : G.LieAlg →ₗ[ℂ] B)

/-- A function on `X × G` as a function on `T*G × X` constant along the fibres. -/
def fromGraph (B : Type) [CommRing B] [Algebra ℂ B] : B ⊗[ℂ] G.functions →ₐ[ℂ] A ⊗[ℂ] B :=
  (Algebra.TensorProduct.map (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
    (AlgHom.id ℂ _)).comp (Algebra.TensorProduct.comm ℂ _ _).toAlgHom

/-- A product of functions on the factors, constant along the fibres. -/
@[simp]
theorem fromGraph_tmul (x : B) (f : G.functions) :
    fromGraph e B (x ⊗ₜ f) = e (baseFunction f) ⊗ₜ x :=
  rfl

/-- Functions constant along the fibres are determined on the graph. -/
@[simp]
theorem toGraph_fromGraph (u : B ⊗[ℂ] G.functions) : toGraph e φ (fromGraph e B u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x f =>
    rw [fromGraph_tmul, ← mul_one (e (baseFunction f)), ← one_mul x,
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, toGraph_base, toGraph_one_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The functions that vanish on the graph. -/
theorem toGraph_eq_zero_iff (z : A ⊗[ℂ] B) : toGraph e φ z = 0 ↔
    z ∈ Ideal.span (Set.range fun η ↦ 1 ⊗ₜ[ℂ] φ η - e (fibreFunction η) ⊗ₜ[ℂ] 1) := by
  set I := Ideal.span (Set.range fun η ↦ 1 ⊗ₜ[ℂ] φ η - e (fibreFunction η) ⊗ₜ[ℂ] 1)
  have h1 : e (baseFunction (1 : G.functions)) = 1 := map_one e
  have hsec : (Ideal.Quotient.mkₐ ℂ I).comp ((fromGraph e B).comp (toGraph e φ)) =
      Ideal.Quotient.mkₐ ℂ I := by
    refine cotangentProduct_algHom_ext e (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_
    · simp
    · simp only [AlgHom.comp_apply, toGraph_fibre, fromGraph_tmul, h1]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨η, rfl⟩)
    · simp [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := DFunLike.congr_fun hsec z
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h, map_zero, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
  · refine (Ideal.span_le.2 ?_ : I ≤ RingHom.ker (toGraph e φ)) h
    rintro _ ⟨η, rfl⟩
    simp

/-- Restriction to the graph over the unit of the group, a copy of `X`. -/
def toUnit : A ⊗[ℂ] B →ₐ[ℂ] B :=
  (evalPoint B (unitPoint (G := G))).comp (toGraph e φ)

/-- The restriction from the graph. -/
theorem toUnit_apply (z : A ⊗[ℂ] B) :
    toUnit e φ z = evalPoint B (unitPoint (G := G)) (toGraph e φ z) :=
  rfl

/-- A function on the group becomes constant. -/
@[simp]
theorem toUnit_base (f : G.functions) :
    toUnit e φ (e (baseFunction f) ⊗ₜ 1) = algebraMap ℂ B (unitPoint f) := by
  rw [toUnit_apply, toGraph_base, evalPoint_tmul, Algebra.algebraMap_eq_smul_one]

/-- A fibre coordinate becomes the moment map. -/
@[simp]
theorem toUnit_fibre (η : G.LieAlg) : toUnit e φ (e (fibreFunction η) ⊗ₜ 1) = φ η := by
  rw [toUnit_apply, toGraph_fibre, evalPoint_tmul, map_one, one_smul]

/-- A function on `X` stays the same. -/
@[simp]
theorem toUnit_one_tmul (x : B) : toUnit e φ (1 ⊗ₜ x) = x := by
  rw [toUnit_apply, toGraph_one_tmul, evalPoint_tmul, map_one, one_smul]

/-- The brackets of functions constant along the fibres. -/
theorem toUnit_bracket {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}
    (hP : ∀ f f', P.bracket (e (baseFunction f)) (e (baseFunction f')) = 0)
    (u v : B ⊗[ℂ] G.functions) :
    toUnit e φ ((P.tensorProduct Q).bracket (fromGraph e B u) (fromGraph e B v)) =
      Q.bracket (evalPoint B unitPoint u) (evalPoint B unitPoint v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul x f =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul x' f' =>
      rw [fromGraph_tmul, fromGraph_tmul, PoissonAlgebra.tensorProduct,
        PoissonAlgebra.tensorProductBracket_tmul, hP, zero_tmul, zero_add, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← fromGraph_tmul, toUnit_apply,
        toGraph_fromGraph]
      simp [smul_smul, mul_comm]

end FurtherTheorems.MooreTachikawa
