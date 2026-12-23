/-
The duality of the classical quotient of type `A` with `U_t(sl_n)` over `ℂ(t)`.
-/
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.DualityInputs
import Canon.Lemmas.Hopf.FRT.DualPairingHopf
import Canon.Lemmas.Hopf.FRT.YangBaxterA

/-!
# The Hopf pairing of type `A` over `ℂ(t)`

Over `ℂ(t)` the standard matrix of type `A` solves the quantum Yang–Baxter equation and the
classical quotient of type `A` has exactly one Hopf pairing with `U_t(sl_n)` extending the
coefficients of the vector representation. The pairing separates points.
-/

open scoped TensorProduct

open QuantumGroup Coalgebra

namespace ClassicalSeries

/-- Type `A` of the duality between the classical quotient and the quantised enveloping algebra
over `ℂ(t)`. -/
theorem existsUnique_hopfPairing_A (n : ℕ) (hn : 0 < n) :
    let t : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ π : Uq (RatFunc ℂ) t (RootDatum.rootLattice (A.cartanDatum n)) →ₐ[RatFunc ℂ]
        Matrix (Fin (A.dim n)) (Fin (A.dim n)) (RatFunc ℂ),
      A.IsVectorRepresentation n t π ∧
      (let b := (Pi.basisFun (RatFunc ℂ) (Fin (A.dim n))).tensorProduct
          (Pi.basisFun (RatFunc ℂ) (Fin (A.dim n)))
       IsQuantumYangBaxter (Matrix.toLin b b (A.rMatrix n t))) ∧
      (let pair := fun a b : Fin (A.dim n) × Fin (A.dim n) =>
          LinearMap.mul' (RatFunc ℂ) (RatFunc ℂ) ∘ₗ TensorProduct.map
            (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.1 b.1 ∘ₗ π.toLinearMap)
            (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.2 b.2 ∘ₗ π.toLinearMap)
       ∀ x, A.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
         Matrix.of (fun a b => pair a b (TensorProduct.comm (RatFunc ℂ) _ _ (comul x))) *
           A.rMatrix n t) ∧
      (∃! D, A.IsQuantumDeterminant n t D) ∧
      ∃ (O : HopfAlgCat.{0} (RatFunc ℂ)) (e : A.CoordinateAlgebra n t ≃ₐ[RatFunc ℂ] O),
        (∀ i j, comul (R := RatFunc ℂ) (e (CoordinateAlgebra.gen A n t i j)) =
            ∑ l, e (CoordinateAlgebra.gen A n t i l) ⊗ₜ[RatFunc ℂ]
              e (CoordinateAlgebra.gen A n t l j) ∧
          counit (R := RatFunc ℂ) (e (CoordinateAlgebra.gen A n t i j)) =
            if i = j then 1 else 0) ∧
        ∃ P : Uq (RatFunc ℂ) t (RootDatum.rootLattice (A.cartanDatum n)) →ₗ[RatFunc ℂ]
            O →ₗ[RatFunc ℂ] RatFunc ℂ,
          HopfAlgebra.IsHopfPairing P ∧
          (∀ x i j, P x (e (CoordinateAlgebra.gen A n t i j)) = π x i j) ∧
          (∀ P' : Uq (RatFunc ℂ) t (RootDatum.rootLattice (A.cartanDatum n)) →ₗ[RatFunc ℂ]
              O →ₗ[RatFunc ℂ] RatFunc ℂ,
            HopfAlgebra.IsHopfPairing P' →
              (∀ x i j, P' x (e (CoordinateAlgebra.gen A n t i j)) = π x i j) → P' = P) ∧
          (∀ a, (∀ x, P x a = 0) → a = 0) ∧
          ∀ a, P.flip a ∈ Algebra.restrictedDual (RatFunc ℂ)
            (Uq (RatFunc ℂ) t (RootDatum.rootLattice (A.cartanDatum n))) := by
  intro t
  obtain ⟨hdet, O, e, he, π, P, hπ, hR, hP, hv, hinj, hdual, -⟩ :=
    coordinateAlgebra_A_pairing (t := t) hn indeterminate_pow_ne_one
  refine ⟨π, hπ,
    (Bialgebra.FRT.isQYBE_typeA (rMatrix_A_apply t)).isQuantumYangBaxter _, hR, hdet, O, e, he, P, hP,
    hv, fun P' hP' hv' => ?_, fun a ha => hinj (by ext x; simp [ha x]), hdual⟩
  have hD : Bialgebra.FRT.IsDualPairing π
      (Matrix.of fun i j => e (CoordinateAlgebra.gen A n t i j)) P :=
    ⟨hv, hP.one_right, hP.mul_right⟩
  exact hD.hopfPairing_unique (adjoin_range_equiv_gen e) hP' hv'

end ClassicalSeries
