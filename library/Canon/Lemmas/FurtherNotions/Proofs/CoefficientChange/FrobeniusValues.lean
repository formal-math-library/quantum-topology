/-
A linear map with the values of the quantum Frobenius on the loops is the Frobenius map.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.ShortProofs.CharacterVariety.Equivariance

/-!
# The Frobenius map from its values on products with loops

A linear map `f` from the functions on the framed character variety to the moduli algebra that
takes `1` to `1`, and multiplication by a coefficient of a loop to multiplication by the entry of
the matrix of this loop, is the map that the quantum Frobenius induces.

## Main results

* `FurtherNotions.CoefficientChange.mem_of_universalPoint_mem`: the values of the tautological points
  generate the functions on `G ^ (2 g)`.
* `FurtherNotions.CoefficientChange.isFrobeniusMap_iff_of_loops`: an algebra map is induced by the
  quantum Frobenius exactly when it agrees with `f`.
-/

open CategoryTheory TensorProduct QuantumGroup AffineGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace FurtherNotions.CoefficientChange

/-- A subalgebra of the functions on `G ^ (2 g)` that contains the values of the tautological
points contains every function. -/
theorem mem_of_universalPoint_mem {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}
    {T : Subalgebra ℂ (FramedRing H g)} (h : ∀ i u, (universalPoint H g i).hom u ∈ T)
    (y : FramedRing H g) : y ∈ T := by
  let ρ : Loops g → Points ℂ H T := fun i =>
    Points.of ((universalPoint H g i).hom.codRestrict T (h i))
  have e : T.val.comp (framedLift ρ) = AlgHom.id ℂ _ :=
    PiTensorProduct.algHom_ext fun i => AlgHom.ext fun u =>
      congrArg (fun P : Points ℂ H T => (P.hom u : FramedRing H g))
        (map_framedLift_universalPoint ρ i)
  have hy : ((framedLift ρ y : T) : FramedRing H g) = y := DFunLike.congr_fun e y
  exact hy ▸ (framedLift ρ y).2

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The coefficient of a representation at a point is the entry of the matrix of the point. -/
theorem entriesOf_pointMatrix_applyₗ {A : Type*} [CommRing A] [Algebra ℂ A]
    (P : Points ℂ (ClassicalFunctions G) A) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) :
    entriesOf (pointMatrix V P) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
      P.hom (ClassicalFunctions.coeff V v φ) :=
  (entriesOf_map _ _ _).trans (congrArg _ (entriesOf_coeffMatrix_applyₗ V v φ))

/-- **The Frobenius map from its values on products with loops.**  Let `f` be a linear map with
`f 1 = 1` that takes the product with a coefficient of `V` at the `n`-th point `x_n`, or at the
inverse of the `n`-th point `y_n`, to the product with the entry of the matrix of the loop `b n`,
or `a n`, on `Fr^* V`.  Then an algebra map is the one induced by the quantum Frobenius exactly
when it agrees with `f`. -/
theorem isFrobeniusMap_iff_of_loops (hq : G.IsFrobeniusOrder q)
    (f : FramedRing (ClassicalFunctions G) g →ₗ[ℂ] moduliAlgebra D g) (h1 : f 1 = 1)
    (hb : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (n : Fin g) (v : V.V)
      (φ : Module.Dual ℂ V.V) (y : FramedRing (ClassicalFunctions G) g),
      f ((universalPoint (ClassicalFunctions G) g (.inl n)).hom
          (ClassicalFunctions.coeff V v φ) * y) =
        entriesOf (loopMatrix D g (.b n) (IsFrobeniusMap.pullFree hq V))
          (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) * f y)
    (ha : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (n : Fin g) (v : V.V)
      (φ : Module.Dual ℂ V.V) (y : FramedRing (ClassicalFunctions G) g),
      f ((universalPoint (ClassicalFunctions G) g (.inr n))⁻¹.hom
          (ClassicalFunctions.coeff V v φ) * y) =
        entriesOf (loopMatrix D g (.a n) (IsFrobeniusMap.pullFree hq V))
          (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) * f y)
    (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g) :
    IsFrobeniusMap D g Fr ↔ ∀ y, Fr y = f y := by
  constructor
  · intro hFr
    -- the functions whose products with the functions on which the maps agree are again such
    let T : Subalgebra ℂ (FramedRing (ClassicalFunctions G) g) :=
      { carrier := {x | ∀ y, Fr y = f y → Fr (x * y) = f (x * y)}
        mul_mem' := fun {a b} ha hb y hy => by
          rw [mul_assoc]
          exact ha _ (hb y hy)
        add_mem' := fun {a b} ha hb y hy => by
          rw [add_mul, map_add, map_add, ha y hy, hb y hy]
        algebraMap_mem' := fun c y hy => by
          rw [← Algebra.smul_def, map_smul, map_smul, hy] }
    have hT : ∀ P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g),
        (∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
          P.hom (ClassicalFunctions.coeff V v φ) ∈ T) → ∀ u, P.hom u ∈ T := fun P hP u =>
      ((Subalgebra.toSubmodule T).comap P.hom.toLinearMap).eq_top_iff'.1
        (ShortProofs.CharacterVariety.eq_top_of_coeff_mem fun V _ v φ => hP V v φ) u
    refine fun y => (mul_one y) ▸
      mem_of_universalPoint_mem (T := T) ?_ y 1 ((map_one Fr).trans h1.symm)
    rintro (n | n)
    · refine hT _ fun V _ v φ y hy => ?_
      rw [hb, map_mul, hy, ← entriesOf_pointMatrix_applyₗ, ← entriesOf_map,
        IsFrobeniusMap.map_pointMatrix_universalPoint hq V hFr]
      rfl
    · intro u
      rw [← inv_inv (universalPoint (ClassicalFunctions G) g (.inr n)), Points.inv_hom_apply]
      refine hT _ (fun V _ v φ y hy => ?_) _
      rw [ha, map_mul, hy, ← entriesOf_pointMatrix_applyₗ, ← entriesOf_map,
        IsFrobeniusMap.map_pointMatrix_universalPoint_inv hq V hFr]
      rfl
  · intro h
    refine ⟨hq, fun V hV n v φ => ⟨?_, ?_⟩⟩
    · rw [← mul_one ((universalPoint (ClassicalFunctions G) g (.inl n)).hom _), h, hb, h1, mul_one]
    · let P := universalPoint (ClassicalFunctions G) g (.inr n)
      let M := Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V)) Fr
      have hinv : M (pointMatrix V P⁻¹) = loopMatrix D g (.a n) (IsFrobeniusMap.pullFree hq V) := by
        refine eq_of_coef (Module.finBasis ℂ V.V) fun i j => ?_
        rw [coef, entriesOf_map, entriesOf_pointMatrix_applyₗ, ← mul_one (P⁻¹.hom _), h, ha, h1,
          mul_one]
        rfl
      have hP : M (pointMatrix V P) = loopMatrix D g (.aInv n) (IsFrobeniusMap.pullFree hq V) := by
        refine left_inv_eq_right_inv (a := M (pointMatrix V P⁻¹)) ?_ ?_
        · rw [← map_mul, ← pointMatrix_mul, mul_inv_cancel, pointMatrix_one, map_one]
        · rw [hinv]
          exact loopMatrix_mul_loopMatrix_inv (.a n) (IsFrobeniusMap.pullFree hq V)
      rw [← entriesOf_pointMatrix_applyₗ, ← entriesOf_map, hP]
      rfl

end FurtherNotions.CoefficientChange

end
