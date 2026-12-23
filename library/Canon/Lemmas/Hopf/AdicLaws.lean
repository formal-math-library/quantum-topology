/-
The laws of a quasi-bialgebra, read in completed tensor powers, for data of the algebraic ones.
-/
import Canon.Lemmas.Hopf.AdicTensor

/-!
# The laws of a quasi-bialgebra in completed tensor powers, for algebraic data

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra, with an algebra map
`Δ₀ : H → H ⊗ H`, an algebra map `ε₀ : H → k` and an invertible element `Φ₀` of `(H ⊗ H) ⊗ H`.
Reading `Δ₀` and `Φ₀` in the `I`-adic completions of the tensor powers of `H` turns each law of
a quasi-bialgebra into the image of the same law in the algebraic tensor powers. The laws in
the completions therefore follow from the algebraic ones, and they are equivalent to them
when the tensor powers of `H` are separated, as for `I = ⊥`.
-/

namespace AdicAlgebra

open scoped TensorProduct

variable {k : Type*} [CommRing k] (I : Ideal k) {H : Type*} [Ring H] [Algebra k H]
  (Δ₀ : H →ₐ[k] H ⊗[k] H) (ε₀ : H →ₐ[k] k) (Φ₀ : ((H ⊗[k] H) ⊗[k] H)ˣ)

/-- Quasi-coassociativity in the completed tensor cube, for algebraic data, is the image of
quasi-coassociativity in `(H ⊗ H) ⊗ H`. -/
theorem comul_associator_of_iff (h : H) :
    comulRight I H ((of I (H ⊗[k] H)).comp Δ₀) ((of I (H ⊗[k] H)).comp Δ₀ h) *
          (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val =
        (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val *
          comulLeft I ((of I (H ⊗[k] H)).comp Δ₀) ((of I (H ⊗[k] H)).comp Δ₀ h) ↔
      of I ((H ⊗[k] H) ⊗[k] H) (Hopf.comulLast H Δ₀ (Δ₀ h) * Φ₀.val) =
        of I ((H ⊗[k] H) ⊗[k] H)
          (Φ₀.val * Algebra.TensorProduct.map Δ₀ (AlgHom.id k H) (Δ₀ h)) := by
  simp only [comulRight_of_comp, comulLeft_of_comp, coe_units_map_of, AlgHom.comp_apply,
    map_of, map_mul]

/-- The pentagon identity in the completed fourfold tensor power, for algebraic data, is the
image of the pentagon identity in `((H ⊗ H) ⊗ H) ⊗ H`. -/
theorem pentagon_of_iff :
    comulRight I (H ⊗[k] H) ((of I (H ⊗[k] H)).comp Δ₀)
          (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val *
        tensorMap I ((comulLeft I ((of I (H ⊗[k] H)).comp Δ₀)).comp (of I (H ⊗[k] H)))
          (of I H) (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H)) (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val *
        tensorMap I ((comulRight I H ((of I (H ⊗[k] H)).comp Δ₀)).comp (of I (H ⊗[k] H)))
          (of I H) (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val *
        map I (Algebra.TensorProduct.includeLeft :
          (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
          (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val ↔
      of I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
          (Hopf.comulLast (H ⊗[k] H) Δ₀ Φ₀.val *
            Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ₀ (AlgHom.id k H))
              (AlgHom.id k H) Φ₀.val) =
        of I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map
              (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
              (AlgHom.id k H) Φ₀.val *
            Algebra.TensorProduct.map (Hopf.comulLast H Δ₀) (AlgHom.id k H) Φ₀.val *
            Φ₀.val ⊗ₜ[k] (1 : H)) := by
  simp only [comulRight_of_comp, comulLeft_of_comp, tensorMap_map_comp_of, coe_units_map_of,
    map_of, map_mul]
  rfl

/-- The left counit law in the completion, for an algebraic comultiplication, is the image of
the left counit law in `H`. -/
theorem counit_comul_of_iff (h : H) :
    map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map ε₀ (AlgHom.id k H))) ((of I (H ⊗[k] H)).comp Δ₀ h) =
        of I H h ↔
      of I H (Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map ε₀ (AlgHom.id k H) (Δ₀ h))) = of I H h := by
  simp only [AlgHom.comp_apply, map_of]
  rfl

/-- The right counit law in the completion, for an algebraic comultiplication, is the image
of the right counit law in `H`. -/
theorem comul_counit_of_iff (h : H) :
    map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε₀)) ((of I (H ⊗[k] H)).comp Δ₀ h) =
        of I H h ↔
      of I H (Algebra.TensorProduct.rid k k H
        (Algebra.TensorProduct.map (AlgHom.id k H) ε₀ (Δ₀ h))) = of I H h := by
  simp only [AlgHom.comp_apply, map_of]
  rfl

/-- The normalisation of the associator in the completed tensor square, for an algebraic
associator, is the image of its normalisation in `H ⊗ H`. -/
theorem counit_associator_of_iff :
    map I (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε₀)) (AlgHom.id k H))
        (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀).val = 1 ↔
      of I (H ⊗[k] H) (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε₀)) (AlgHom.id k H) Φ₀.val) =
        of I (H ⊗[k] H) 1 := by
  simp only [coe_units_map_of, map_of, map_one]

end AdicAlgebra
