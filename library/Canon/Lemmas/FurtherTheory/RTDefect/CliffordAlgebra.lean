/-
The two-dimensional Clifford algebra of super vector spaces.
-/
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.Lemmas.TensorCat.SwappedPairs

/-!
# The Clifford algebra of an odd vector

The functions on two points are the algebra of an odd vector `f`, the difference of the two points,
with `f² = 1`.  Among super vector spaces it is a haploid Δ-separable Frobenius algebra.  It is
symmetric for the parity as twist, and not for the trivial twist, for which its dimension is zero.

* `FurtherTheory.RTDefect.isDeltaSeparableSymmetric_clifford`
* `FurtherTheory.RTDefect.not_isDeltaSeparableSymmetric_clifford`
* `FurtherTheory.RTDefect.ribbonDim_clifford`
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open scoped TensorProduct

namespace FurtherTheory.RTDefect

/-- The Clifford algebra `ℂ ⊕ ℂ f`, as the pairs whose coordinates the parity exchanges. -/
abbrev clifford : SVec.1 := SwappedPairs.obj

/-- The Frobenius structure of the pairs. -/
@[instance_reducible]
def cliffordFrobenius : FrobeniusObj clifford := SwappedPairs.frobenius

attribute [local instance] cliffordFrobenius

/-- The Clifford algebra is Δ-separable. -/
theorem clifford_comul_mul : Δ[clifford] ≫ μ[clifford] = 𝟙 clifford :=
  SwappedPairs.comul_mul

/-- The Clifford algebra is haploid. -/
theorem finrank_hom_clifford : Module.finrank ℂ (𝟙_ SVec.1 ⟶ clifford) = 1 := by
  refine finrank_eq_one SwappedPairs.one (fun h0 => ?_) fun f => ?_
  · have h1 := congrArg
      (fun t : 𝟙_ SVec.1 ⟶ clifford => (t.hom.hom.hom (1 : ℂ) : Fin 2 → ℂ) 0) h0
    exact one_ne_zero (α := ℂ) h1
  · have hf := congrArg (fun t : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ (Fin 2 → ℂ) =>
      (t.hom.hom (1 : ℂ) : Fin 2 → ℂ) 0) (f.comm (Multiplicative.ofAdd 1))
    refine ⟨(f.hom.hom.hom (1 : ℂ) : Fin 2 → ℂ) 0, ?_⟩
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring (funext fun i => ?_)))
    fin_cases i
    · exact _root_.mul_one _
    · exact (_root_.mul_one _).trans hf

/-- The pairing of two pairs. -/
theorem clifford_pairing (a b : Fin 2 → ℂ) :
    (μ[clifford] ≫ ε[clifford]).hom.hom.hom (a ⊗ₜ[ℂ] b) = a 0 * b 0 + a 1 * b 1 := by
  change Frobenius.weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (a * b) = _
  simp [Frobenius.weightedForm_apply]

/-- The pairing of two pairs after the exchange with the Koszul sign. -/
theorem clifford_braiding_pairing (a b : Fin 2 → ℂ) :
    ((β_ clifford clifford).hom ≫ μ[clifford] ≫ ε[clifford]).hom.hom.hom (a ⊗ₜ[ℂ] b) =
      a 0 * b 1 + a 1 * b 0 := by
  let φ : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    ((SVec.swap clifford clifford).hom ≫ μ[clifford] ≫ ε[clifford]).hom.hom.hom
  have hφ : ∀ c d : Fin 2 → ℂ, φ (c ⊗ₜ[ℂ] d) = d 0 * c 0 + d 1 * c 1 := fun c d =>
    clifford_pairing d c
  change φ ((2⁻¹ : ℂ) • (a ⊗ₜ[ℂ] b + (fun i => a (i + 1)) ⊗ₜ[ℂ] b + a ⊗ₜ[ℂ] (fun i => b (i + 1)) -
    (fun i => a (i + 1)) ⊗ₜ[ℂ] (fun i => b (i + 1)))) = _
  simp only [map_smul, map_add, map_sub, hφ, smul_eq_mul]
  change 2⁻¹ * (b 0 * a 0 + b 1 * a 1 + (b 0 * a 1 + b 1 * a 0) + (b 1 * a 0 + b 0 * a 1) -
    (b 1 * a 1 + b 0 * a 0)) = _
  ring

/-- For the parity as twist the Clifford algebra is Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_clifford :
    letI := twistPivotal SignAlgebra.oddParityTwist SignAlgebra.isRibbon_oddParityTwist.1
    IsDeltaSeparableSymmetric clifford := by
  refine (DefectTQFT.isDeltaSeparableSymmetric_iff SignAlgebra.isRibbon_oddParityTwist _).2
    ⟨clifford_comul_mul, ?_⟩
  rw [← BraidedCategory.braiding_naturality_right_assoc]
  refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_))
  exact (clifford_braiding_pairing a fun i => b (i + 1)).trans (clifford_pairing a b).symm

/-- For the trivial twist it is not symmetric. -/
theorem not_isDeltaSeparableSymmetric_clifford :
    letI := twistPivotal (Iso.refl (𝟭 SVec.1)) isRibbon_refl_of_symmetric.1
    ¬ IsDeltaSeparableSymmetric clifford := by
  intro h
  have h1 := ((DefectTQFT.isDeltaSeparableSymmetric_iff isRibbon_refl_of_symmetric _).1 h).2
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_whiskerRight, Category.id_comp] at h1
  have h2 := congrArg (fun t : clifford ⊗ clifford ⟶ 𝟙_ SVec.1 =>
    t.hom.hom.hom (Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ))) h1
  have h3 := (clifford_braiding_pairing (Pi.single 0 1) (Pi.single 0 1)).symm.trans
    (h2.trans (clifford_pairing (Pi.single 0 1) (Pi.single 0 1)))
  simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
    mul_zero, add_zero, _root_.mul_one] at h3
  exact zero_ne_one (α := ℂ) h3

/-- For the trivial twist its dimension is zero. -/
theorem ribbonDim_clifford : ribbonDim (Iso.refl (𝟭 SVec.1)) clifford = 0 := by
  rw [ribbonDim_eq_of_zigzag _ (η[clifford] ≫ Δ[clifford]) (μ[clifford] ≫ ε[clifford])
    (DefectTQFT.Walls.copairing_pairing_zigzag clifford)]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_whiskerRight, Category.id_comp]
  refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))
  have h : (η[clifford] ≫ Δ[clifford]).hom.hom.hom (1 : ℂ) =
      ∑ i : Fin 2, (Pi.single i (1 : ℂ) : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single i (1 : ℂ) : Fin 2 → ℂ) := by
    change (Frobenius.weightedCoalgebra ℂ fun _ : Fin 2 => (1 : ℂˣ)).comul (1 : Fin 2 → ℂ) = _
    rw [← Finset.univ_sum_single (1 : Fin 2 → ℂ), map_sum]
    simp [Frobenius.weightedCoalgebra_comul_single]
  refine (congrArg ((β_ clifford clifford).hom ≫ μ[clifford] ≫ ε[clifford]).hom.hom.hom h).trans ?_
  refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
  refine (clifford_braiding_pairing _ _).trans ?_
  fin_cases i <;> simp <;> rfl

end FurtherTheory.RTDefect

end
