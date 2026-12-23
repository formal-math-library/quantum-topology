/-
The quantity `d(X)` for the vector representations of the orthogonal and symplectic groups.
-/
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Tower
import Canon.Lemmas.KazhdanWenzl.BCD.RingAutomorphism.Orthogonal
import Canon.Lemmas.KazhdanWenzl.BCD.RingAutomorphism.Symplectic
import Canon.Lemmas.KazhdanWenzl.DihedralPlane

/-!
# The self-duality scalars of the vector representations

* `TubaWenzl.isSelfDualityScalar_orthogonal`: it is `N` for `O(N)`.
* `TubaWenzl.isSelfDualityScalar_symplectic`: it is `-2m` for `Sp(2m)`.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d] {ι : G →* Matrix d d ℂ}

/-- The scalar of a vector representation that preserves a form and is simple. -/
theorem PreservesForm.isSelfDualityScalar {ω : Matrix d d ℂ} {ε : ℂ} (hF : PreservesForm ι ω ε)
    [IsTensor ℂ (FDRep.IsPolynomial ι).FullSubcategory] [Simple (polyVector ι)] :
    IsSelfDualityScalar ℂ (polyVector ι) (ε * Fintype.card d) := by
  have := IsLocallyFinite.finite_hom (k := ℂ) (polyVector ι) (polyVector ι)
  let q := hF.exactPairing
  have h := hF.crossingData.loop
  refine ⟨⟨q⟩, fun p => (exactPairing_scalar_unique (k := ℂ) (fun f => ?_) p q).trans h⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ f
  exact ⟨c, hc.symm⟩

/-- **The orthogonal groups.** The scalar `d(X)` of the vector representation of `O(N)` is `N`. -/
theorem isSelfDualityScalar_orthogonal {N : ℕ} (hN : N ≠ 0) :
    IsSelfDualityScalar ℂ
      (⟨FDRep.vector (Matrix.orthogonalGroup (Fin N) ℂ).subtype, FDRep.isPolynomial_vector _⟩ :
        (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) N := by
  have := isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N)
  have := simple_polyVector_orthogonal hN
  simpa using (preservesForm_orthogonal N).isSelfDualityScalar

/-- **The symplectic groups.** The scalar `d(X)` of the vector representation of `Sp(2m)` is
`-2m`. -/
theorem isSelfDualityScalar_symplectic {m : ℕ} (hm : m ≠ 0) :
    IsSelfDualityScalar ℂ
      (⟨FDRep.vector (Matrix.symplecticGroup (Fin m) ℂ).subtype, FDRep.isPolynomial_vector _⟩ :
        (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin m) ℂ).subtype).FullSubcategory)
      (-(2 * m)) := by
  have := isTensor_polynomial (isSemisimpleRepresentation_symplectic m)
    (exists_inv_polynomial_symplectic m)
  have := simple_polyVector_symplectic hm
  simpa [two_mul] using (preservesForm_symplectic m).isSelfDualityScalar

end TubaWenzl
