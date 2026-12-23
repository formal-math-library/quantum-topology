/-
The complex of a pair of data of monopole Floer homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.TensorHomology

/-!
# Pairs of data

The complex of a pair of data is the tensor product of the two complexes.  As its differential has
the square zero, the differentials change the parity of the degree.

## Main definition

* `FurtherProofs.MonopoleKnot.degreeInvolution N`: the parity of the degree as an involution.

## Main results

* `FurtherProofs.MonopoleKnot.exists_tensor_equiv_chains`: pairs of data and tensor products.
* `FurtherProofs.MonopoleKnot.Values.boundary_mul_degreeInvolution`: the differential and the
  parity of the degree.
-/

open TensorProduct
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y Y' : FramedSlice} (N : Y.FloerData) (N' : Y'.FloerData)

/-- The parity of the degree as an involution of the chains. -/
def degreeInvolution : Module.End ℤ (Chains fun _ : Fin 1 => N) :=
  parityInvolution fun x => N.parity (x 0)

theorem degreeInvolution_mul_self : degreeInvolution N * degreeInvolution N = 1 :=
  parityInvolution_comp_self _

/-- **The complex of a pair of data** is the tensor product. -/
theorem exists_tensor_equiv_chains :
    ∃ e : Chains (fun _ : Fin 1 => N) ⊗[ℤ] Chains (fun _ : Fin 1 => N') ≃ₗ[ℤ]
        Chains (consData N fun _ : Fin 1 => N'),
      boundary (consData N fun _ : Fin 1 => N') ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ
        tensorDifferential (boundary fun _ : Fin 1 => N) (degreeInvolution N)
          (boundary fun _ : Fin 1 => N') := by
  have (i : Fin 2) : Finite (consData N (fun _ : Fin 1 => N') i).CriticalClass :=
    (consData N (fun _ : Fin 1 => N') i).isRegular.finite_criticalClass
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  have h1 := mapOfMatrix_familyCount_comp_familyEquiv (R := ℤ)
    (fun i => (consData N (fun _ : Fin 1 => N') i).parity)
    fun i => (consData N (fun _ : Fin 1 => N') i).count
  have h2 := mapOfMatrix_familyCount_one (R := ℤ) (fun _ : Fin 1 => N.parity) fun _ => N.count
  let σ : Chains (fun _ : Fin 1 => N) ≃ₗ[ℤ] (N.CriticalClass →₀ ℤ) :=
    (Finsupp.domLCongr (Equiv.piUnique fun _ : Fin 1 => N.CriticalClass).symm).symm
  have h3 (v) : mapOfMatrix N.count (σ v) = σ (boundary (fun _ : Fin 1 => N) v) :=
    σ.symm.injective <| (LinearMap.congr_fun h2 (σ v)).symm.trans <|
      (congrArg (boundary fun _ : Fin 1 => N) (σ.symm_apply_apply v)).trans
        (σ.symm_apply_apply _).symm
  have h4 (v) : parityInvolution N.parity (σ v) = σ (degreeInvolution N v) :=
    Finsupp.ext fun x => by simp [σ, degreeInvolution, parityInvolution_apply]
  refine ⟨TensorProduct.congr σ (.refl ℤ _) ≪≫ₗ
    familyEquiv fun i => (consData N (fun _ : Fin 1 => N') i).CriticalClass,
    TensorProduct.ext' fun v w => ?_⟩
  refine (LinearMap.congr_fun h1 (σ v ⊗ₜ w)).trans (congrArg (familyEquiv _) ?_)
  have h5 : TensorProduct.congr σ (.refl ℤ _) (tensorDifferential (boundary fun _ : Fin 1 => N)
      (degreeInvolution N) (boundary fun _ : Fin 1 => N') (v ⊗ₜ w)) =
      mapOfMatrix N.count (σ v) ⊗ₜ w +
        parityInvolution N.parity (σ v) ⊗ₜ boundary (fun _ : Fin 1 => N') w := by
    simp [tensorDifferential, h3, h4]
  exact h5.symm

/-- **The differential changes the parity of the degree.** -/
theorem Values.boundary_mul_degreeInvolution (V : Values) :
    (boundary fun _ : Fin 1 => N) * degreeInvolution N =
      -(degreeInvolution N * boundary fun _ : Fin 1 => N) := by
  -- the square of the differential of the pair of equal data
  obtain ⟨e, he⟩ := exists_tensor_equiv_chains N N
  have hd (v) : boundary (fun _ : Fin 1 => N) (boundary (fun _ : Fin 1 => N) v) = 0 :=
    LinearMap.congr_fun (V.boundary_comp_boundary _) v
  set d := boundary fun _ : Fin 1 => N
  set ε := degreeInvolution N
  have h1 (z) : tensorDifferential d ε d (tensorDifferential d ε d z) = 0 := by
    have h (z) : boundary (consData N fun _ : Fin 1 => N) (e z) = e (tensorDifferential d ε d z) :=
      LinearMap.congr_fun he z
    refine e.injective ?_
    rw [← h, ← h, map_zero]
    exact LinearMap.congr_fun (V.boundary_comp_boundary _) (e z)
  refine eq_neg_of_add_eq_zero_left (LinearMap.ext fun v => Finsupp.ext fun x => ?_)
  by_contra hx
  replace hx : d (ε v) x + ε (d v) x ≠ 0 := hx
  have h2 (w) : d w = 0 := by
    refine Finsupp.ext fun y => ?_
    have h3 : ((d * ε + ε * d) v) ⊗ₜ[ℤ] d w = 0 := by
      simpa [tensorDifferential, hd, add_tmul, add_comm] using h1 (v ⊗ₜ w)
    simpa [hx] using congrArg (fun z => finsuppTensorFinsupp' ℤ _ _ z (x, y)) h3
  exact hx (by simp [h2])

end FurtherProofs.MonopoleKnot
