import Canon.Lemmas.Soergel.HochschildOperators
import Canon.Lemmas.Soergel.SymmetricBalanced

/-!
# The two actions of a base variable on partial Hochschild cohomology

In the Hochschild cohomology of a Rouquier complex with respect to all variables but those of a
base block, the two actions of the other variables agree, so the sums over the block agree too.
For a block of one strand the two actions of its variable agree.

## Main results

* `FoamCat.lact_eq_ract_rouquierEH`: symmetric polynomials act alike on both sides.
* `FoamCat.sum_hochschildEnd_xl_eq_xr`: on the cohomology for the variables outside `B`, the sum
  over `B` of the left actions is that of the right actions.
* `FoamCat.hochschildEnd_xr_eq_xl`: the case of one variable.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction

variable {k : Type} [CommRing k] {n : ℕ}

/-- A symmetric polynomial acts on the Rouquier complex of a braid word in the normalisation of
Elias and Hogancamp in the same way from both sides. -/
theorem lact_eq_ract_rouquierEH (w : List (Fin (n - 1) × Bool)) {f : MvPolynomial (Fin n) k}
    (hf : f.IsSymmetric) : lact (rouquierEH k n w) f = ract (rouquierEH k n w) f := by
  induction w with
  | nil => exact lact_eq_ract_regular k n f
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · refine lact_eq_ract_tensor (negativeEH k n i) (rouquierEH k n w) f ?_ ih
      unfold negativeEH
      exact lact_eq_ract_cone _ _ _ _ _ f
        (lact_eq_ract_shift k n _ 1 (-1) f (lact_eq_ract_regular k n f))
        (lact_eq_ract_soergel k n i hf)
    · refine lact_eq_ract_tensor (positiveEH k n i) (rouquierEH k n w) f ?_ ih
      unfold positiveEH
      exact lact_eq_ract_cone _ _ _ _ _ f (lact_eq_ract_soergel k n i hf)
        (lact_eq_ract_shift k n _ (-1) 1 f (lact_eq_ract_regular k n f))

variable (M : BimoduleComplex k n) (S B : Finset (Fin n))

/-- If the symmetric polynomials act alike on both sides of `M` and every variable outside `B` is
in `S`, then on the Hochschild cohomology with respect to `S` the sum over `B` of the left
actions equals that of the right actions. -/
theorem sum_hochschildEnd_xl_eq_xr
    (h : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f)
    (hS : ∀ i ∉ B, i ∈ S) :
    ∑ i ∈ B, M.hochschildEnd S ⟨M.xl i, xl_mem_biCentralizer M i⟩ =
      ∑ i ∈ B, M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩ := by
  have h0 : ∑ i, (⟨M.theta i, M.theta_mem_biCentralizer i⟩ : M.biCentralizer) = 0 :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact M.sum_theta_eq_zero h)
  have h1 := congrArg (M.hochschildEnd S) h0
  rw [map_sum, map_zero, ← Finset.sum_add_sum_compl B,
    Finset.sum_eq_zero fun i hi => M.hochschildEnd_theta S (hS i (Finset.mem_compl.mp hi)),
    add_zero] at h1
  have h2 : ∀ i, M.hochschildEnd S ⟨M.theta i, M.theta_mem_biCentralizer i⟩ =
      M.hochschildEnd S ⟨M.xl i, xl_mem_biCentralizer M i⟩ -
        M.hochschildEnd S ⟨M.xr i, xr_mem_biCentralizer M i⟩ := fun i => by
    rw [← map_sub]
    rfl
  simp only [h2, Finset.sum_sub_distrib] at h1
  exact sub_eq_zero.mp h1

/-- The two actions of the one variable that is left out of `S` agree on the Hochschild
cohomology with respect to `S`. -/
theorem hochschildEnd_xr_eq_xl
    (h : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) {r : Fin n}
    (hS : Finset.univ.erase r ⊆ S) :
    M.hochschildEnd S ⟨M.xr r, xr_mem_biCentralizer M r⟩ =
      M.hochschildEnd S ⟨M.xl r, xl_mem_biCentralizer M r⟩ := by
  simpa using (sum_hochschildEnd_xl_eq_xr M S {r} h fun i hi =>
    hS (Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hi, Finset.mem_univ i⟩)).symm

end FoamCat
