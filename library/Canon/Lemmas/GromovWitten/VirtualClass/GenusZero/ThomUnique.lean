/-
The Thom class of a fixed divisor is determined by its absolute class.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.RealMap
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm
import Canon.Lemmas.GromovWitten.VirtualClass.PointThom
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DegreeZero

/-!
# The Thom class of a fixed divisor and its absolute class

By the Thom isomorphism the classes of the degree `2r` of the effective divisors of degree `r`,
relative to those other than a fixed one, are the multiples of the Thom class.  Its absolute class
does not vanish, since its value at the fixed divisor is the product of the weights of the tangent
space there.  So the Thom class is the only relative class with this absolute class.

## Main results

* `GromovWitten.FormSpace.fixedPullback_pointClass`: the value at the fixed divisor.
* `GromovWitten.FormSpace.eq_thomClass_of_forget`: **the Thom class is determined by its absolute
  class**.
-/

open AlgebraicTopology Finset OpenCochains Polynomial StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FormSpace

attribute [local instance] nonzeroSeqAction

/-- **The class of a fixed divisor at this divisor** is the product of the weights of the tangent
space there. -/
theorem fixedPullback_pointClass {F : Type} [TopologicalSpace F] {r : ℕ} {j : Fin (r + 1)}
    (φ : C(F, FormSpace r)) (hφ : ∀ (t : Unit → ℂˣ) y, t • φ y = φ y) (h : ∀ y, φ y = point j) :
    fixedPullback φ hφ (pointClass j) =
      (∏ k ∈ univ.erase j, (((j : ℕ) : ℂ) - (k : ℕ))) • X ^ r := by
  have key (s : Finset (Fin (r + 1))) : fixedPullback φ hφ ((∏ k ∈ s,
      ⟨coeffClass r k, isEvenClass_coeffClass k⟩ :
        evenRing (HomotopyQuotient Unit (FormSpace r)))) =
          (∏ k ∈ s, (((j : ℕ) : ℂ) - (k : ℕ))) • X ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have h1 : fixedPullback φ hφ (coeffClass r k) = (((j : ℕ) : ℂ) - (k : ℕ)) • X := by
        rw [coeffClass_eq, map_sub, map_smul, fixedPullback_borelParameter,
          FixedMaps.fixedPullback_hyperplaneClass φ hφ h, sub_smul]
      rw [prod_insert hk, coe_mul_evenRing, map_mul, ih, h1, prod_insert hk,
        card_insert_of_notMem hk, smul_mul_smul_comm, ← pow_succ']
  have h1 := key (univ.erase j)
  rwa [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1

/-- **The Thom class of a fixed divisor is determined by its absolute class.** -/
theorem eq_thomClass_of_forget {m : ℕ} (j : Fin (m + 1 + 1))
    {τ : relativeCohomology ℂ (HomotopyQuotient Unit (FormSpace (m + 1))) ℂ (offPoint j)
      (2 * (m + 1))}
    (h : ComplexCohomology.of (2 * (m + 1)) (relativeCohomology.forget ℂ _ ℂ _ _ τ) =
      pointClass j) : τ = thomClass j := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _
    ((WeightVector.atlas (chartWeight j)).thomClass ℂ)
  obtain ⟨c, hc⟩ := ((WeightVector.atlas (chartWeight j)).hasThomIso η hη).exists_eq_smul
    (relativeCohomology.map ℂ ℂ (2 * m + 1 + 1) (borelChart j) (mapsTo_borelChart j) τ)
  obtain rfl : τ = c • thomClass j := (bijective_map_borelChart j _).injective (hc.trans (by
    rw [map_smul, map_borelChart_thomClass, ← hη]))
  rw [map_smul, map_smul, of_forget_thomClass] at h
  let φ : C(Unit, FormSpace (m + 1)) := .const _ (point j)
  have hφ (t : Unit → ℂˣ) (y) : t • φ y = φ y := smul_point t j
  have h1 := congrArg (fixedPullback φ hφ) h
  rw [map_smul, fixedPullback_pointClass φ hφ fun _ => rfl, smul_smul] at h1
  have h3 := congrArg (fun P => ComplexCohomology.valueAt () (P.coeff (m + 1))) h1
  simp only [coeff_smul, coeff_X_pow_self, map_smul, valueAt_unit, smul_eq_mul, mul_one] at h3
  rw [mul_eq_right₀ (prod_ne_zero_iff.2 fun k hk h0 => ne_of_mem_erase hk
    (Fin.ext (Nat.cast_injective (sub_eq_zero.1 h0)).symm))] at h3
  rw [h3, one_smul]

end GromovWitten.FormSpace
