/-
The virtual class of the maps of genus zero and degree one.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPushforward
import Canon.Lemmas.GromovWitten.VirtualClass.CharacterProduct
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral

/-!
# Maps of degree one

Up to isomorphism there is one stable map of genus zero and degree one to the sphere, and the
virtual class is the class of this point.

## Main results

* `GromovWitten.FixedMaps.subsingleton_moduli_one`
* `GromovWitten.FixedMaps.IsVirtualClass.apply_eq_integral_of_degree_one`
-/

open AlgebraicTopology Set StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

/-- Up to isomorphism there is one map of genus zero and degree one. -/
theorem subsingleton_moduli_one : Subsingleton (StableMap.Moduli 0 0 1) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨f', rfl⟩ := Quotient.exists_rep y
  obtain ⟨q, hq, h⟩ := StableMap.exists_common_isRegularValue f f'
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve one_pos hq fun i => (h i).1
  obtain ⟨C', hC'⟩ := f'.exists_isFibreCurve one_pos hq fun i => (h i).2
  have := subsingleton_moduli_zero_three
  exact hC.toModuli_eq hq one_pos hC' (Subsingleton.elim (α := StableNodalCurve.Moduli 0 3) _ _)

/-- **The virtual class of the maps of degree one** is the class of a point. -/
theorem IsVirtualClass.apply_eq_integral_of_degree_one {hd : 0 < 1}
    [CompactSpace (StableMap.SmallModuli 0 0 1)] [T2Space (StableMap.SmallModuli 0 0 1)]
    {chart : StableMap.Moduli 0 0 1 → OrbifoldChart 0 (StableMap.Moduli 0 0 1)}
    (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart) (p : StableMap.Moduli 0 0 1)
    {c : MapCohomology 0 1 →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : IsVirtualClass hd c)
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 1)) ℂ 0) :
    c (ComplexCohomology.of 0 x) = LaurentPolynomial.C
      ((hM.mapHomeomorph (StableMap.toSmallModuli 0 0 1)).integral
        (ComplexCohomology.pullback (atBasic _) (ComplexCohomology.of 0 x))) := by
  have := subsingleton_moduli_one
  have : Subsingleton (StableMap.SmallModuli 0 0 1) :=
    (StableMap.toSmallModuli 0 0 1).symm.injective.subsingleton
  have : PathConnectedSpace (StableMap.SmallModuli 0 0 1) :=
    ⟨⟨StableMap.toSmallModuli 0 0 1 p⟩, fun x y => Subsingleton.elim x y ▸ Joined.refl x⟩
  have h1 := hc.apply_hyperplaneClass_pow (r := 0) (hr := rfl) le_rfl
  rw [pow_zero, map_one, if_pos rfl] at h1
  obtain ⟨-, h2⟩ := StableMap.Moduli.finsum_inv_cardAut (g := 0) hd (B := 0) Multiset.nodup_zero rfl
  have hp : {x : StableMap.Moduli 0 0 1 | x.branchPoints = 0} = {p} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun _ _ => Subsingleton.elim _ _⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep p
    exact Multiset.card_eq_zero.1 (Nat.add_right_cancel (f.card_branchPoints hd))
  rw [hp, finsum_mem_singleton] at h2
  have h3 : (hM.mapHomeomorph (StableMap.toSmallModuli 0 0 1)).integral 1 =
      ((factorisations (fun _ : Fin 1 => 1) 0).ncard / Nat.factorial 1 : ℂ) := by
    rw [eq_inv_of_mul_eq_one_left ((hM.mapHomeomorph
      (StableMap.toSmallModuli 0 0 1)).integral_one_mul_weight (StableMap.toSmallModuli 0 0 1 p)),
      Function.comp_apply, Homeomorph.symm_apply_apply]
    simpa using congrArg (Rat.cast (K := ℂ)) h2
  obtain ⟨a, rfl⟩ := exists_eq_smul_one_of_pathConnectedSpace x
  have h4 : ComplexCohomology.of 0 (a • GradedMonoid.GOne.one) = a • (1 : MapCohomology 0 1) :=
    map_smul _ _ _
  rw [h4, map_smul c, h1, map_smul, map_smul, map_one (ComplexCohomology.pullback _), h3,
    smul_eq_mul, map_mul, LaurentPolynomial.smul_eq_C_mul]

end GromovWitten.FixedMaps
