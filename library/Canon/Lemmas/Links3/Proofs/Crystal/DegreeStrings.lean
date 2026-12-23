import Canon.Lemmas.Links3.CrystalBase.StringDecomposition
import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraModule
import Canon.Lemmas.Links3.Proofs.Crystal.NegativeStrings
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.StringsModule

/-!
# Strings of a homogeneous vector

The proofs write a vector `x` of degree `ν` of the negative half of a quantum group, or of a highest
weight module, as a sum `∑ m ≤ ν i, θ_i^(m) c_m`, or `∑ m ≤ ν i, F_i^(m) c_m`, with `c_m` of degree
`ν - m α_i` killed by `e'_i`, or by `E_i`. The vectors `c_m` are the terms of the official string
decompositions `Published3.CrystalBase.negStringMap` and `Published3.CrystalBase.stringMap`.

## Main results

* `Published3.Links.DegreeStrings.isString_iff_negStringMap`: the negative half.
* `Published3.Links.DegreeStrings.isString_iff_stringMap`: the highest weight modules.
-/

noncomputable section

open QuantumGroup Finsupp

namespace Published3.Links.DegreeStrings

open CrystalBase

variable {I : Type*} {C : CartanDatum I} {i : I} {ν : I →₀ ℕ}

section Negative

variable {x : Canon.NegativeHalf C.toOther} {c : ℕ → Canon.NegativeHalf C.toOther}

/-- The strings of a vector of the negative half are the terms of its string decomposition. -/
theorem exists_negStringMap_eq (h : Canon.NegativeHalf.IsString i ν x c) :
    ∃ u, negStringMap C i u = LusztigAlgebraB.ofOther C x ∧
      ∀ m, (u m : LusztigAlgebraB C) = LusztigAlgebraB.ofOther C (c m) := by
  let f : ℕ →₀ LinearMap.ker (Canon.NegativeHalf.skewDerivation (D := C.toOther) i) :=
    Finsupp.onFinset (Finset.range (ν i + 1)) (fun m => ⟨c m, h.killed m⟩) fun m hm => by
      by_contra hm'
      exact hm (Subtype.ext (h.eq_zero m (by simpa using hm')))
  refine ⟨NegativeStrings.stringsEquiv C i f, ?_, fun m => rfl⟩
  rw [NegativeStrings.negStringMap_stringsEquiv, Canon.NegativeHalf.dividedPowerEquiv_apply,
    h.sum_eq]
  refine congrArg _ (Finsupp.onFinset_sum _ fun m => ?_)
  simp

/-- **Strings in the negative half.** The vectors `c_m` are the strings of a vector `x` of degree
`ν` exactly when they are the terms of the official string decomposition of `x`. -/
theorem isString_iff_negStringMap :
    Canon.NegativeHalf.IsString i ν x c ↔
      LusztigAlgebraB.ofOther C x ∈ LusztigAlgebraB.weightSpace C ν ∧
        ∃ u, negStringMap C i u = LusztigAlgebraB.ofOther C x ∧
          ∀ m, (u m : LusztigAlgebraB C) = LusztigAlgebraB.ofOther C (c m) := by
  rw [CanonicalBasis.ofOther_mem_weightSpace_iff]
  refine ⟨fun h => ⟨h.mem_weightSpace, exists_negStringMap_eq h⟩, fun ⟨hx, u, hu, hc⟩ => ?_⟩
  obtain ⟨c', h⟩ := Canon.NegativeHalf.exists_isString i hx
  obtain ⟨u', hu', hc'⟩ := exists_negStringMap_eq h
  obtain rfl := (negStringMap_bijective C i).1 (hu.trans hu'.symm)
  obtain rfl : c = c' := funext fun m =>
    (LusztigAlgebraB.ofOther C).injective ((hc m).symm.trans (hc' m))
  exact h

end Negative

section Module

open KashiwaraModule

variable {n : I → ℕ} {x : Canon.QuantumGroup.HighestWeightModule C.toOther n}
  {c : ℕ → Canon.QuantumGroup.HighestWeightModule C.toOther n}
  {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
  [Module (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  (φ : Canon.QuantumGroup.HighestWeightModule C.toOther n ≃ₗ[RatFunc ℚ] W)
  (hE : ∀ i v, φ ((Canon.QuantumGroup.E i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.E (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hF : ∀ i v, φ ((Canon.QuantumGroup.F i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.F (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hK : ∀ i v, φ ((Canon.QuantumGroup.Ki i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i) • φ v)

/-- The weight of the part of degree `ν` of the module, which has the highest weight `n`. -/
abbrev weightOf (C : CartanDatum I) (n : I → ℕ) (ν : I →₀ ℕ) : (I →₀ ℤ) →+ ℤ :=
  C.weight (Canon.QuantumGroup.degreeWeight C.toOther n ν)

include hK in
/-- The vectors of degree `ν` have the weight of this degree. -/
theorem map_mem_weightSpace {v} (hv : v ∈ Canon.QuantumGroup.degreeSpace C.toOther n ν) :
    φ v ∈ weightSpace q (RootDatum.rootLattice C) W (weightOf C n ν) :=
  mem_weightSpace_weight fun i => by
    rw [← hK, Canon.QuantumGroup.mem_weightSpace.1
      (Canon.QuantumGroup.degreeSpace_le_weightSpace C.toOther n ν hv) i, map_smul]
    rfl

include hE hK in
/-- A string is a term of the official decomposition. -/
theorem map_mem_stringTerm (h : Canon.QuantumGroup.IsString i ν x c) (m : ℕ) :
    φ (c m) ∈ stringTerm q (RootDatum.rootLattice C) W i (m, weightOf C n (ν - single i m)) := by
  rcases eq_or_ne (c m) 0 with h0 | h0
  · rw [h0, map_zero]
    exact zero_mem _
  · refine (stringTerm_of_le ?_).ge ⟨?_, map_mem_weightSpace φ hK (h.mem m)⟩
    · rw [show (RootDatum.rootLattice C).root i = single i 1 from rfl, weightOf, CartanDatum.weight,
        liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
      exact mul_le_mul_of_nonneg_left (h.le_weight m h0) (Int.natCast_nonneg _)
    · exact (hE i _).symm.trans ((congrArg φ (h.killed m)).trans (map_zero φ))

include hE hF hK

open scoped Classical in
/-- The strings of a vector are the terms of its official decomposition. -/
theorem exists_stringMap_eq (h : Canon.QuantumGroup.IsString i ν x c) :
    ∃ u, stringMap q (RootDatum.rootLattice C) W i u = φ x ∧
      ∀ m μ, (u (m, μ) : W) = if μ = weightOf C n (ν - single i m) then φ (c m) else 0 := by
  let t (m : ℕ) := DirectSum.lof (RatFunc ℚ) _
    (fun p => stringTerm q (RootDatum.rootLattice C) W i p)
    (m, weightOf C n (ν - single i m)) ⟨φ (c m), map_mem_stringTerm φ hE hK h m⟩
  refine ⟨∑ m ∈ Finset.range (ν i + 1), t m, ?_, fun m μ => ?_⟩
  · rw [map_sum, h.sum_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [stringMap_lof, map_dividedF_smul φ (hF i), dividedPowerB, Ring.inverse_eq_inv', smul_assoc]
  · have ht k : (t k (m, μ) : W) =
        if k = m then if μ = weightOf C n (ν - single i m) then φ (c m) else 0 else 0 := by
      by_cases hk : (m, μ) = (k, weightOf C n (ν - single i k))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [if_pos rfl, if_pos rfl, DirectSum.lof_apply]
      · have h₀ : t k (m, μ) = 0 := DirectSum.of_eq_of_ne _ _ _ hk
        rw [h₀]
        split_ifs with h₁ h₂
        · exact absurd (by rw [h₁, h₂]) hk
        · rfl
        · rfl
    rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_congr rfl fun k _ => ht k, Finset.sum_ite_eq']
    refine ite_eq_left_iff.2 fun hm => ?_
    rw [h.eq_zero m (by simpa using hm), map_zero, ite_self]

open scoped Classical in
/-- **Strings in a highest weight module.** Let `φ` be an isomorphism of the module onto a module
over the official quantum group. The vectors `c_m` are the strings of a vector `x` of degree `ν`
exactly when the term of a pair `(m, μ)` of the official string decomposition of `φ x` is `φ c_m`
for the weight `μ` of the degree `ν - m α_i`, and zero for the other weights. -/
theorem isString_iff_stringMap :
    Canon.QuantumGroup.IsString i ν x c ↔
      x ∈ Canon.QuantumGroup.degreeSpace C.toOther n ν ∧
        ∃ u, stringMap q (RootDatum.rootLattice C) W i u = φ x ∧
          ∀ m μ, (u (m, μ) : W) = if μ = weightOf C n (ν - single i m) then φ (c m) else 0 := by
  have hV := Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther n
  refine ⟨fun h => ⟨h.mem_degreeSpace, exists_stringMap_eq φ hE hF hK h⟩, fun ⟨hx, u, hu, hc⟩ => ?_⟩
  obtain ⟨c', h⟩ := Canon.QuantumGroup.exists_isString i hx
  obtain ⟨u', hu', hc'⟩ := exists_stringMap_eq φ hE hF hK h
  obtain rfl := (stringMap_bijective mk0_X_zpow_ne_one i (isTypeOne φ hK hV)
    (exists_pow_smul_eq_zero φ (hE i) fun v => (hV.2 i v).1)
    (exists_pow_smul_eq_zero φ (hF i) fun v => (hV.2 i v).2)).1 (hu.trans hu'.symm)
  obtain rfl : c = c' := funext fun m => φ.injective <| by
    have := (hc m (weightOf C n (ν - single i m))).symm.trans (hc' m _)
    rwa [if_pos rfl, if_pos rfl] at this
  exact h

end Module

end Published3.Links.DegreeStrings
