/-
The weight spaces of the negative part of a quantum group.
-/
import Canon.Published3.CrystalBase.WeightPart
import Canon.Lemmas.Crystal.CrystalBasisString
import Canon.Lemmas.QuantumGroup.LusztigTwisted
import Canon.Lemmas.StandardForms.CanonicalBasis.CrystalPresentation.NegPart
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Weight spaces of the negative part

* `Published3.CrystalBase.iSupIndep_negWeightPart`, `Published3.CrystalBase.iSup_negWeightPart`: the
  negative part is the direct sum of its weight spaces.
* `Published3.CrystalBase.mem_negWeightPart_iff`: the weight space at `μ` consists of the elements
  `x` with `q^h x q^(-h) = q^⟨h, μ⟩ x` for all `h`.
-/

namespace Published3.CrystalBase

open QuantumGroup StandardForms.CanonicalBasis.CrystalPresentation

variable {I : Type*} (C : CartanDatum I) {P : Type*} [AddCommGroup P] (α : I → P)

/-- The weight spaces of the negative part are independent. -/
theorem iSupIndep_negWeightPart : iSupIndep (negWeightPart C α) := by
  intro μ
  have h := (LusztigAlgebraB.iSupIndep_weightSpace C).disjoint_biSup_biSup
    (disjoint_compl_right (a := {ν : I →₀ ℕ | μ = -ν.sum fun i n => n • α i}))
  refine h.mono_right (iSup₂_le fun μ' hμ' => iSup₂_le fun ν hν => ?_)
  exact le_iSup₂_of_le ν (fun hμ => hμ' (hν.trans (Eq.symm hμ))) le_rfl

/-- The negative part is the sum of its weight spaces. -/
theorem iSup_negWeightPart : ⨆ μ, negWeightPart C α μ = ⊤ := by
  rw [eq_top_iff, ← LusztigAlgebraB.iSup_weightSpace C]
  exact iSup_le fun ν => le_iSup_of_le _ (le_iSup₂_of_le ν rfl le_rfl)

variable {C α} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- On an element `x` of weight `μ` the torus acts by `q^h x = q^⟨h, μ⟩ x q^h`. -/
theorem K_mul_toNeg_of_mem (b : Λ →+ P →+ ℤ) (hb : ∀ h i, b h (α i) = R.pairing i h) {μ : P}
    {x : LusztigAlgebraB C} (hx : x ∈ negWeightPart C α μ) (h : Λ) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R h * toNeg R x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ b h μ : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • (toNeg R x *
          Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R h) := by
  let u : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R := Uq.K _ _ R h
  suffices hle : negWeightPart C α μ ≤ LinearMap.eqLocus
      (LinearMap.mulLeft (RatFunc ℚ) u ∘ₗ (toNeg R).toLinearMap)
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ b h μ : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • LinearMap.mulRight (RatFunc ℚ) u ∘ₗ (toNeg R).toLinearMap) from hle hx
  refine iSup₂_le fun ν hν y hy => (K_mul_toNeg R h hy).trans ?_
  have hμ : b h μ = -ν.sum fun j k => (k : ℤ) * R.pairing j h := by
    rw [hν, map_neg, Finsupp.sum, map_sum, Finsupp.sum]
    simp only [map_nsmul, hb, nsmul_eq_mul]
  rw [hμ]
  rfl

/-- **The weight spaces by the action of the torus.**  Let the torus be a group `Λ` with a pairing
with `P` that separates the points of `P`.  The weight space at `μ` consists of the elements `x`
with `q^h x = q^⟨h, μ⟩ x q^h` for all `h` in `Λ`. -/
theorem mem_negWeightPart_iff (b : Λ →+ P →+ ℤ) (hb : ∀ h i, b h (α i) = R.pairing i h)
    (hsep : ∀ y : P, (∀ h, b h y = 0) → y = 0) {μ : P} {x : LusztigAlgebraB C} :
    x ∈ negWeightPart C α μ ↔ ∀ h : Λ,
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R h * toNeg R x =
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ b h μ : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) • (toNeg R x *
            Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R h) := by
  classical
  refine ⟨K_mul_toNeg_of_mem R b hb, fun hx => ?_⟩
  have hint : DirectSum.IsInternal (negWeightPart C α) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_negWeightPart C α, iSup_negWeightPart C α⟩
  obtain ⟨y, rfl⟩ := hint.2 x
  have key (h : Λ) (lam : P) :
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ b h lam : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) - (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ b h μ :
          (RatFunc ℚ)ˣ) : RatFunc ℚ)) • y lam = 0 := by
    let u : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R := Uq.K _ _ R h
    let c : P → RatFunc ℚ := fun lam =>
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ b h lam : (RatFunc ℚ)ˣ) : RatFunc ℚ)
    let T : (DirectSum P fun lam => negWeightPart C α lam) →ₗ[RatFunc ℚ]
        DirectSum P fun lam => negWeightPart C α lam :=
      DirectSum.lmap fun lam => (c lam - c μ) • LinearMap.id
    let S := DirectSum.coeLinearMap (negWeightPart C α)
    have hT : LinearMap.mulRight (RatFunc ℚ) u ∘ₗ (toNeg R).toLinearMap ∘ₗ S ∘ₗ T =
        LinearMap.mulLeft (RatFunc ℚ) u ∘ₗ (toNeg R).toLinearMap ∘ₗ S -
          c μ • LinearMap.mulRight (RatFunc ℚ) u ∘ₗ (toNeg R).toLinearMap ∘ₗ S := by
      refine DirectSum.linearMap_ext _ fun lam => LinearMap.ext fun z => ?_
      have hz : u * toNeg R z = c lam • (toNeg R z * u) := K_mul_toNeg_of_mem R b hb z.2 h
      have hTz : T (DirectSum.lof _ _ _ lam z) =
          DirectSum.lof _ _ _ lam ((c lam - c μ) • z) := DirectSum.lmap_lof _ _ _
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, hTz, S,
        DirectSum.coeLinearMap_lof, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, hz, sub_smul, map_sub, map_smul]
    have h1 : toNeg R (S (T y)) * u = 0 := by
      refine (LinearMap.congr_fun hT y).trans (sub_eq_zero.mpr (hx h))
    have h2 : toNeg R (S (T y)) = 0 := by
      rw [← mul_one (toNeg R (S (T y))), ← Uq.K_mul_K_neg (R := R) h, ← mul_assoc, h1, zero_mul]
    have h3 : T y = 0 := hint.1 ((toNeg_injective R (h2.trans (map_zero _).symm)).trans
      (map_zero _).symm)
    exact DFunLike.congr_fun h3 lam
  have hy (lam : P) (hne : lam ≠ μ) : y lam = 0 := by
    by_contra h0
    refine hne (sub_eq_zero.mp (hsep _ fun h => ?_))
    have h1 := Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp (key h lam)).resolve_right h0))
    by_contra h2
    refine mk0_X_zpow_ne_one (b h (lam - μ)) h2 ?_
    rw [map_sub, zpow_sub, h1, mul_inv_cancel]
  rw [show y = DirectSum.of (fun lam => negWeightPart C α lam) μ (y μ) from
    DFinsupp.ext fun lam => ?_, DirectSum.coeAddMonoidHom_of]
  · exact (y μ).2
  · rcases eq_or_ne lam μ with rfl | hne
    · rw [DirectSum.of_eq_same]
    · rw [hy lam hne, DirectSum.of_eq_of_ne _ _ _ hne]

end Published3.CrystalBase
