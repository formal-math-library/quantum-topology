/-
Prefundamental modules do not depend on their point up to the weight spaces.
-/
import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Prefundamental.Family
import Canon.Lemmas.GarsideBaxter.Prefundamental.Offsets
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.GarsideBaxter.QChar.Subquotient

/-!
# Translating the points of prefundamental modules

The grading automorphism `τ_t` of the Borel algebra fixes the `k_i` and the `e_i` and multiplies
`φ^+_{i,m}` by `t ^ m`.  Hence the pullback of `L(Ψ)` is `L(Ψ(tz))` with the same weight spaces,
and the character of a prefundamental module does not depend on its point.

## Main statements

* `GarsideBaxter.Prefundamental.exists_translation`.
* `GarsideBaxter.Prefundamental.finrank_weightSpace_eq_of_rescale`.
* `GarsideBaxter.Prefundamental.character_eq_of_prefundamental`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight prefundamentalLWeight)
open GarsideBaxter.Borel (scaleBorel coe_scaleBorel scaleLoop_k scaleLoop_x scaleLoop_phi)
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] in
/-- Translating the points rescales the family. -/
theorem rescale_familyLWeight (i j : I) (ρ σ t : ℂ) :
    PowerSeries.rescale t (familyLWeight i ρ σ j) = familyLWeight i (ρ * t) (σ * t) j := by
  rcases eq_or_ne j i with rfl | h
  · simp only [familyLWeight, Function.update_self, map_mul, map_sub, map_one, rescale_C,
      PowerSeries.rescale_X, mul_assoc]
    congr 1
    ext n
    simp [PowerSeries.coeff_rescale, mul_pow, mul_comm]
  · simp [familyLWeight, Function.update_of_ne h]

/-- **Translation**: `L(Ψ(tz))` has the weight spaces of `L(Ψ)`. -/
theorem exists_translation (t : ℂˣ) {L : ModuleCat.{0} (borel C q)} {Ψ : I → PowerSeries ℂ}
    (hL : IsSimpleOfLWeight C q L Ψ) :
    ∃ (L' : ModuleCat.{0} (borel C q)) (e : L ≃ₗ[ℂ] L'),
      IsSimpleOfLWeight C q L' (fun j => PowerSeries.rescale (t : ℂ) (Ψ j)) ∧
        ∀ ω, (QuantumAffine.Borel.weightSpace C q L ω).map (e : L →ₗ[ℂ] L') =
          QuantumAffine.Borel.weightSpace C q L' ω := by
  let τ : borel C q ≃ₐ[ℂ] borel C q := scaleBorel t
  let L' : ModuleCat.{0} (borel C q) :=
    letI inst : Module (borel C q) L := Module.compHom L τ.toAlgHom.toRingHom
    @ModuleCat.of _ _ L _ inst
  let e : L ≃ₗ[ℂ] L' :=
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        change algebraMap ℂ (borel C q) c • v = τ (algebraMap ℂ (borel C q) c) • v
        rw [AlgEquiv.commutes] }
  have he : ∀ (b : borel C q) (v : L), b • e v = e (τ b • v) := fun _ _ => rfl
  have hk : ∀ i, τ (QuantumAffine.Borel.k C q 1 i) = QuantumAffine.Borel.k C q 1 i := fun i =>
    Subtype.ext (scaleLoop_k t 1 i)
  have := Borel.nontrivial_of_isSimpleOfLWeight hL
  obtain ⟨hs, hh⟩ := hL
  obtain ⟨v, hv0, hspan, hev, hφ⟩ := Borel.exists_generator hh
  refine ⟨L', e, ⟨?_, Borel.isHighestLWeight_of_generator (v := e v) (e.map_ne_zero_iff.2 hv0) ?_
    (fun i => ?_) fun i m => ?_⟩, fun ω => ?_⟩
  · obtain ⟨hnt, hsurj⟩ := isSimpleModule_iff_toSpanSingleton_surjective.1 hs
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 
      ⟨e.symm.toEquiv.nontrivial, fun w hw y => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨b, hb⟩ := hsurj w (fun h => hw (by rw [h, map_zero])) y
    exact ⟨τ.symm b, by
      rw [LinearMap.toSpanSingleton_apply, he, τ.apply_symm_apply]
      exact congrArg e hb⟩
  · refine eq_top_iff.2 fun w _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : w ∈ Submodule.span (borel C q) {v})
    exact ⟨τ.symm b, by rw [he, τ.apply_symm_apply, hb]⟩
  · rw [he, show τ (QuantumAffine.Borel.e C q i) = QuantumAffine.Borel.e C q i from
      Subtype.ext (by
        change Borel.scaleLoop C q t (toLoop C q (x C q 1 i 0)) = toLoop C q (x C q 1 i 0)
        rw [scaleLoop_x, zpow_zero, Units.val_one, one_smul]), hev, map_zero]
  · obtain ⟨hm, hval⟩ := hφ i m
    refine ⟨hm, ?_⟩
    rw [he, show τ ⟨_, hm⟩ = ((t : ℂ) ^ m) • (⟨_, hm⟩ : borel C q) from Subtype.ext (by
        change Borel.scaleLoop C q t (toLoop C q (phi C q 1 i (m : ℤ))) = _
        rw [scaleLoop_phi, zpow_natCast, Units.val_pow_eq_pow_val]
        rfl),
      smul_assoc, hval, PowerSeries.coeff_rescale, smul_smul, map_smul]
  · ext w
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [Submodule.mem_map_equiv, e.symm_apply_apply, QChar.mem_weightSpace, QChar.mem_weightSpace]
    refine forall_congr' fun i => ?_
    rw [he, hk, ← map_smul e, e.injective.eq_iff]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Rescaled highest ℓ-weights give weight spaces of the same dimensions.** -/
theorem finrank_weightSpace_eq_of_rescale (t : ℂˣ) {Ψ Ψ' : I → PowerSeries ℂ}
    (hΨ : ∀ j, Ψ' j = PowerSeries.rescale (t : ℂ) (Ψ j))
    {L L' : ModuleCat.{0} (borel C q)} (hL : IsSimpleOfLWeight C q L Ψ)
    (hL' : IsSimpleOfLWeight C q L' Ψ') (ω : I → ℂˣ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q L' ω) =
      finrank ℂ (QuantumAffine.Borel.weightSpace C q L ω) := by
  obtain ⟨M, e, hM, he⟩ := exists_translation t hL
  rw [← funext hΨ] at hM
  obtain ⟨f⟩ := GarsideBaxter.Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq hM hL'
  have h := QChar.map_weightSpace_of_injective (f := f.toLinearMap) f.injective ω
  rw [LinearMap.range_eq_top.2 (show Function.Surjective (f.toLinearMap.restrictScalars ℂ) from
    f.surjective), inf_top_eq] at h
  rw [← h, show (f.toLinearMap.restrictScalars ℂ) = (f.restrictScalars ℂ : M →ₗ[ℂ] L') from rfl,
    LinearEquiv.finrank_map_eq, ← he ω, LinearEquiv.finrank_map_eq]

variable {i : I} {a b : ℂˣ} {s : ℤˣ} {L L' : ModuleCat.{0} (borel C q)}
  (hL : IsSimpleOfLWeight C q L (prefundamentalLWeight i a s))
  (hL' : IsSimpleOfLWeight C q L' (prefundamentalLWeight i b s))
include hL hL'

/-- The dimensions of the weight spaces do not depend on the point. -/
theorem finrank_weightSpace_eq_of_prefundamental (ω : I → ℂˣ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q L' ω) =
      finrank ℂ (QuantumAffine.Borel.weightSpace C q L ω) := by
  refine finrank_weightSpace_eq_of_rescale hC hind hq (a⁻¹ * b) (fun j => ?_) hL hL' ω
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [← familyLWeight_zero_left, ← familyLWeight_zero_left, rescale_familyLWeight, zero_mul,
      ← Units.val_mul, mul_inv_cancel_left]
  · rw [← familyLWeight_zero_right, ← familyLWeight_zero_right, rescale_familyLWeight, zero_mul,
      ← Units.val_mul, mul_inv_cancel_left]

/-- **The character of a prefundamental module does not depend on its point.** -/
theorem character_eq_of_prefundamental :
    GarsideBaxter.Borel.character C q L' = GarsideBaxter.Borel.character C q L :=
  funext fun ω => congrArg Nat.cast
    (finrank_weightSpace_eq_of_prefundamental hC hind hq hL hL' ω)

end GarsideBaxter.Prefundamental
