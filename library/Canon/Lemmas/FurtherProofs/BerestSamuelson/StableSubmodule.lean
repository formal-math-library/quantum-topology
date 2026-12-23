/-
Stable submodules of modules over the symmetric part of the quantum torus.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.AffineHecke
import Canon.Lemmas.FurtherProofs.BerestSamuelson.LocalizationInjective

/-!
# The operator `T₀` on stable submodules

Let the symmetric part of the quantum torus, at a parameter that is no root of unity, act on a
module `N` that is finite over the polynomials in the threaded element `(1, 0)_T`.  Every such
module is without torsion over these polynomials, and so is its quotient by a stable submodule.
Hence the divisibility that makes `T₀` act on the nonsymmetric module of `N` passes to every module
that embeds in `N`.

## Main results

* `DAHA.RankOne.eq_zero_of_aeval_meridian`: no torsion.
* `DAHA.RankOne.mem_range_of_aeval_meridian`: no torsion in the quotient by a stable submodule.
* `DAHA.RankOne.finite_meridian_of_injective`: finiteness of a stable submodule.
* `DAHA.RankOne.exists_denominator_of_injective`: the divisibility for a stable submodule.
-/

open Skein Polynomial

noncomputable section

namespace DAHA.RankOne

section Intertwine

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A linear map that intertwines two operators is linear over the polynomials in them. -/
def aevalMap {x : Module.End k V} {y : Module.End k W} (f : V →ₗ[k] W)
    (hf : ∀ v, f (x v) = y (f v)) : Module.AEval' x →ₗ[k[X]] Module.AEval' y :=
  LinearMap.ofAEval x ((Module.AEval'.of y).toLinearMap ∘ₗ f) fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact (congrArg (Module.AEval'.of y) (hf v)).trans (Module.AEval.X_smul_of y (f v)).symm

/-- A linear map that intertwines two operators intertwines the polynomials in them. -/
theorem map_aeval_apply {x : Module.End k V} {y : Module.End k W} (f : V →ₗ[k] W)
    (hf : ∀ v, f (x v) = y (f v)) (p : k[X]) (v : V) : f (aeval x p v) = aeval y p (f v) :=
  (aevalMap f hf).map_smul p (Module.AEval'.of x v)

end Intertwine

variable {A : ℂˣ} {N N' : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
  (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ N)

/-- **No torsion.**  In a module finite over the polynomials in `(1, 0)_T` only zero is killed by a
nonzero one of them. -/
theorem eq_zero_of_aeval_meridian (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hfin : Module.Finite ℂ[X] (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0)))))
    {p : ℂ[X]} (hp : p ≠ 0) {v : N}
    (hv : aeval (ρ (QuantumTorus.threaded A detForm (1, 0))) p v = 0) : v = 0 := by
  obtain ⟨hinj, -, heq⟩ := isNonsymmetricModule_inducedModule ρ
  have := finite_aeval_inducedModule ρ (hA 4 (by norm_num)) hfin
  set τ := TorusRep.ofModule A (InducedModule ρ)
  have hx : ∀ n, toInducedModule ρ (ρ (QuantumTorus.threaded A detForm (1, 0)) n) =
      τ.symm 1 0 (toInducedModule ρ n) := fun n => by
    rw [heq, TorusRep.ofModule_symm_apply, mul_zero, zpow_zero, Units.val_one, one_smul]
  have hsymm : τ.symm 1 0 = (τ.X : Module.End ℂ (InducedModule ρ)) + ↑τ.X⁻¹ := by
    simp [TorusRep.symm, TorusRep.mono]
  have hq0 : ((A : ℂ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 A.ne_zero)
  refine hinj ((eq_zero_of_aeval_eq_zero τ.X τ.Y (q := ((A : ℂ) ^ 2)⁻¹) (fun n hn h => ?_) hq0
    ?_ hp ?_).trans (map_zero _).symm)
  · rw [inv_pow, inv_eq_one, ← pow_mul] at h
    exact hA _ (by omega) h
  · rw [τ.X_mul_Y, inv_smul_smul₀ (pow_ne_zero 2 A.ne_zero)]
  · rw [← hsymm, ← map_aeval_apply _ hx, hv, map_zero]

variable {ρ} {ρ' : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ N'}
  {j : N' →ₗ[ℂ] N} (hj : ∀ w v, j (ρ' w v) = ρ w (j v))
include hj

/-- **No torsion in the quotient** of such a module by a stable submodule. -/
theorem mem_range_of_aeval_meridian (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hfin : Module.Finite ℂ[X] (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0)))))
    {p : ℂ[X]} (hp : p ≠ 0) {v : N}
    (hv : aeval (ρ (QuantumTorus.threaded A detForm (1, 0))) p v ∈ LinearMap.range j) :
    v ∈ LinearMap.range j := by
  set W := LinearMap.range j
  have hW : ∀ w, W ≤ W.comap (ρ w) := by
    rintro w _ ⟨v, rfl⟩
    exact ⟨ρ' w v, hj w v⟩
  let σ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (N ⧸ W) :=
    AlgHom.ofLinearMap
      { toFun := fun w => W.mapQ W (ρ w) (hW w)
        map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
        map_smul' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }
      (Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp))
      fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
  have hσ : ∀ v, W.mkQ (ρ (QuantumTorus.threaded A detForm (1, 0)) v) =
      σ (QuantumTorus.threaded A detForm (1, 0)) (W.mkQ v) := fun v => rfl
  have hfin' : Module.Finite ℂ[X]
      (Module.AEval' (σ (QuantumTorus.threaded A detForm (1, 0)))) :=
    Module.Finite.of_surjective (aevalMap W.mkQ hσ) W.mkQ_surjective
  have h := eq_zero_of_aeval_meridian σ hA hfin' hp (v := W.mkQ v) (by
    rw [← map_aeval_apply _ hσ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv)
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h

/-- A module that embeds in one finite over the polynomials in `(1, 0)_T` is finite, too. -/
theorem finite_meridian_of_injective (hj' : Function.Injective j)
    (hfin : Module.Finite ℂ[X] (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0))))) :
    Module.Finite ℂ[X] (Module.AEval' (ρ' (QuantumTorus.threaded A detForm (1, 0)))) :=
  Module.Finite.of_injective (aevalMap j (hj _)) hj'

/-- **The divisibility by the denominator of `T₀` passes to stable submodules.** -/
theorem exists_denominator_of_injective (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hj' : Function.Injective j)
    (hfin : Module.Finite ℂ[X] (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0)))))
    (hD : ∀ w : N, ∃ u : N, ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded A detForm (1, 0))
          (ρ (QuantumTorus.threaded A detForm (1, 0)) u) =
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, -1)) w) (w : N') :
    ∃ u : N', ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ' (QuantumTorus.threaded A detForm (1, 0))
          (ρ' (QuantumTorus.threaded A detForm (1, 0)) u) =
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ' (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ' (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ' (QuantumTorus.threaded A detForm (1, -1)) w := by
  obtain ⟨u, hu⟩ := hD (j w)
  obtain ⟨u, rfl⟩ := mem_range_of_aeval_meridian hj hA hfin (v := u)
    (p := Polynomial.C ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) - Polynomial.X ^ 2)
    (fun h => by
      have h2 := congrArg (fun f : ℂ[X] => f.coeff 2) h
      rw [coeff_sub, coeff_C_succ, coeff_X_pow_self, coeff_zero] at h2
      norm_num at h2)
    ⟨(((A⁻¹ : ℂˣ) : ℂ) - A) • ρ' (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ' (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ' (QuantumTorus.threaded A detForm (1, -1)) w, by
      rw [map_sub (aeval _), aeval_C, map_pow, aeval_X, LinearMap.sub_apply,
        Module.algebraMap_end_apply, pow_two (ρ _), Module.End.mul_apply, hu]
      simp only [map_sub, map_add, map_smul, hj]⟩
  refine ⟨u, hj' ?_⟩
  simp only [map_sub, map_add, map_smul, hj]
  exact hu

omit hj in
/-- **The nonsymmetric module of a cyclic submodule.**  In a module finite over the polynomials in
`(1, 0)_T` that has the divisibility by the denominator of `T₀`, take the submodule generated by a
vector.  Its nonsymmetric module is free over the Laurent polynomials in `X`, embeds in its
localisation, and is kept there by the deformed algebras of all parameters. -/
theorem exists_cyclic_deformation (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    (hfin : Module.Finite ℂ[X] (Module.AEval' (ρ (QuantumTorus.threaded A detForm (1, 0)))))
    (hD : ∀ w : N, ∃ u : N, ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded A detForm (1, 0))
          (ρ (QuantumTorus.threaded A detForm (1, 0)) u) =
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, -1)) w) (v₀ : N) :
    ∃ (W : Submodule ℂ N)
      (σ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ W),
      (∀ v, v ∈ W ↔ ∃ w, ρ w v₀ = v) ∧ (∀ w v, (σ w v : N) = ρ w v) ∧
      IsNonsymmetricModule σ (toInducedModule σ) ∧ IsFreeOverX A (InducedModule σ) ∧
      Function.Injective (β := LocalizedInducedModule σ) (localizationMap A (InducedModule σ)) ∧
      (∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule σ, ∃ y,
        a • localizationMap A (InducedModule σ) x = localizationMap A (InducedModule σ) y) ∧
      ∀ x : InducedModule σ, ∃ y,
        (1 - s A * Y A) • x = (1 - (A : ℂ) ^ 2 • DAHA.RankOne.X A ^ 2) • y := by
  let W : Submodule ℂ N := LinearMap.range (LinearMap.applyₗ v₀ ∘ₗ ρ.toLinearMap)
  have hW : ∀ w, ∀ v ∈ W, ρ w v ∈ W := by
    rintro w _ ⟨w', rfl⟩
    exact ⟨w * w', by simp⟩
  let σ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ W :=
    AlgHom.ofLinearMap
      { toFun := fun w => (ρ w).restrict (hW w)
        map_add' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp)
        map_smul' := fun a b => LinearMap.ext fun v => Subtype.ext (by simp) }
      (LinearMap.ext fun v => Subtype.ext (by simp))
      fun a b => LinearMap.ext fun v => Subtype.ext (by simp)
  have hσ : ∀ w v, W.subtype (σ w v) = ρ w (W.subtype v) := fun w v => rfl
  have hfin' := finite_meridian_of_injective hσ W.injective_subtype hfin
  have hdiv := mem_divisibleVectors_inducedModule σ (hA 4 (by norm_num))
    (exists_denominator_of_injective hσ hA W.injective_subtype hfin hD)
  exact ⟨W, σ, fun v => Iff.rfl, hσ, isNonsymmetricModule_inducedModule σ,
    isFreeOverX_of_finite σ hA hfin', injective_localizationMap_of_finite σ hA hfin',
    fun t₁ t₂ a ha => exists_smul_of_mem_deformedAlgebra t₁ t₂
      (fun x => exists_smul_eq_of_mem_divisibleVectors t₁ t₂ (hdiv x)) ha,
    fun x => exists_sub_smul_eq_of_mem_divisibleVectors (hdiv x)⟩

end DAHA.RankOne

end
