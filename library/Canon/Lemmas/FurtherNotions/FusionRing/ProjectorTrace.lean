/-
The traces of the projectors of the Verlinde algebra.
-/
import Canon.Lemmas.Verlinde.GrothendieckRing

/-!
# The projectors of the Verlinde algebra

The trace of the Verlinde algebra gives for the class of a representation the multiplicity of the
vacuum in it.  Its values at the projectors are the numbers `Verlinde.projectorTrace`.

## Main results

* `FurtherNotions.FusionRing.apply_projector_eq_projectorTrace_iff`
-/

open QuantumGroup Verlinde

namespace FurtherNotions.FusionRing

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A projector is a combination of the classes, in which the class of the vacuum has the value of
`Verlinde.projectorTrace` as coefficient. -/
private theorem exists_sum_mul_simpleClass (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {k : ℕ}
    (σ : {σ // σ ∈ levelWeights C k}) :
    ∃ c : {σ // σ ∈ levelWeights C k} → ℂ,
      ∑ x, c x * (if x.1 = 0 then 1 else 0) = projectorTrace C k σ ∧
      ∀ τ, ∑ x, c x * simpleClass C k x.1 τ = if τ = σ then 1 else 0 := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  let e : {σ // σ ∈ levelWeights C k} ≃ {σ // σ ∈ levelWeights C' k} :=
    Equiv.subtypeEquivRight fun σ => by rw [hm.levelWeights_eq]
  have hσ : (projectorTrace C k σ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (LevelWeights.projectorTrace_pos C k σ.2).ne'
  refine ⟨fun x => projectorTrace C k σ * conjClass C' k (e x).1 (e σ), ?_, fun τ => ?_⟩
  · rw [Finset.sum_eq_single (e.symm ⟨0, zero_mem_levelWeights hs⟩) (fun x _ hx => ?_)
      fun h => absurd (Finset.mem_univ _) h]
    · have h : conjClass C' k 0 (e σ) = 1 := congrFun (conjClass_zero hs) (e σ)
      exact (congrArg _ (if_pos rfl)).trans ((mul_one _).trans ((congrArg _ h).trans (mul_one _)))
    · rw [if_neg fun h => hx (e.symm_apply_eq.2 (Subtype.ext h.symm)).symm, mul_zero]
  · have h1 := sum_conjClass_mul_simpleClass hs (e σ) (e τ)
    rw [← e.sum_comp] at h1
    calc ∑ x, projectorTrace C k σ * conjClass C' k (e x).1 (e σ) * simpleClass C k x.1 τ
        = projectorTrace C k σ *
            ∑ x, conjClass C' k (e x).1 (e σ) * simpleClass C' k (e x).1 (e τ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).trans ?_
          exact congrArg _ (congrArg _ (hm.simpleClass_eq k x.1 τ (e τ) rfl).symm)
      _ = if τ = σ then 1 else 0 := by
          rw [h1, hm.projectorTrace_eq]
          rcases eq_or_ne τ σ with rfl | h
          · rw [if_pos rfl, if_pos rfl]
            exact mul_inv_cancel₀ hσ
          · rw [if_neg h, if_neg (e.injective.ne h.symm), mul_zero]

/-- The trace of a projector of the Verlinde algebra is the value of the linear form that gives for
the class of a representation the multiplicity of the vacuum in it. -/
theorem apply_projector_eq_projectorTrace_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (k : ℕ) (tr : ({σ // σ ∈ levelWeights C k} → ℂ) →ₗ[ℂ] ℂ) :
    (∀ σ, tr (Pi.single σ 1) = projectorTrace C k σ) ↔
      ∀ x ∈ levelWeights C k, tr (fun σ => simpleClass C k x σ) = if x = 0 then 1 else 0 := by
  have hsum (f : {σ // σ ∈ levelWeights C k} → ℂ) : tr f = ∑ σ, f σ * tr (Pi.single σ 1) := by
    conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext τ
    simp [Pi.single_apply]
  constructor
  · intro h x hx
    rw [← counit_simpleClass hC hI hx, LevelWeights.counit_eq_sum, hsum]
    exact Finset.sum_congr rfl fun σ _ => by rw [h, mul_comm]
  · intro h σ
    obtain ⟨c, hc0, hc⟩ := exists_sum_mul_simpleClass hC hI σ
    have hf : (Pi.single σ 1 : {σ // σ ∈ levelWeights C k} → ℂ) =
        ∑ x, c x • fun τ => simpleClass C k x.1 τ := by
      funext τ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hc]
    rw [hf, map_sum, ← hc0]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, h x.1 x.2, smul_eq_mul]

end FurtherNotions.FusionRing
