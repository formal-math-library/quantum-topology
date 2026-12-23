/-
Traces with dual bases.
-/
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Traces with dual bases

A ring map has dual bases if an additive map back, linear over the source, has two finite families
dual for it that span.  Such maps compose, and stay such when variables are adjoined.

## Main definitions

* `FoamCat.HasDualBases`: a ring map with a trace and dual bases.

## Main results

* `FoamCat.HasDualBases.comp`, `FoamCat.HasDualBases.of_bijective`: composites and isomorphisms.
* `FoamCat.HasDualBases.map`, `FoamCat.HasDualBases.adjoin`: adjoining variables.
-/

open MvPolynomial Finset

namespace FoamCat

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A ring map `φ : R → S` has dual bases: an additive map `ε : S → R`, linear over `R`, and
two finite families of `S` that are dual for `ε` and reproduce every element. -/
def HasDualBases (φ : R →+* S) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ε : S →+ R) (u v : ι → S),
    (∀ r f, ε (φ r * f) = r * ε f) ∧ (∀ f, ∑ i, φ (ε (f * u i)) * v i = f) ∧
      ∀ i j, ε (u i * v j) = if i = j then 1 else 0

namespace HasDualBases

/-- Isomorphisms have dual bases. -/
theorem of_bijective {φ : R →+* S} (h : Function.Bijective φ) : HasDualBases φ := by
  set e := RingEquiv.ofBijective φ h
  refine ⟨Unit, inferInstance, inferInstance, e.symm.toRingHom.toAddMonoidHom, 1, 1, fun r f => ?_,
    fun f => ?_, fun _ _ => ?_⟩
  · show e.symm (e r * f) = r * e.symm f
    rw [map_mul, RingEquiv.symm_apply_apply]
  · rw [Fintype.sum_unique]
    show e (e.symm (f * 1)) * 1 = f
    rw [RingEquiv.apply_symm_apply, mul_one, mul_one]
  · simp

/-- Composites of maps with dual bases have dual bases. -/
theorem comp {φ : R →+* S} {ψ : S →+* T} (hψ : HasDualBases ψ) (hφ : HasDualBases φ) :
    HasDualBases (ψ.comp φ) := by
  obtain ⟨ι, _, _, ε, u, v, hlin, hrec, hdual⟩ := hφ
  obtain ⟨κ, _, _, ε', u', v', hlin', hrec', hdual'⟩ := hψ
  refine ⟨ι × κ, inferInstance, inferInstance, ε.comp ε', fun i => ψ (u i.1) * u' i.2,
    fun i => ψ (v i.1) * v' i.2, fun r f => ?_, fun f => ?_, fun i j => ?_⟩
  · rw [AddMonoidHom.comp_apply, RingHom.comp_apply, hlin', hlin, AddMonoidHom.comp_apply]
  · rw [Fintype.sum_prod_type_right]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hrec' f)
    refine Eq.trans ?_ (congrArg (fun s => ψ s * v' j) (hrec (ε' (f * u' j))))
    dsimp only
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidHom.comp_apply, RingHom.comp_apply, map_mul ψ, mul_left_comm f, hlin',
      mul_comm (u i)]
    ring
  · rw [AddMonoidHom.comp_apply, show ψ (u i.1) * u' i.2 * (ψ (v j.1) * v' j.2) =
      ψ (u i.1 * v j.1) * (u' i.2 * v' j.2) by rw [map_mul]; ring, hlin', hdual']
    obtain ⟨i, i'⟩ := i
    obtain ⟨j, j'⟩ := j
    by_cases h : i' = j' <;> simp [h, hdual]

/-- Adjoining variables keeps dual bases, coefficient by coefficient. -/
theorem map {ρ : Type*} {φ : R →+* S} (hφ : HasDualBases φ) :
    HasDualBases (MvPolynomial.map φ : MvPolynomial ρ R →+* MvPolynomial ρ S) := by
  classical
  obtain ⟨ι, _, _, ε, u, v, hlin, hrec, hdual⟩ := hφ
  let ε' : MvPolynomial ρ S →+ MvPolynomial ρ R :=
    AddMonoidHom.mk' (AddMonoidAlgebra.map ε) fun f g => by
      ext m
      simp [coeff]
  have hε' : ∀ f m, (ε' f).coeff m = ε (f.coeff m) := fun f m => by simp [ε', coeff]
  refine ⟨ι, inferInstance, inferInstance, ε', fun i => C (u i), fun i => C (v i),
    fun r f => ?_, fun f => ?_, fun i j => ?_⟩
  · ext m
    simp only [hε', coeff_mul, coeff_map, map_sum, hlin]
  · ext m
    simp only [coeff_sum, mul_comm _ (C (v _)), coeff_C_mul, coeff_map, hε']
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hrec (f.coeff m))
    rw [mul_comm f, coeff_C_mul, mul_comm (u i), mul_comm]
  · ext m
    rw [hε', ← map_mul, coeff_C]
    split_ifs with hm hij hij <;> simp [hij, hm, hdual, coeff_one]

variable {k τ σ ρ : Type*} [CommRing k]

/-- Adjoining variables to both polynomial rings keeps dual bases. -/
theorem adjoin {φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k} (hφ : HasDualBases φ.toRingHom)
    {ψ : MvPolynomial (ρ ⊕ τ) k →ₐ[k] MvPolynomial (ρ ⊕ σ) k}
    (hl : ∀ y, ψ (X (.inl y)) = X (.inl y))
    (hr : ∀ x, ψ (X (.inr x)) = rename Sum.inr (φ (X x))) : HasDualBases ψ.toRingHom := by
  set eτ := sumAlgEquiv k ρ τ
  set eσ := sumAlgEquiv k ρ σ
  have e : ψ.toRingHom =
      (eσ.symm.toAlgHom.toRingHom.comp (MvPolynomial.map φ.toRingHom)).comp
        eτ.toAlgHom.toRingHom := by
    refine ringHom_ext (fun c => ?_) fun z => ?_
    · simp [eσ, eτ]
    · rcases z with y | x
      · simp [eσ, eτ, hl]
      · refine (hr x).trans (eσ.injective ?_)
        show eσ (rename Sum.inr (φ (X x))) = eσ (eσ.symm (MvPolynomial.map φ.toRingHom (eτ _)))
        rw [AlgEquiv.apply_symm_apply, sumAlgEquiv_X_inr, map_C]
        exact AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr k ρ σ) _
  rw [e]
  exact ((of_bijective eσ.symm.bijective).comp hφ.map).comp (of_bijective eτ.bijective)

end HasDualBases

end FoamCat
