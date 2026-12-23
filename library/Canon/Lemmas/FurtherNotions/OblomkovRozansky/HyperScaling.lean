/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.IteratedTransport
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.HyperExactness

/-!
# Complexes with another action of the scalings and the hypercohomology

If the action of `(λ, μ)` on a periodic complex is multiplied by a character `λ^a μ^b`, or the
parity is changed, then the hypercohomology stays the same, in other degrees.

## Main results

* `FurtherNotions.OblomkovRozansky.IsScaling.nonempty_hypercohomology_equiv`: the degrees.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky OblomkovRozansky.PeriodicComplex
open OblomkovRozansky.FreeTriple (functions)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {P Q : PeriodicComplex n}

/-- The bijection of the sections over an intersection of charts of a bijection of modules. -/
def localEquiv (f : P.carrier ≃ₗ[functions n] Q.carrier) (J : Finset (ChartIndex n)) :
    P.Local J ≃ₗ[ℂ] Q.Local J :=
  (LinearEquiv.ofLinearMap (localHom J f.toLinearMap) (localHom J f.symm.toLinearMap)
    (LinearMap.ext fun x => by
      refine (localHom_comp J _ _ x).symm.trans ?_
      rw [LinearEquiv.comp_symm]
      exact LinearMap.congr_fun (IsLocalizedModule.map_id _ (Q.toLocal J)) x)
    (LinearMap.ext fun x => by
      refine (localHom_comp J _ _ x).symm.trans ?_
      rw [LinearEquiv.symm_comp]
      exact LinearMap.congr_fun (IsLocalizedModule.map_id _ (P.toLocal J)) x)).restrictScalars ℂ

/-- The bijection of cochains of a bijection of the modules. -/
def cochainEquiv (f : P.carrier ≃ₗ[functions n] Q.carrier) : P.Cochain ≃ₗ[ℂ] Q.Cochain :=
  LinearEquiv.piCongrRight fun J => LinearEquiv.piCongrRight fun _ => localEquiv f J

theorem cochainEquiv_apply (f : P.carrier ≃ₗ[functions n] Q.carrier) (x : P.Cochain)
    (J : Finset (ChartIndex n)) (T : Finset (Root n 1)) :
    cochainEquiv f x J T = localEquiv f J (x J T) :=
  rfl

theorem neg_one_pow_add_val (ε δ : ZMod 2) :
    (-1 : ℂ) ^ (ε + δ).val = (-1) ^ δ.val * (-1) ^ ε.val := by
  have h : ∀ ε δ : ZMod 2, ((ε + δ).val + δ.val + ε.val) % 2 = 0 := by decide
  have e : (-1 : ℂ) ^ ((ε + δ).val + δ.val + ε.val) = 1 :=
    Even.neg_one_pow (Nat.even_iff.2 (h ε δ))
  rw [pow_add, pow_add] at e
  have h1 : (-1 : ℂ) ^ δ.val * (-1) ^ δ.val = 1 := by rw [← mul_pow]; simp
  have h2 : (-1 : ℂ) ^ ε.val * (-1) ^ ε.val = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ℂ) ^ δ.val * (-1) ^ ε.val * e -
    (-1 : ℂ) ^ (ε + δ).val * (-1) ^ ε.val * (-1) ^ ε.val * h1 - (-1 : ℂ) ^ (ε + δ).val * h2

theorem map_eq_of_mem_iff {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V ≃ₗ[ℂ] W) {Z : Submodule ℂ V} {Z' : Submodule ℂ W} (h : ∀ x, f x ∈ Z' ↔ x ∈ Z) :
    Z.map f.toLinearMap = Z' := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨fun ⟨x', hx', e⟩ => (h x).2 (f.injective e ▸ hx'), fun hx => ⟨x, (h x).1 hx, rfl⟩⟩

section Scaling

variable {f : P.carrier ≃ₗ[functions n] Q.carrier} {a b : ℤ} {δ : ZMod 2}

/-- A bijection of two complexes that multiplies the action of `(λ, μ)` by `λ^(-a) μ^(-b)` and the
sign of the parity by `(-1)^δ`. -/
structure IsScaling (f : P.carrier ≃ₗ[functions n] Q.carrier) (a b : ℤ) (δ : ZMod 2) : Prop where
  differential : ∀ x, f (P.differential x) = Q.differential (f x)
  sign : ∀ x, f (P.sign x) = (-1 : ℂ) ^ δ.val • Q.sign (f x)
  rep : ∀ h x, f (P.rep h x) = ((h.2.2.1 : ℂ) ^ a * (h.2.2.2 : ℂ) ^ b) • Q.rep h (f x)

namespace IsScaling

variable (hf : IsScaling f a b δ)
include hf

theorem localEquiv_localRep (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) (x : P.Local J) :
    localEquiv f J (P.localRep J h x) =
      ((h.2.2.1 : ℂ) ^ a * (h.2.2.2 : ℂ) ^ b) • Q.localRep J h (localEquiv f J x) :=
  localHom_localRep f.toLinearMap (hf.rep h) x

theorem localEquiv_differential (J : Finset (ChartIndex n)) (x : P.Local J) :
    localEquiv f J (P.localMap J P.differential x) =
      Q.localMap J Q.differential (localEquiv f J x) := by
  refine (localHom_comp J _ _ x).symm.trans ?_
  rw [show f.toLinearMap ∘ₗ P.differential = Q.differential ∘ₗ f.toLinearMap from
    LinearMap.ext hf.differential]
  exact localHom_comp J _ _ x

theorem localEquiv_sign (J : Finset (ChartIndex n)) (x : P.Local J) :
    localEquiv f J (P.localMap J P.sign x) =
      (-1 : ℂ) ^ δ.val • Q.localMap J Q.sign (localEquiv f J x) := by
  have e : f.toLinearMap ∘ₗ P.sign =
      (algebraMap ℂ (functions n) ((-1) ^ δ.val) • Q.sign) ∘ₗ f.toLinearMap :=
    LinearMap.ext fun x => (hf.sign x).trans (algebraMap_smul _ _ _).symm
  refine (localHom_comp J _ _ x).symm.trans ?_
  rw [e]
  refine (localHom_comp J _ _ x).trans ?_
  exact (LinearMap.congr_fun (map_smul (LocalizedCech.localEnd
    (fun w : ChartIndex n => chartFunction w) Q.toLocal J) _ _) _).trans
      (algebraMap_smul (functions n) ((-1 : ℂ) ^ δ.val)
        (Q.localMap J Q.sign (localEquiv f J x)))

theorem cochainEquiv_hyperDifferential (x : P.Cochain) :
    cochainEquiv f (P.hyperDifferential x) = Q.hyperDifferential (cochainEquiv f x) := by
  funext J T
  rw [cochainEquiv_apply, hyperDifferential_apply, hyperDifferential_apply, map_add, map_add,
    map_smul, map_smul, map_sum, cochainEquiv_apply, hf.localEquiv_differential]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_)) ?_
  · rw [map_smul, cochainEquiv_apply]
    exact congrArg _ (localHom_restriction (J.erase_subset i) f.toLinearMap _)
  · refine congrArg _ (ceMap_map (P.isRationalRep_localRep J) (Q.isRationalRep_localRep J)
      ((localHom J f.toLinearMap).restrictScalars ℂ) (fun a t y => ?_) (x J) T).symm
    have h1 : ((rootSubgroup (G := Unit) a t).2.2.1 : ℂ) = 1 := rfl
    refine (hf.localEquiv_localRep J _ y).trans ?_
    rw [rootSubgroup_scale, h1, one_zpow, one_zpow, one_mul, one_smul]
    rfl

theorem mem_gradedCochains_iff {q t : ℤ} {ε : ZMod 2} {x : P.Cochain} :
    cochainEquiv f x ∈ Q.gradedCochains (q + a) (t + b) (ε + δ) ↔
      x ∈ P.gradedCochains q t ε := by
  refine forall_congr' fun J => forall_congr' fun T => and_congr ?_ (and_congr ?_
    (forall_congr' fun s => ?_))
  · rw [cochainEquiv_apply, LinearEquiv.map_eq_zero_iff]
  · have h1 : (-1 : ℂ) ^ δ.val ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (-1 : ℂ) ^ δ.val * (-1) ^ δ.val = 1 := by rw [← mul_pow]; simp
    rw [cochainEquiv_apply, ← (smul_right_injective _ h1).eq_iff, ← hf.localEquiv_sign, smul_smul,
      add_assoc, add_assoc, pow_add, neg_one_pow_add_val, mul_assoc, ← mul_assoc, h2, one_mul,
      ← pow_add, ← map_smul, (localEquiv f J).injective.eq_iff, add_assoc, add_assoc]
  · have h1 : (s.2.2.1 : ℂ) ^ a * (s.2.2.2 : ℂ) ^ b ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ s.2.2.1.ne_zero) (zpow_ne_zero _ s.2.2.2.ne_zero)
    have h2 : localEquiv f J (P.localRep J (strongIncl Unit n 1 s) (x J T)) =
        ((s.2.2.1 : ℂ) ^ a * (s.2.2.2 : ℂ) ^ b) •
          Q.localRep J (strongIncl Unit n 1 s) (localEquiv f J (x J T)) :=
      hf.localEquiv_localRep J _ _
    have h3 : (s.2.2.1 : ℂ) ^ a * (s.2.2.2 : ℂ) ^ b * ((s.2.2.1 : ℂ) ^ (-(q + a)) *
        (s.2.2.2 : ℂ) ^ ((J.card : ℤ) - 1 - (t + b))) =
          (s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ ((J.card : ℤ) - 1 - t) := by
      rw [mul_mul_mul_comm, ← zpow_add₀ s.2.2.1.ne_zero, ← zpow_add₀ s.2.2.2.ne_zero]
      congr 2 <;> ring
    rw [cochainEquiv_apply, ← (smul_right_injective _ h1).eq_iff]
    show _ • _ • _ = _ • _ • _ ↔ _
    rw [smul_comm, ← h2, smul_smul, h3, ← map_smul (localEquiv f J), ← map_smul (localEquiv f J),
      (localEquiv f J).injective.eq_iff]

/-- **The hypercohomology stays the same**, in other degrees. -/
theorem nonempty_hypercohomology_equiv (q t : ℤ) (ε : ZMod 2) :
    Nonempty (P.Hypercohomology q t ε ≃ₗ[ℂ] Q.Hypercohomology (q + a) (t + b) (ε + δ)) := by
  refine Submodule.nonempty_quotient_submoduleOf_linearEquiv (cochainEquiv f)
    (map_eq_of_mem_iff _ fun x => ?_) (map_eq_of_mem_iff _ fun x => ?_)
  · rw [mem_hyperCycles_iff, mem_hyperCycles_iff, hf.mem_gradedCochains_iff,
      ← hf.cochainEquiv_hyperDifferential, LinearEquiv.map_eq_zero_iff]
  · rw [mem_hyperBoundaries_iff, mem_hyperBoundaries_iff, (cochainEquiv f).surjective.exists]
    refine exists_congr fun y => ?_
    rw [show t + b - 1 = t - 1 + b by ring, show ε + δ + 1 = ε + 1 + δ by ring,
      hf.mem_gradedCochains_iff, ← hf.cochainEquiv_hyperDifferential,
      (cochainEquiv f).injective.eq_iff]

end IsScaling

end Scaling

end FurtherNotions.OblomkovRozansky
