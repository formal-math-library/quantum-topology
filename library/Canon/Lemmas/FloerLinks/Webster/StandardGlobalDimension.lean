/-
Finite global dimension of a standardly stratified ring.
-/
import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.Lemmas.FloerLinks.Webster.StandardExact
import Canon.Lemmas.FloerLinks.Webster.StandardRecollement
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Finite global dimension from the strata

In a standard stratification with exact standardization, the standardization of a module of
finite projective dimension has finite projective dimension. Hence, if the algebras of all strata
have finite global dimension on Noetherian modules, so has the ring: this is how the tensor
product algebra of minuscule weights gets finite global dimension.

## Main results

* `FloerLinks.Webster.hasProjectiveDimensionLT_standardization`
* `FloerLinks.Webster.hasProjectiveDimensionLT_of_stratumRings`
-/

universe u

open CategoryTheory MulOpposite

noncomputable section

namespace FloerLinks.Webster

variable {A : Type u} [Ring A] (S : StandardStratification A)

/-- Tensoring with a bimodule projective on the right adds projective dimensions, along a cover. -/
private theorem cover_step {C B N F : Type u} [Ring C] [AddCommGroup B] [Module A B]
    [Module Cᵐᵒᵖ B] [SMulCommClass A Cᵐᵒᵖ B] [Module.Projective Cᵐᵒᵖ B] [AddCommGroup N]
    [Module C N] [AddCommGroup F] [Module C F] [Module.Projective C F] {m d : ℕ}
    (hB : HasProjectiveDimensionLT (ModuleCat.of A B) m) (f : F →ₗ[C] N)
    (hf : Function.Surjective f) (hmd : m ≤ d + 1)
    (hK : HasProjectiveDimensionLT
      (ModuleCat.of A (Bimodule.balancedTensor A C B (LinearMap.ker f))) d) :
    HasProjectiveDimensionLT (ModuleCat.of A (Bimodule.balancedTensor A C B N)) (d + 1) := by
  let φ := Bimodule.balancedTensorMap A C B (LinearMap.ker f).subtype
  let ψ := Bimodule.balancedTensorMap A C B f
  have hψ : Function.Surjective ψ := fun t => by
    induction t using Bimodule.balancedTensor.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add t t' ht ht' =>
      obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := And.intro ht ht'
      exact ⟨u + u', by rw [map_add, hu, hu']⟩
    | tmul x n =>
      obtain ⟨p, rfl⟩ := hf n
      exact ⟨Bimodule.balancedTensor.tmul A C x p, rfl⟩
  have hex : Function.Exact φ ψ :=
    exact_balancedTensorMap (LinearMap.exact_subtype_ker_map f)
  let e := LinearEquiv.ofInjective φ
    (injective_balancedTensorMap (LinearMap.ker f).injective_subtype)
  have hker : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.ker ψ)) d := by
    rw [hex.linearMap_ker_eq]
    exact hasProjectiveDimensionLT_of_retract e.symm.toLinearMap e.toLinearMap
      e.apply_symm_apply _ hK
  have := hasProjectiveDimensionLT_balancedTensor (C := C) (N := B) (P := F) m hB
  exact hasProjectiveDimensionLT_of_surjective ψ hψ d hker
    (hasProjectiveDimensionLT_of_ge _ m _ hmd)

/-- With a bimodule projective on the right and of projective dimension `< m + 1` on the left,
tensoring sends modules of projective dimension `≤ d` to modules of projective dimension at most
`d + m`. -/
theorem hasProjectiveDimensionLT_balancedTensor_add {C B : Type u} [Ring C] [AddCommGroup B]
    [Module A B] [Module Cᵐᵒᵖ B] [SMulCommClass A Cᵐᵒᵖ B] [Module.Projective Cᵐᵒᵖ B] {m : ℕ}
    (hB : HasProjectiveDimensionLT (ModuleCat.of A B) (m + 1)) (d : ℕ) :
    ∀ (N : Type u) [AddCommGroup N] [Module C N],
      HasProjectiveDimensionLT (ModuleCat.of C N) (d + 1) →
      HasProjectiveDimensionLT (ModuleCat.of A (Bimodule.balancedTensor A C B N)) (d + (m + 1)) := by
  induction d with
  | zero =>
    intro N _ _ h
    have : Module.Projective C N :=
      (IsProjective.iff_projective (R := C) N).2
        (projective_iff_hasProjectiveDimensionLT_one.2 h)
    rw [zero_add]
    exact hasProjectiveDimensionLT_balancedTensor _ hB
  | succ d ih =>
    intro N _ _ h
    have hf := Finsupp.linearCombination_id_surjective C N
    have hK := (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ (d + 1)
      (hasProjectiveDimensionLT_succ_of_projective (N →₀ C) d) h
    rw [show d + 1 + (m + 1) = d + (m + 1) + 1 by omega]
    exact cover_step hB _ hf (by omega) (ih _ hK)

/-- The standardization of a module of projective dimension `≤ d` has projective dimension at
most `d + i`. -/
theorem hasProjectiveDimensionLT_standardization (i : Fin S.length)
    [Module.Projective (S.StratumRing i)ᵐᵒᵖ (S.standardBimodule i)] (d : ℕ) (N : Type u)
    [AddCommGroup N] [Module (S.StratumRing i) N]
    (h : HasProjectiveDimensionLT (ModuleCat.of (S.StratumRing i) N) (d + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A
      (Bimodule.balancedTensor A (S.StratumRing i) (S.standardBimodule i) N)) (d + (i + 1)) :=
  hasProjectiveDimensionLT_balancedTensor_add (hasProjectiveDimensionLT_standardBimodule S i) d N h

/-- **Proposition 8.3, abstract form**: with exact standardization and algebras of the strata of
global dimension `≤ d` on Noetherian modules, a Noetherian standardly stratified ring has global
dimension at most `S.length * (d + S.length + 1)` on Noetherian modules. -/
theorem hasProjectiveDimensionLT_of_stratumRings [IsNoetherianRing A] (d : ℕ)
    (hproj : ∀ i, Module.Projective (S.StratumRing i)ᵐᵒᵖ (S.standardBimodule i))
    (hC : ∀ (i : Fin S.length) (N : Type u) [AddCommGroup N] [Module (S.StratumRing i) N]
      [IsNoetherian (S.StratumRing i) N],
      HasProjectiveDimensionLT (ModuleCat.of (S.StratumRing i) N) (d + 1))
    (M : Type u) [AddCommGroup M] [Module A M] [IsNoetherian A M] :
    HasProjectiveDimensionLT (ModuleCat.of A M) (S.length * (d + S.length + 1)) :=
  key S.length 0 (zero_add _) M fun a ha m => by
    rw [show a = 0 by
      rw [StandardStratification.ideal, StandardStratification.chainIdeal_zero] at ha
      exact ha, zero_smul]
where
  /-- The bound for the modules killed by the ideal of the strata before `i`. -/
  key : ∀ (r i : ℕ), i + r = S.length → ∀ (M : Type u) [AddCommGroup M] [Module A M]
      [IsNoetherian A M], (∀ a ∈ S.ideal i, ∀ m : M, a • m = 0) →
      HasProjectiveDimensionLT (ModuleCat.of A M) (r * (d + S.length + 1)) := by
    intro r
    induction r with
    | zero =>
      intro i hi M _ _ _ hM
      have : Subsingleton M := subsingleton_of_forall_eq 0 fun m => by
        rw [← one_smul A m]
        refine hM 1 ?_ m
        rw [show i = S.length by omega, StandardStratification.ideal, S.chainIdeal_length]
        exact Submodule.mem_top
      exact hasProjectiveDimensionLT_of_subsingleton M _
    | succ r ih =>
      intro i hi M _ _ _ hM
      obtain ⟨j, rfl⟩ : ∃ j : Fin S.length, (j : ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
      have htor : Module.IsTorsionBySet A M (S.ideal j) := fun m a => hM a.1 a.2 m
      let : Module (A ⧸ S.ideal j) M := htor.module
      have : IsScalarTower A (A ⧸ S.ideal j) M := htor.isScalarTower
      have := hproj j
      have := isNoetherian_stratumPart S j M
      exact step j M (ih (j + 1) (by omega))
  /-- The step through the counit of the stratum. -/
  step {r : ℕ} (j : Fin S.length) (M : Type u) [AddCommGroup M] [Module A M]
      [Module (A ⧸ S.ideal j) M] [IsScalarTower A (A ⧸ S.ideal j) M] [IsNoetherian A M]
      [IsNoetherian (S.StratumRing j) (stratumPart S j M)]
      [Module.Projective (S.StratumRing j)ᵐᵒᵖ (S.standardBimodule j)]
      (ih : ∀ (M : Type u) [AddCommGroup M] [Module A M] [IsNoetherian A M],
        (∀ a ∈ S.ideal (j + 1), ∀ m : M, a • m = 0) →
        HasProjectiveDimensionLT (ModuleCat.of A M) (r * (d + S.length + 1))) :
      HasProjectiveDimensionLT (ModuleCat.of A M) ((r + 1) * (d + S.length + 1)) := by
    let ε := standardizationCounit S j M
    have hfin : IsNoetherian A (Bimodule.balancedTensor A (S.StratumRing j)
        (S.standardBimodule j) (stratumPart S j M)) := by
      have : Module.Finite A (Bimodule.balancedTensor A (S.StratumRing j) (S.standardBimodule j)
          (stratumPart S j M)) := finite_standardization j
      exact isNoetherian_of_isNoetherianRing_of_finite A _
    set n := r * (d + S.length + 1) + (d + S.length) with hn
    have hnn : (r + 1) * (d + S.length + 1) = n + 1 := by rw [hn]; ring
    have h1' := ih (LinearMap.ker ε) fun a ha t =>
      Subtype.ext (smul_eq_zero_of_mem_ker_standardizationCounit S j M ha t.2)
    have h2' := ih (M ⧸ LinearMap.range ε) fun a ha x => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      show Submodule.Quotient.mk (a • m) = (0 : M ⧸ LinearMap.range ε)
      rw [Submodule.Quotient.mk_eq_zero]
      exact smul_mem_range_standardizationCounit S j M ha m
    have h1 : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.ker ε)) n :=
      hasProjectiveDimensionLT_of_ge _ (r * (d + S.length + 1)) n (by omega)
    have h2 : HasProjectiveDimensionLT (ModuleCat.of A (M ⧸ LinearMap.range ε)) (n + 1) :=
      hasProjectiveDimensionLT_of_ge _ (r * (d + S.length + 1)) _ (by omega)
    have h3 := hasProjectiveDimensionLT_standardization S j d (stratumPart S j M)
      (hC j (stratumPart S j M))
    have h4 : HasProjectiveDimensionLT (ModuleCat.of A (LinearMap.range ε)) (n + 1) := by
      refine hasProjectiveDimensionLT_of_surjective ε.rangeRestrict ε.surjective_rangeRestrict n
        ?_ (hasProjectiveDimensionLT_of_ge _ (d + (j + 1)) _ (by have := j.2; omega))
      rwa [LinearMap.ker_rangeRestrict]
    rw [hnn]
    exact hasProjectiveDimensionLT_of_submodule (LinearMap.range ε) _ h4 h2
  /-- Standardizations of finitely generated modules are finitely generated. -/
  finite_standardization (j : Fin S.length) {N : Type u} [AddCommGroup N]
      [Module (S.StratumRing j) N] [IsNoetherian (S.StratumRing j) N] :
      Module.Finite A (Bimodule.balancedTensor A (S.StratumRing j) (S.standardBimodule j) N) := by
    obtain ⟨s, hs⟩ := (isNoetherian_def.1 ‹_›) (⊤ : Submodule (S.StratumRing j) N)
    refine ⟨Submodule.fg_def.2 ⟨(fun x => Bimodule.balancedTensor.tmul A (S.StratumRing j)
      (stratumGenerator S j) x) '' s, s.finite_toSet.image _, eq_top_iff.2 fun t h => ?_⟩⟩
    clear h
    induction t using Bimodule.balancedTensor.induction_on with
    | zero => exact zero_mem _
    | add t t' ht ht' => exact add_mem ht ht'
    | tmul x n =>
      have hn : n ∈ Submodule.span (S.StratumRing j) (s : Set N) := hs ▸ Submodule.mem_top
      induction hn using Submodule.span_induction generalizing x with
      | zero => rw [Bimodule.balancedTensor.tmul_zero]; exact zero_mem _
      | add n n' _ _ hn hn' =>
        rw [Bimodule.balancedTensor.tmul_add]; exact add_mem (hn x) (hn' x)
      | smul c n _ hn =>
        rw [← Bimodule.balancedTensor.op_smul_tmul]; exact hn _
      | mem n hn =>
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.1
        rw [show x = a • stratumGenerator S j from Subtype.ext (by
          show x.1 = a • S.stratumIdem j
          conv_lhs => rw [← x.2, ← ha]
          rfl), ← Bimodule.balancedTensor.smul_tmul]
        exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, hn, rfl⟩)

end FloerLinks.Webster

end
