/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MiddleProduct.Translations

/-!
# The products of the middle cluster algebras exist on all of `Θ`

For a cluster diagram of principal coefficients the structure constants have their sums on the
whole set `Θ` of `A_prin`, of `A` and of `X`: two exponents in `Θ` have finitely many non-zero
structure constants, none of them at an exponent outside `Θ`, so `mid` of each of the three
varieties exists, associative, commutative, with the unit `ϑ_0` and with natural structure
constants.

## Main statements

* `FurtherTheory.MiddleProduct.exists_isMiddleProductPrin`;
* `FurtherTheory.MiddleProduct.exists_isMiddleProductA`;
* `FurtherTheory.MiddleProduct.exists_isMiddleProductX`.
-/

noncomputable section

namespace FurtherTheory.MiddleProduct

open Cluster Cluster.ScatteringDiagram Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}

omit [CharZero k] in
/-- Fixed data with principal coefficients that have a cluster diagram have their matrix in `M°`:
`B i j` is a multiple of `D / d i`. -/
theorem exists_eq_dualBasisPoint (h : 𝔇.IsClusterDiagram (Sum.elim d d)) (i : ι) (j : ex) :
    ∃ a : ℤ, B i j = dualBasisPoint d (fun _ => a) i := by
  have hdvd := (h.1 (Sum.inl i)
    ⟨Sum.inl j.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩).1
  simp only [multiplierLcm_sumElim_self, principalCoefficientMatrix, of_apply, Sum.elim_inl,
    id] at hdvd
  rw [← Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i), Nat.cast_mul,
    mul_dvd_mul_iff_left (by exact_mod_cast (d i).ne_zero)] at hdvd
  exact hdvd

omit [CharZero k] in
/-- Without translations the structure constants are those of the product. -/
theorem isRestrictedProduct_of_split {κ J : Type*} [Fintype κ] [DecidableEq κ] {ex : Finset κ}
    {B : Matrix κ ex ℤ} {d : κ → ℕ+} {𝔇 : ScatteringDiagram B k} (e : J → κ → ℤ) {Θ : Set J}
    {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (hα : ∀ p q : Θ, ∀ r : J, ∃ β : (Fin 0 → ℤ) →₀ k,
      𝔇.HasStructureConstant d (e p) (e q) (e r) (β 0) ∧
        (∀ hr : r ∈ Θ, (β.sum fun _ c => c) = mul (.single p 1) (.single q 1) ⟨r, hr⟩) ∧
          (r ∉ Θ → (β.sum fun _ c => c) = 0)) :
    IsRestrictedProduct Θ (fun p q r => 𝔇.HasStructureConstant d (e p) (e q) (e r)) mul := by
  have hsum : ∀ β : (Fin 0 → ℤ) →₀ k, (β.sum fun _ c => c) = β 0 := fun β => by
    conv_lhs => rw [Finsupp.unique_single β]
    rw [Finsupp.sum_single_index rfl]
    exact congrArg β (Subsingleton.elim _ _)
  refine ⟨subset_rfl, fun p q r hr => ?_, fun p q r => ?_⟩
  · obtain ⟨β, hβ, -, hout⟩ := hα p q r
    rwa [← hsum, hout hr] at hβ
  · obtain ⟨β, hβ, hin, -⟩ := hα p q r.1
    rwa [← hsum, hin r.2] at hβ

/-- The middle algebra `mid(A_prin)`: the product exists on all of `Θ`. -/
theorem exists_isMiddleProductPrin (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι ⊕ ι → ℤ)}
    (hΘ : Θ = {g | dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h}) :
    ∃ (h₀ : 0 ∈ Θ) (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)), 𝔇.IsMiddleProductPrin h mul ∧
      (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
        ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  classical
  subst hΘ
  choose a ha using exists_eq_dualBasisPoint h
  obtain ⟨h₀, mul, hα, hrest⟩ := (identitySplit B d
      (fun i j => if hj : j ∈ ex then a i ⟨j, hj⟩ else 0) fun i j => by
        simpa [dualBasisPoint, j.2] using ha i j).exists_middleProduct h
    (wallExponent_principal_injective B d) _ (exists_mem_interior_positiveChamber _) _ rfl
  refine ⟨h₀, mul, isRestrictedProduct_of_split _ fun p q r => ?_, hrest⟩
  obtain ⟨β, hβ, -, hin, hout, -⟩ := hα p q r
  have h1 := hβ 0
  rw [map_zero, add_zero] at h1
  exact ⟨β, h1, hin, hout⟩

/-- The middle algebra `mid(A)`: the product exists on all of `Θ(A)`, with natural structure
constants. -/
theorem exists_isMiddleProductA (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι → ℤ)}
    (hΘ : Θ = {g | dualBasisPoint (Sum.elim d d) (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h}) :
    ∃ (h₀ : 0 ∈ Θ) (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)), 𝔇.IsMiddleProductA h mul ∧
      (∀ p q r, ∃ a : ℕ, mul (Finsupp.single p 1) (Finsupp.single q 1) r = a) ∧
      (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
        ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  subst hΘ
  obtain ⟨h₀, mul, hα, hrest⟩ :=
    (translationSplit B d (exists_eq_dualBasisPoint h)).exists_middleProduct h
      (wallExponent_principal_injective B d) _ (exists_mem_interior_positiveChamber _) _ rfl
  have hadd := fun r n : ι → ℤ => (dualBasisPoint_elim_eq_add d r n).symm
  refine ⟨h₀, mul, ⟨subset_rfl, fun p q r hr => ?_, fun p q r => ?_⟩, fun p q r => ?_, hrest⟩
  · obtain ⟨β, hβ, ⟨F, hF⟩, -, hout, -⟩ := hα p q r
    exact ⟨β, fun n => hadd r n ▸ hβ n, ⟨F, fun n hn => hadd r n ▸ hF n hn⟩, hout hr⟩
  · obtain ⟨β, hβ, ⟨F, hF⟩, hin, -⟩ := hα p q r.1
    exact ⟨β, fun n => hadd r.1 n ▸ hβ n, ⟨F, fun n hn => hadd r.1 n ▸ hF n hn⟩, hin r.2⟩
  · obtain ⟨β, -, -, hin, -, a, ha⟩ := hα p q r.1
    exact ⟨a, (hin r.2).symm.trans ha⟩

/-- The middle algebra `mid(X)`: the product exists on all of `Θ(X)`. -/
theorem exists_isMiddleProductX (s : CoordinateSeed ι) (hd : ∀ i, s.d i = (d i : ℕ))
    (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (P : Matrix ι ι ℤ)
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι → ℤ)}
    (hΘ : Θ = {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h}) :
    ∃ (h₀ : 0 ∈ Θ) (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)),
      IsMiddleProductX s hd hex P hP 𝔇 h mul ∧
      (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
        ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  subst hΘ
  obtain ⟨h₀, mul, hα, hrest⟩ := (weightZeroSplit _ d P fun _ _ => rfl).exists_middleProduct h
    (wallExponent_principal_injective _ d) _ (exists_mem_interior_positiveChamber _) _ rfl
  refine ⟨h₀, mul, isRestrictedProduct_of_split (xTropicalPoint s d hd P hP) fun p q r => ?_,
    hrest⟩
  obtain ⟨β, hβ, -, hin, hout, -⟩ := hα p q r
  have h1 := hβ 0
  rw [map_zero, add_zero] at h1
  exact ⟨β, h1, hin, hout⟩

end FurtherTheory.MiddleProduct
