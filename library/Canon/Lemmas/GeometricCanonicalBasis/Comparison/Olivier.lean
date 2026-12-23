import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ValuationProduct
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Connected
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Henselian

/-!
# Weakly étale covers of strictly local rings

Olivier's theorem: a weakly étale local algebra over a strictly local ring is trivial. Hence every
weakly étale cover of a strictly local ring has a section.

## Main results

* `WeaklyEtale.bijective_algebraMap`: Olivier's theorem.
* `WeaklyEtale.nonempty_algHom`: a faithfully flat weakly étale algebra over a strictly local ring
  has a section.
-/

universe u

open TensorProduct IsLocalRing StatementNotions

namespace ComparisonTheorems.GeometricCanonicalBasis.WeaklyEtale

/-- The idempotents of a local ring are trivial. -/
theorem eq_zero_or_one_of_isIdempotentElem {R : Type*} [CommRing R] [IsLocalRing R] {e : R}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain h | h := isUnit_or_isUnit_one_sub_self e
  · exact .inr (h.mul_left_cancel (by rw [he, mul_one]))
  · exact .inl (h.mul_left_cancel (by rw [mul_zero, sub_mul, one_mul, he, sub_self]))

section Local

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [HasEtaleSections A] [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra.WeaklyEtale A B]

/-- A strictly local ring surjects onto the closed fibre of a weakly étale local algebra. -/
theorem exists_sub_mem (b : B) :
    ∃ a : A, b - algebraMap A B a ∈ (maximalIdeal A).map (algebraMap A B) := by
  have := HasEtaleSections.strictlyHenselianLocalRing A
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  have : IsLocalRing (ResidueField A ⊗[A] B) :=
    .of_surjective' (Algebra.TensorProduct.includeRight : B →ₐ[A] ResidueField A ⊗[A] B).toRingHom
      (Algebra.TensorProduct.includeRight_surjective _ residue_surjective)
  obtain ⟨c, hc⟩ := (bijective_of_forall_isIdempotentElem (ResidueField A) (ResidueField A ⊗[A] B)
    fun e he => eq_zero_or_one_of_isIdempotentElem he).2 (1 ⊗ₜ b)
  obtain ⟨a, rfl⟩ := residue_surjective c
  refine ⟨a, ?_⟩
  have h : (1 : ResidueField A) ⊗ₜ[A] (b - algebraMap A B a) = 0 := by
    rw [tmul_sub, ← hc, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact sub_self _
  have := (Submodule.Quotient.mk_eq_zero _).1 ((quotTensorEquivQuotSMul_mk_one_tmul _ _).symm.trans
    ((congr_arg (quotTensorEquivQuotSMul B (maximalIdeal A)) h).trans (LinearEquiv.map_zero _)))
  rwa [Ideal.smul_top_eq_map] at this

/-- The base change of a weakly étale local algebra over a strictly local ring to an integral
domain is local. -/
theorem isLocalRing_tensorProduct (D : Type u) [CommRing D] [IsDomain D] [Algebra A D]
    [Algebra.IsIntegral A D] : IsLocalRing (B ⊗[A] D) := by
  have := HasEtaleSections.isLocalRing_of_isDomain A D
  let J := (maximalIdeal A).map (algebraMap A (B ⊗[A] D))
  have hJ : J ≤ Ideal.jacobson ⊥ := by
    refine le_sInf fun n hn => Ideal.map_le_iff_le_comap.2 ?_
    have := hn.2
    have : (n.comap (algebraMap B (B ⊗[A] D))).IsMaximal := inferInstance
    rw [IsScalarTower.algebraMap_eq A B (B ⊗[A] D), ← Ideal.comap_comap, eq_maximalIdeal this]
    exact ((local_hom_TFAE (algebraMap A B)).out 0 3).1 ‹_›
  have : Nontrivial (B ⊗[A] D ⧸ J) := by
    have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    rw [h, top_le_iff, Ideal.jacobson_eq_top_iff] at hJ
    exact bot_ne_top hJ
  have : IsLocalRing (B ⊗[A] D ⧸ J) :=
    .of_surjective' ((Ideal.Quotient.mk J).comp
      (Algebra.TensorProduct.includeRight : D →ₐ[A] B ⊗[A] D).toRingHom) fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction x with
      | zero => exact ⟨0, by simp⟩
      | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | tmul b d =>
        obtain ⟨a, ha⟩ := exists_sub_mem A B b
        have h := Ideal.mem_map_of_mem (algebraMap B (B ⊗[A] D)) ha
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at h
        refine ⟨a • d, Ideal.Quotient.eq.2 ?_⟩
        convert neg_mem (J.mul_mem_right (1 ⊗ₜ d) h) using 1
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_tmul, neg_sub,
          Algebra.algebraMap_eq_smul_one, smul_tmul]
        rfl
  have : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson_bot J hJ
  exact (Ideal.Quotient.mk J).domain_isLocalRing

variable {A B} in
/-- A weakly étale local algebra over a strictly local ring becomes trivial over every
algebraically closed field. -/
theorem bijective_algebraMap_tensorProduct (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K] :
    Function.Bijective (algebraMap K (K ⊗[A] B)) := by
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  let D := integralClosure A K
  have := isLocalRing_tensorProduct A B D
  have : IsLocalRing (D ⊗[A] B) := (Algebra.TensorProduct.comm A B D).toRingEquiv.isLocalRing
  refine bijective_of_forall_isIdempotentElem K _ fun e he => ?_
  let φ : K ⊗[D] (D ⊗[A] B) ≃ₐ[K] K ⊗[A] B := Algebra.TensorProduct.cancelBaseChange A D K K B
  obtain ⟨b, hb⟩ := exists_one_tmul_eq (A := D) (he.map φ.symm)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : D ⊗[A] B →ₐ[D] K ⊗[D] (D ⊗[A] B)) :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective D K)
  have hb' : IsIdempotentElem b := hinj (by
    rw [map_mul]
    exact (hb ▸ he.map φ.symm :))
  refine (eq_zero_or_one_of_isIdempotentElem hb').imp ?_ ?_ <;> rintro rfl <;>
    refine φ.symm.injective (hb.symm.trans ?_)
  · rw [tmul_zero, map_zero]
  · rw [map_one]; rfl

/-- **Olivier's theorem**: a weakly étale local algebra over a strictly local ring is trivial. -/
theorem bijective_algebraMap : Function.Bijective (algebraMap A B) := by
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  let μ := Algebra.TensorProduct.lmul' A (S := B)
  let I := RingHom.ker μ
  have hI : I ≤ nilradical (B ⊗[A] B) := by
    rw [nilradical_eq_sInf]
    refine le_sInf fun Q (hQ : Q.IsPrime) x hx => ?_
    let K := AlgebraicClosure Q.ResidueField
    let φ : B ⊗[A] B →ₐ[A] K := IsScalarTower.toAlgHom A (B ⊗[A] B) K
    have hφ (b : B) : φ (1 ⊗ₜ b) = φ (b ⊗ₜ 1) := by
      obtain ⟨c, hc⟩ := (bijective_algebraMap_tensorProduct (A := A) (B := B) K).2 (1 ⊗ₜ b)
      have h (f : B →ₐ[A] K) : f b = c := by
        have := congr_arg (Algebra.TensorProduct.lift (AlgHom.id K K) f fun _ _ => .all _ _) hc
        simpa using this.symm
      exact (h (φ.comp Algebra.TensorProduct.includeRight)).trans
        (h (φ.comp Algebra.TensorProduct.includeLeft)).symm
    have : φ = (φ.comp Algebra.TensorProduct.includeLeft).comp μ := by
      ext b
      · simp [μ]
      · simpa [μ] using hφ b
    have hx' : φ x = 0 := by
      rw [this, AlgHom.comp_apply, show μ x = 0 from hx, map_zero]
    rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply _ Q.ResidueField,
      map_eq_zero] at hx'
    exact Ideal.algebraMap_residueField_eq_zero.1 hx'
  have : I.Pure := by
    let := μ.toAlgebra
    have : Module.Flat (B ⊗[A] B) B := Algebra.WeaklyEtale.flat_lmul' A B
    exact .of_linearEquiv ((Algebra.linearMap (B ⊗[A] B) B).quotKerEquivOfSurjective
      fun b => ⟨b ⊗ₜ 1, by simp [RingHom.algebraMap_toAlgebra, μ]⟩)
  have : Algebra.IsEpi A B := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro b
    have hb : (1 ⊗ₜ[A] b - b ⊗ₜ 1) ∈ I := by simp [I, μ]
    obtain ⟨y, hy, h⟩ := Ideal.exists_eq_mul_of_pure hb
    refine sub_eq_zero.1 ((IsNilpotent.isUnit_one_sub (hI hy)).mul_left_cancel ?_)
    rw [mul_zero, sub_mul, one_mul, mul_comm y, ← h, sub_self]
  exact bijective_of_isEpi A B

end Local

/-- A localization is weakly étale. -/
theorem of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] : Algebra.WeaklyEtale R S where
  flat := IsLocalization.flat S M
  flat_lmul' := .of_bijective (IsLocalization.bijective_linearMap_mul' M S)

/-- A faithfully flat weakly étale algebra over a strictly local ring has a section. -/
theorem nonempty_algHom (A B : Type u) [CommRing A] [IsLocalRing A] [HasEtaleSections A]
    [CommRing B] [Algebra A B] [Algebra.WeaklyEtale A B] [Module.FaithfullyFlat A B] :
    Nonempty (B →ₐ[A] A) := by
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := B) (maximalIdeal A)
  have : Algebra.WeaklyEtale B (Localization.AtPrime Q) := of_isLocalization Q.primeCompl
  have : Algebra.WeaklyEtale A (Localization.AtPrime Q) := .trans A B _
  have : IsLocalHom (algebraMap A (Localization.AtPrime Q)) := ⟨fun a ha => by
    rw [IsScalarTower.algebraMap_apply A B, IsLocalization.AtPrime.isUnit_to_map_iff _ Q] at ha
    by_contra h
    exact ha (hQ.over.le h)⟩
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId A _)
    (bijective_algebraMap A (Localization.AtPrime Q))).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom A B _)⟩

end ComparisonTheorems.GeometricCanonicalBasis.WeaklyEtale
