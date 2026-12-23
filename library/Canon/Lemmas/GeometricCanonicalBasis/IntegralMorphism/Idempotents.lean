import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.EtaleSections
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.IntegralFields

/-!
# Idempotents of integral algebras

Let `A → C` be a local homomorphism between rings over which all étale covers split. If every
idempotent of `C` comes from `A`, then the base change from `A` to `C` does not change the
idempotents of integral algebras.

## Main results

* `ComparisonTheorems.GeometricCanonicalBasis.isLocalRing_tensorProduct_of_isIntegral`: local rings which
  are integral over a strictly local ring stay local after base change to a local algebra.
* `ComparisonTheorems.GeometricCanonicalBasis.isIdempotentElem_tensorProduct`: the idempotents of integral
  algebras.
-/

universe u

open StatementNotions TensorProduct IsLocalRing

namespace ComparisonTheorems.GeometricCanonicalBasis

section Local

variable (A C : Type u) [CommRing A] [CommRing C] [IsLocalRing A] [HasEtaleSections A]
  [IsLocalRing C] [Algebra A C] [IsLocalHom (algebraMap A C)]

/-- The base change of a field which is integral over a strictly local ring to a local algebra is
local. -/
theorem isLocalRing_tensorProduct_field (K : Type u) [Field K] [Algebra A K]
    [Algebra.IsIntegral A K] : IsLocalRing (C ⊗[A] K) := by
  obtain ⟨_, _⟩ := HasEtaleSections.exists_algebra_residueField A K
  have : Algebra.IsIntegral (ResidueField A) K := .tower_top A
  let g : K →ₐ[ResidueField A] AlgebraicClosure (ResidueField C) := IsAlgClosed.lift
  let φ : C ⊗[A] K →ₐ[A] AlgebraicClosure (ResidueField C) := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom A C _) (g.restrictScalars A) fun _ _ => .all _ _
  have : Nontrivial (C ⊗[A] K) := φ.toRingHom.domain_nontrivial
  obtain ⟨q, hq⟩ := ExpChar.exists K
  refine .of_isUnit_or_isUnit_one_sub_self fun z => ?_
  obtain ⟨n, x, hx⟩ := HasEtaleSections.exists_pow_expChar_pow_eq_tmul A K C q z
  have hu {y : C} (hy : IsUnit y) : IsUnit (y ⊗ₜ[A] (1 : K)) :=
    hy.map (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] K)
  have hq0 : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos K q).ne'
  refine (isUnit_or_isUnit_one_sub_self x).imp (fun h => ?_) fun h => ?_
  · exact (isUnit_pow_iff hq0).1 (hx ▸ hu h)
  · have h1 : IsUnit (1 - z ^ q ^ n) := by
      rw [hx, Algebra.TensorProduct.one_def, ← TensorProduct.sub_tmul]
      exact hu h
    exact isUnit_of_dvd_unit (by simpa using sub_dvd_pow_sub_pow 1 z (q ^ n)) h1

/-- The base change of a local ring which is integral over a strictly local ring to a local algebra
is local. -/
theorem isLocalRing_tensorProduct_of_isIntegral (B : Type u) [CommRing B] [IsLocalRing B]
    [Algebra A B] [Algebra.IsIntegral A B] : IsLocalRing (C ⊗[A] B) := by
  have hB : Function.Surjective (IsScalarTower.toAlgHom A B (ResidueField B)) := residue_surjective
  have : Algebra.IsIntegral A (ResidueField B) := .of_surjective _ hB
  have := isLocalRing_tensorProduct_field A C (ResidueField B)
  let ψ : C ⊗[A] B →ₐ[A] C ⊗[A] ResidueField B := Algebra.TensorProduct.map (AlgHom.id A C)
    (IsScalarTower.toAlgHom A B (ResidueField B))
  have hψ : Function.Surjective ψ :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hB
  have hker : RingHom.ker ψ = (maximalIdeal B).map
      (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B) := by
    rw [Algebra.TensorProduct.lTensor_ker _ hB]
    congr 1
    exact ker_residue
  have : IsLocalHom ψ.toRingHom := ⟨fun z (hz : IsUnit (ψ z)) => by
    by_contra h
    obtain ⟨N, hN, hzN⟩ := exists_max_ideal_of_mem_nonunits h
    have hle : RingHom.ker ψ ≤ N := by
      have h1 : (N.comap (algebraMap C (C ⊗[A] B))).IsMaximal := inferInstance
      let P := N.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] C ⊗[A] B)
      have h2 : P.comap (algebraMap A B) = maximalIdeal A := by
        have h0 : (maximalIdeal C).comap (algebraMap A C) = maximalIdeal A :=
          ((local_hom_TFAE (algebraMap A C)).out 0 4).1 ‹_›
        rw [← h0, ← eq_maximalIdeal h1, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        ext a
        simp [P]
      have h3 : (P.comap (algebraMap A B)).IsMaximal := h2 ▸ maximalIdeal.isMaximal A
      have h4 : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P h3
      rw [hker, Ideal.map_le_iff_le_comap, ← eq_maximalIdeal h4]
    obtain ⟨w, hw⟩ := hz.exists_right_inv
    obtain ⟨w, rfl⟩ := hψ w
    refine hN.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h1 : z * w - 1 ∈ N := hle (by
      rw [RingHom.mem_ker, map_sub, map_mul, hw, map_one, sub_self])
    exact (N.sub_mem_iff_right (N.mul_mem_right w hzN)).1 h1⟩
  exact ψ.toRingHom.domain_isLocalRing

end Local

variable (A C : Type u) [CommRing A] [CommRing C] [HasEtaleSections A] [Algebra A C]

/-- An element of an algebra which is zero in the localisation at a maximal ideal is annihilated by
an idempotent outside the ideal. -/
theorem exists_isIdempotentElem_mul_eq_zero (m : Ideal A) [hm : m.IsMaximal] {c : C}
    (hc : (1 : Localization.AtPrime m) ⊗ₜ[A] c = 0) :
    ∃ e : A, IsIdempotentElem e ∧ e ∉ m ∧ algebraMap A C e * c = 0 := by
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff m.primeCompl
    (TensorProduct.mk A (Localization.AtPrime m) C 1)).1 hc
  obtain ⟨e, he, hem, b, rfl⟩ := exists_isIdempotentElem_notMem A hm s.2
  have hs : (s : A) • c = 0 := hs
  exact ⟨_, he, hem, by rw [map_mul, mul_right_comm, ← Algebra.smul_def, hs, zero_mul]⟩

/-- An element which becomes invertible in the localisation of a local algebra at a maximal ideal
does not belong to the ideal. -/
theorem notMem_of_isUnit_algebraMap [IsLocalHom (algebraMap A C)] (m : Ideal A) [hm : m.IsMaximal]
    {a : A} (ha : IsUnit (algebraMap A (Localization.AtPrime m ⊗[A] C) a)) : a ∉ m := fun ham => by
  obtain ⟨w, hw⟩ := ha.exists_right_inv
  obtain ⟨c, rfl⟩ := Algebra.TensorProduct.includeRight_surjective C
    (surjective_algebraMap_atPrime A m) w
  obtain ⟨e, he, hem, h⟩ := exists_isIdempotentElem_mul_eq_zero A C m
    (c := algebraMap A C a * c - 1) (by
      rw [TensorProduct.tmul_sub, sub_eq_zero, ← Algebra.smul_def, TensorProduct.tmul_smul]
      exact (Algebra.smul_def a _).trans hw)
  have h1 : IsUnit (algebraMap A C (1 - e + e * a)) := by
    refine IsUnit.of_mul_eq_one (1 - algebraMap A C e + algebraMap A C e * c) ?_
    have h2 : algebraMap A C e * algebraMap A C e = algebraMap A C e := he.map _
    rw [map_add, map_sub, map_one, map_mul]
    linear_combination h + (1 - algebraMap A C a - c + algebraMap A C a * c) * h2
  have h3 : 1 - e ∈ m :=
    (hm.isPrime.mem_or_mem (he.mul_one_sub_self ▸ m.zero_mem :)).resolve_left hem
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ (add_mem h3 (m.mul_mem_left e ham))
    (IsLocalHom.map_nonunit _ h1))

variable [HasEtaleSections C] [IsLocalHom (algebraMap A C)] (hC : ∀ c : C, IsIdempotentElem c →
    ∃ a : A, IsIdempotentElem a ∧ algebraMap A C a = c)

include hC

/-- If every idempotent of a local algebra comes from the given ring, then its localisations at the
maximal ideals of the ring are local algebras over the localisations of the ring. -/
theorem isLocalRing_atPrime_tensorProduct (m : Ideal A) [hm : m.IsMaximal] :
    IsLocalRing (Localization.AtPrime m ⊗[A] C) ∧
      IsLocalHom (algebraMap (Localization.AtPrime m) (Localization.AtPrime m ⊗[A] C)) := by
  have hsurj := surjective_algebraMap_atPrime A m
  refine ⟨?_, ⟨fun s hs => ?_⟩⟩
  · have : Nontrivial (Localization.AtPrime m ⊗[A] C) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact notMem_of_isUnit_algebraMap A C m (a := 0) (isUnit_of_subsingleton _) m.zero_mem
    refine .of_isUnit_or_isUnit_one_sub_self fun z => ?_
    obtain ⟨c, rfl⟩ := Algebra.TensorProduct.includeRight_surjective C hsurj z
    obtain ⟨_, he, h1, h2⟩ := exists_isIdempotentElem_dvd (add_sub_cancel c 1)
    obtain ⟨a, -, rfl⟩ := hC _ he
    have key {a : A} (ha : a ∉ m) {c : C} (hc : c ∣ algebraMap A C a) :
        IsUnit (Algebra.TensorProduct.includeRight (R := A) (A := Localization.AtPrime m) c) := by
      refine isUnit_of_dvd_unit (map_dvd _ hc) ?_
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A (Localization.AtPrime m)]
      exact (IsLocalization.map_units _ (⟨a, ha⟩ : m.primeCompl)).map _
    by_cases ha : a ∈ m
    · refine .inr ?_
      rw [← map_one Algebra.TensorProduct.includeRight, ← map_sub]
      refine key (a := 1 - a) (fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_))
        (by rwa [map_sub, map_one])
      exact sub_add_cancel 1 a ▸ add_mem h ha
    · exact .inl (key ha h1)
  · obtain ⟨a, rfl⟩ := hsurj s
    rw [← IsScalarTower.algebraMap_apply] at hs
    exact IsLocalization.map_units _ (⟨a, notMem_of_isUnit_algebraMap A C m hs⟩ : m.primeCompl)

variable (B : Type u) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

/-- The localisations of an integral algebra at its maximal ideals stay local after the base
change. -/
theorem isLocalRing_tensorProduct_atPrime (n : Ideal B) [hn : n.IsMaximal] :
    IsLocalRing (Localization.AtPrime n ⊗[A] C) := by
  have := hasEtaleSections_of_isIntegral A B
  let m := n.under A
  let L := Localization.AtPrime m
  let _ : Algebra L (Localization.AtPrime n) := Localization.AtPrime.algebraOfLiesOver m n
  have : HasEtaleSections L := hasEtaleSections_of_surjective L (surjective_algebraMap_atPrime A m)
  have : Algebra.IsIntegral A (Localization.AtPrime n) :=
    .of_surjective (IsScalarTower.toAlgHom A B _) (surjective_algebraMap_atPrime B n)
  have : Algebra.IsIntegral L (Localization.AtPrime n) := .tower_top A
  obtain ⟨_, _⟩ := isLocalRing_atPrime_tensorProduct A C hC m
  have := isLocalRing_tensorProduct_of_isIntegral L (L ⊗[A] C) (Localization.AtPrime n)
  let e : (L ⊗[A] C) ⊗[L] Localization.AtPrime n ≃+* Localization.AtPrime n ⊗[A] C :=
    (Algebra.TensorProduct.comm L (L ⊗[A] C) (Localization.AtPrime n)).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange A L L (Localization.AtPrime n) C).toRingEquiv
  exact RingEquiv.isLocalRing (A := (L ⊗[A] C) ⊗[L] Localization.AtPrime n) e

/-- **Idempotents of integral algebras.**  Let `C` be a local algebra over `A` such that all étale
covers of `A` and `C` split and every idempotent of `C` comes from `A`.  Then the idempotents of
`B ⊗ C` are those of `B`, for every integral algebra `B` over `A`. -/
theorem isIdempotentElem_tensorProduct :
    (∀ e : B, IsIdempotentElem e → e ⊗ₜ[A] (1 : C) = 0 → e = 0) ∧
      ∀ z : B ⊗[A] C, IsIdempotentElem z → ∃ e : B, IsIdempotentElem e ∧ e ⊗ₜ 1 = z := by
  have := hasEtaleSections_of_isIntegral A B
  let φ (n : Ideal B) [n.IsMaximal] : B ⊗[A] C →ₐ[A] Localization.AtPrime n ⊗[A] C :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B (Localization.AtPrime n)) (AlgHom.id A C)
  refine ⟨fun e he h => ?_, fun z hz => ?_⟩
  · suffices hu : IsUnit (1 - e) from
      hu.mul_left_cancel (by rw [he.one_sub_mul_self, mul_zero])
    by_contra hu
    obtain ⟨n, hn, hne⟩ := exists_max_ideal_of_mem_nonunits hu
    have := isLocalRing_tensorProduct_atPrime A C hC B n
    have h1 : φ n ((1 - e) ⊗ₜ 1) = 1 := by
      rw [TensorProduct.sub_tmul, h, sub_zero]
      exact map_one _
    have h2 : algebraMap B (Localization.AtPrime n) (1 - e) = 0 := by
      have hen : e ∉ n := fun h => hn.ne_top ((Ideal.eq_top_iff_one _).2
        (sub_add_cancel 1 e ▸ add_mem hne h))
      refine (IsLocalization.map_units (Localization.AtPrime n)
        (⟨e, hen⟩ : n.primeCompl)).mul_left_cancel ?_
      rw [← map_mul, he.mul_one_sub_self, map_zero, mul_zero]
    exact zero_ne_one ((by simp [φ, h2] : φ n ((1 - e) ⊗ₜ 1) = 0).symm.trans h1)
  have hzero (n : Ideal B) [hn : n.IsMaximal] {z : B ⊗[A] C} (hz : φ n z = 0) :
      ∃ e : B, IsIdempotentElem e ∧ e ∉ n ∧ e ⊗ₜ 1 * z = 0 := by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff n.primeCompl
      (AlgebraTensorModule.rTensor A C (Algebra.linearMap B (Localization.AtPrime n)))).1 hz
    obtain ⟨e, he, hem, b, rfl⟩ := exists_isIdempotentElem_notMem B hn s.2
    refine ⟨_, he, hem, ?_⟩
    have hs : (s : B) • z = 0 := hs
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      at hs
    rw [← mul_one (1 : C), ← Algebra.TensorProduct.tmul_mul_tmul, mul_right_comm, hs, zero_mul]
  have := idempotent_induction (C := B) (P := fun e => ∃ f : B, IsIdempotentElem f ∧ f * e = f ∧
    f ⊗ₜ 1 = e ⊗ₜ 1 * z) ⟨0, .zero, zero_mul _, by simp⟩ (fun e f he hf ⟨g, hg, h, h'⟩ => ?_)
    (fun e f he hf h0 ⟨g, hg, h, h'⟩ ⟨g', hg', h₂, h₂'⟩ => ?_) fun n hn => ?_
  · obtain ⟨f, hf, -, h⟩ := this
    exact ⟨f, hf, h.trans (one_mul z)⟩
  · refine ⟨e * g, he.mul hg, ?_, ?_⟩
    · rw [mul_mul_mul_comm, he.eq, h]
    · rw [← mul_one (1 : C), ← Algebra.TensorProduct.tmul_mul_tmul, h', ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul]
  · have hgg : g * g' = 0 := by
      rw [← h, ← h₂, mul_assoc, mul_left_comm e, h0, mul_zero, mul_zero]
    refine ⟨g + g', ?_, ?_, ?_⟩
    · rw [IsIdempotentElem, add_mul, mul_add, mul_add, hgg, mul_comm g', hgg, hg.eq, hg'.eq,
        add_zero, zero_add]
    · have h3 : g * f = 0 := by rw [← h, mul_assoc, h0, mul_zero]
      have h4 : g' * e = 0 := by rw [← h₂, mul_assoc, mul_comm f, h0, mul_zero]
      rw [add_mul, mul_add, mul_add, h3, h4, h, h₂, add_zero, zero_add]
    · rw [TensorProduct.add_tmul, h', h₂', TensorProduct.add_tmul, add_mul]
  · have := isLocalRing_tensorProduct_atPrime A C hC B n
    rcases WeaklyEtale.eq_zero_or_one_of_isIdempotentElem (hz.map (φ n)) with h | h
    · obtain ⟨e, he, hem, h⟩ := hzero n h
      exact ⟨e, he, hem, 0, .zero, zero_mul _, by rw [h, TensorProduct.zero_tmul]⟩
    · obtain ⟨e, he, hem, h⟩ := hzero n (z := 1 - z)
        (by rw [map_sub, map_one]; exact sub_eq_zero.2 h.symm)
      refine ⟨e, he, hem, e, he, he, ?_⟩
      rwa [mul_sub, mul_one, sub_eq_zero] at h

end ComparisonTheorems.GeometricCanonicalBasis
