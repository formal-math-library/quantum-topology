import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale
import Canon.Lemmas.StatementNotions.EtaleCohomology.EtaleLift
import Canon.Lemmas.StatementNotions.EtaleCohomology.EtaleProduct

/-!
# Quotients of rings over which étale covers split

If all étale covers of a ring split, then so do the coverings of its spectrum by two open subsets,
and so do the étale covers of each of its local quotient rings.
-/

universe u

open StatementNotions StatementNotions.EtaleCohomology TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type u} [CommRing C] [HasEtaleSections C]

/-- An étale algebra `B` whose spectrum covers the zeros of `g` has a section together with the
localisation at `g`. -/
theorem exists_algHom_prod (B : Type u) [CommRing B] [Algebra C B] [Algebra.Etale C B] {g : C}
    (h : ∀ p : PrimeSpectrum C, g ∈ p.asIdeal →
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap C B))) :
    Nonempty (B × Localization.Away g →ₐ[C] C) := by
  have : Algebra.Etale C (Localization.Away g) := .of_isLocalizationAway g
  have := etale_prod C B (Localization.Away g)
  have : Module.FaithfullyFlat C (B × Localization.Away g) := .of_comap_surjective fun p ↦ by
    by_cases hp : g ∈ p.asIdeal
    · obtain ⟨q, rfl⟩ := h p hp
      exact ⟨PrimeSpectrum.comap (RingHom.fst B (Localization.Away g)) q, rfl⟩
    · obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap
          (algebraMap C (Localization.Away g))) := by
        rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact ⟨PrimeSpectrum.comap (RingHom.snd B (Localization.Away g)) q, rfl⟩
  exact HasEtaleSections.nonempty_algHom _

omit [HasEtaleSections C] in
/-- A section on the localisation at `g` is divisible by `g`. -/
theorem dvd_algHom_zero_one {B : Type u} [CommRing B] [Algebra C B] {g : C}
    (s : B × Localization.Away g →ₐ[C] C) : g ∣ s (0, 1) := by
  refine ⟨s (0, IsLocalization.Away.invSelf g), ?_⟩
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext
  · simp
  · simp [Algebra.smul_def]

/-- If all étale covers of a ring split, then so do the coverings of its spectrum by two open
subsets. -/
theorem exists_isIdempotentElem_dvd {a b : C} (h : a + b = 1) :
    ∃ e : C, IsIdempotentElem e ∧ a ∣ e ∧ b ∣ 1 - e := by
  have : Algebra.Etale C (Localization.Away a) := .of_isLocalizationAway a
  obtain ⟨s⟩ := exists_algHom_prod (Localization.Away a) (g := b) fun p hp ↦ by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
    exact fun ha ↦ p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ add_mem ha hp))
  refine ⟨s (1, 0), ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul]
    simp
  · refine ⟨s (IsLocalization.Away.invSelf a, 0), ?_⟩
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext
    · simp [Algebra.smul_def]
    · simp
  · convert dvd_algHom_zero_one s
    rw [sub_eq_iff_eq_add, ← map_add, ← map_one s]
    simp [Prod.mk_one_one]

/-- A local quotient of a ring over which all étale covers split is a ring of this kind. -/
theorem hasEtaleSections_of_surjective (Y : Type u) [CommRing Y] [IsLocalRing Y] {f : C →+* Y}
    (hf : Function.Surjective f) : HasEtaleSections Y where
  nonempty_algHom E _ _ _ _ := by
    let J := RingHom.ker f
    let e : C ⧸ J ≃+* Y := f.quotientKerEquivOfSurjective hf
    let : Algebra C Y := f.toAlgebra
    let : Algebra (C ⧸ J) Y := e.toRingHom.toAlgebra
    have : IsScalarTower C (C ⧸ J) Y := .of_algebraMap_eq fun _ ↦ rfl
    let : Algebra (C ⧸ J) E := ((algebraMap Y E).comp (algebraMap (C ⧸ J) Y)).toAlgebra
    have : IsScalarTower (C ⧸ J) Y E := .of_algebraMap_eq fun _ ↦ rfl
    let : Algebra C E := ((algebraMap Y E).comp (algebraMap C Y)).toAlgebra
    have : IsScalarTower C Y E := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower C (C ⧸ J) E := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Etale (C ⧸ J) Y :=
      .of_equiv (A := C ⧸ J) (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)
    have : Algebra.Etale (C ⧸ J) E := .comp _ Y _
    obtain ⟨Q, _, hQ⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := E)
      (IsLocalRing.maximalIdeal Y)
    obtain ⟨B, _, _, _, P, hP, ⟨φ⟩⟩ := exists_etale_algHom_quotient J E ⟨Q, inferInstance⟩
    let N := (IsLocalRing.maximalIdeal Y).comap f
    have : N.IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
    have hPN : (PrimeSpectrum.comap (algebraMap C B) P).asIdeal = N := by
      rw [hP]
      ext c
      rw [Ideal.mem_comap, hQ.over]
      rfl
    have hopen : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap C B))) :=
      PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
    obtain ⟨_, ⟨s, rfl⟩, hsP, hs⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (Set.mem_range_self P) hopen
    obtain ⟨t, g, hg, h⟩ := ‹N.IsMaximal›.exists_inv (x := s) fun h ↦ hsP (hPN ▸ h)
    obtain ⟨σ⟩ := exists_algHom_prod B (g := g) fun p hp ↦ hs fun hs ↦
      p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ add_mem (p.asIdeal.mul_mem_left t hs) hp))
    have h₀ : f (σ (0, 1)) = 0 := by
      obtain ⟨z, hz⟩ := dvd_algHom_zero_one σ
      have h₁ : f (σ (0, 1)) ∈ IsLocalRing.maximalIdeal Y := by
        rw [hz, map_mul]
        exact Ideal.mul_mem_right _ _ hg
      have h₂ : IsUnit (1 - f (σ (0, 1))) :=
        IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h₁
      refine h₂.mul_left_cancel ?_
      rw [mul_zero, sub_mul, one_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_zero, mul_one,
        sub_self]
    have h₁ (b z) : f (σ (b, z)) = f (σ (b, 0)) := by
      rw [show (b, z) = (b, 0) + (0, z) * (0, 1) by simp, map_add, map_mul, map_add, map_mul, h₀,
        mul_zero, add_zero]
    let ψ : B →+* Y :=
      { toFun b := f (σ (b, 0))
        map_one' := by rw [← h₁ 1 1, Prod.mk_one_one, map_one, map_one]
        map_mul' b b' := by rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_zero]
        map_zero' := by rw [Prod.mk_zero_zero, map_zero, map_zero]
        map_add' b b' := by rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero] }
    have hψ (c : C) : ψ (algebraMap C B c) = f c := by
      refine (h₁ _ (algebraMap C _ c)).symm.trans ?_
      exact congrArg f (σ.commutes c)
    have hJ : J.map (algebraMap C B) ≤ RingHom.ker ψ :=
      Ideal.map_le_iff_le_comap.2 fun c hc ↦ (hψ c).trans hc
    let ρ : B ⧸ J.map (algebraMap C B) →+* Y := Ideal.Quotient.lift _ ψ fun b hb ↦ hJ hb
    refine ⟨⟨ρ.comp φ.toRingHom, fun y ↦ ?_⟩⟩
    obtain ⟨c, rfl⟩ := hf y
    refine (congrArg ρ (φ.commutes c)).trans (hψ c)

end

end ComparisonTheorems.GeometricCanonicalBasis
