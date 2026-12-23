/-
Direct images along proper morphisms with finite generic fibre, over large normal rings.
-/
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.FiniteCover
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.PushforwardLisse
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Direct images along morphisms with finite generic fibre

Let `A` be a domain and `Ω` an algebraic closure of its fraction field. Over a large subring `V` of
`Ω` that is integrally closed, a proper scheme over `A` with finite generic fibre becomes a disjoint
union of sections, up to nilpotent functions. So direct images of constructible complexes are lisse
over `V`.

## Main results

* `eventually_isLisse_pushforward`: the direct image from an affine scheme.
* `pushforwardLisse_of_isProper`: the direct image along a proper morphism with finite
  generic fibre.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Filter TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y Z S T Y' Y'' : Scheme.{u}}

section Affine

/-- The inverse image of a constructible complex on `Spec B` along a point of `B` with values in a
field is lisse over every large subring of the field. -/
theorem eventually_isLisse_pullback {A Ω B : Type u} [CommRing A] [Field Ω] [Algebra A Ω]
    [CommRing B] [Algebra A B] {M : AdicComplex ℓ (Spec (.of B))} (hM : M.IsConstructible)
    (φ : B →ₐ[A] Ω) : ∀ᶠ V : Subalgebra A Ω in largeSubalgebras A Ω, ∀ ψ : B →ₐ[A] V,
      V.val.comp ψ = φ →
        ((AdicComplex.pullback ℓ (Spec.map (CommRingCat.ofHom ψ.toRingHom))).obj M).IsLisse := by
  let I := RingHom.ker φ
  have : I.IsPrime := RingHom.ker_isPrime φ
  let i : Spec (.of (B ⧸ I)) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨U, hU, h⟩ := (hM.pullback i).exists_isLisse_pullback
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hbU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hU U.2
  let θ : B ⧸ I →ₐ[A] Ω := Ideal.kerLiftAlg φ
  have hb0 : θ b ≠ 0 := fun h0 ↦ hb (by
    rw [(map_eq_zero_iff θ (Ideal.kerLiftAlg_injective φ)).1 h0]
    exact Ideal.zero_mem _)
  filter_upwards [eventually_mem A (θ b)⁻¹] with V hV ψ hψ
  let χ : B ⧸ I →ₐ[A] V := Ideal.Quotient.liftₐ I ψ fun x hx ↦ Subtype.ext
    ((AlgHom.congr_fun hψ x).trans hx)
  have hχ : IsUnit (χ b) := by
    refine .of_mul_eq_one ⟨_, hV⟩ (Subtype.ext ?_)
    have : V.val.comp χ = θ := Ideal.Quotient.algHom_ext _ hψ
    exact (congrArg (· * _) (AlgHom.congr_fun this b)).trans (mul_inv_cancel₀ hb0)
  let t : Spec (.of V) ⟶ Spec (.of (B ⧸ I)) := Spec.map (CommRingCat.ofHom χ.toRingHom)
  have ht : Set.range t ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hbU fun hx ↦ x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hχ)
  have w : t ≫ i = Spec.map (CommRingCat.ofHom ψ.toRingHom) := (Spec.map_comp _ _).symm
  exact ObjectProperty.prop_of_iso AdicComplex.IsLisse ((AdicComplex.pullbackComp' w).symm.app M)
    (h.pullback_of_comp_eq (IsOpenImmersion.lift_fac U.ι t ht))

section Product

variable {R C : Type*} [CommRing R] [CommRing C] {n : ℕ} {s : C →+* (Fin n → R)}
  (hs : Function.Surjective s)

include hs

/-- If a ring is a power of `R` up to nilpotent elements, the factors cover its spectrum. -/
theorem exists_mem_range_comap (hker : RingHom.ker s ≤ nilradical C) (x : PrimeSpectrum C) :
    ∃ i, x ∈ Set.range (PrimeSpectrum.comap ((Pi.evalRingHom _ i).comp s)) := by
  rw [← Set.mem_iUnion, PrimeSpectrum.iUnion_range_comap_comp_evalRingHom,
    range_comap_of_surjective _ _ hs]
  exact hker.trans (nilradical_le_prime _)

/-- If a ring maps onto a power of `R`, the factors are disjoint in its spectrum. -/
theorem disjoint_range_comap : Pairwise fun i j ↦
    Disjoint (Set.range (PrimeSpectrum.comap ((Pi.evalRingHom _ i).comp s)))
      (Set.range (PrimeSpectrum.comap ((Pi.evalRingHom _ j).comp s))) := fun i j hij ↦ by
  obtain ⟨e, he⟩ := hs (Pi.single i 1)
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
  have h : e ∈ (PrimeSpectrum.comap ((Pi.evalRingHom _ j).comp s) z).asIdeal := by
    simp [he, hij.symm]
  rw [hz] at h
  exact y.2.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [he] using h))

end Product

/-- Let `B` be an algebra of finite type over a domain `A` that becomes finite over an algebraic
closure `Ω` of the fraction field. Over every large normal subring `V` of `Ω` the direct image of a
constructible complex on `Spec B` is lisse. -/
theorem eventually_isLisse_pushforward (A Ω B : Type u) [CommRing A] [IsDomain A] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] [Algebra.IsAlgebraic A Ω] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] [Module.Finite Ω (Ω ⊗[A] B)]
    {M : AdicComplex ℓ (Spec (.of B))} (hM : M.IsConstructible) :
    ∀ᶠ V : Subalgebra A Ω in largeSubalgebras A Ω, IsIntegrallyClosedIn V Ω →
      ((AdicComplex.pushforward ℓ (Spec.map (CommRingCat.ofHom (algebraMap V (V ⊗[A] B))))).obj
        ((AdicComplex.pullback ℓ (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : B →ₐ[A] V ⊗[A] B).toRingHom))).obj M)).IsLisse := by
  obtain ⟨a, ha, n, h⟩ := exists_surjective_pi_tensorProduct A Ω B
  have : Finite (B →ₐ[A] Ω) := Finite.of_injective (β := Ω ⊗[A] B →ₐ[Ω] Ω)
    (fun φ ↦ Algebra.TensorProduct.lift (AlgHom.id Ω Ω) φ fun _ _ ↦ .all _ _)
    fun φ ψ h ↦ AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun h (1 ⊗ₜ b)
  filter_upwards [eventually_mem A (algebraMap A Ω a)⁻¹,
    eventually_all.2 fun φ ↦ eventually_isLisse_pullback hM φ] with V hV hφ hV'
  obtain ⟨s, hs, hker⟩ := h V hV hV'
  let τ (i : Fin n) : Spec (.of V) ⟶ Spec (.of (V ⊗[A] B)) :=
    Spec.map (CommRingCat.ofHom ((Pi.evalRingHom _ i).comp s.toRingHom))
  have (i : Fin n) : IsClosedImmersion (τ i) :=
    IsClosedImmersion.spec_of_surjective _ ((Function.surjective_eval i).comp hs)
  refine AdicComplex.prop_pushforward_of_sections (τ := τ) (fun i ↦ ?_)
    (disjoint_range_comap hs) (exists_mem_range_comap hs hker.le) fun i ↦ ?_
  · exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun v ↦ congrFun (s.commutes v) i))).trans (Spec.map_id _))
  · let ψ : B →ₐ[A] V := (((Pi.evalAlgHom V _ i).comp s).restrictScalars A).comp
      Algebra.TensorProduct.includeRight
    exact ObjectProperty.prop_of_iso AdicComplex.IsLisse
      ((AdicComplex.pullbackComp' (Spec.map_comp _ _).symm).app M) (hφ (V.val.comp ψ) ψ rfl)

end Affine

/-- Fibre products with a morphism `t` may be computed on an open subset that contains the inverse
image of the image of `t`. -/
theorem isPullback_comp_of_range_subset {z : Z ⟶ S} {t : T ⟶ S} {j : Y ⟶ Z} [IsOpenImmersion j]
    (h : z ⁻¹' Set.range t ⊆ Set.range j) {p : Y' ⟶ Y} {q : Y' ⟶ T}
    (sq : IsPullback p q (j ≫ z) t) : IsPullback (p ≫ j) q z t := by
  have hs (s : PullbackCone z t) : Set.range s.fst ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact h ⟨s.snd x, congr($(s.condition.symm) x)⟩
  refine ⟨⟨by rw [Category.assoc, sq.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ sq.lift (IsOpenImmersion.lift j s.fst (hs s)) s.snd ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s m h₁ h₂ ↦ ?_⟩⟩
  · rw [IsOpenImmersion.lift_fac_assoc, s.condition]
  · rw [sq.lift_fst_assoc, IsOpenImmersion.lift_fac]
  · rw [sq.lift_snd]
  · refine sq.hom_ext ?_ (by rw [sq.lift_snd, h₂])
    rw [← cancel_mono j, sq.lift_fst, IsOpenImmersion.lift_fac, Category.assoc, h₁]

/-- The base change of a complex, followed by the direct image, does not depend on the choice of the
fibre product. -/
theorem AdicComplex.nonempty_iso_pushforward_pullback {y : Y ⟶ S} {t : T ⟶ S} {p : Y' ⟶ Y}
    {q : Y' ⟶ T} {p' : Y'' ⟶ Y} {q' : Y'' ⟶ T} (h : IsPullback p q y t) (h' : IsPullback p' q' y t)
    (K : AdicComplex ℓ Y) : Nonempty ((pushforward ℓ q).obj ((AdicComplex.pullback ℓ p).obj K) ≅
      (pushforward ℓ q').obj ((AdicComplex.pullback ℓ p').obj K)) := by
  let e := h.isoIsPullback _ _ h'
  let L := (AdicComplex.pullback ℓ p').obj K
  have : IsIso ((pullbackPushforwardAdjunction ℓ e.hom).unit.app L) := by
    have := (pullbackPushforwardAdjunction ℓ e.hom).isEquivalence_left_of_isEquivalence_right
    infer_instance
  exact ⟨(pushforward ℓ q).mapIso ((pullbackComp' (h.isoIsPullback_hom_fst _ _ h')).app K) ≪≫
    (pushforwardComp' (h.isoIsPullback_hom_snd _ _ h')).symm.app _ ≪≫
      (pushforward ℓ q').mapIso (asIso ((pullbackPushforwardAdjunction ℓ e.hom).unit.app L)).symm⟩

/-- If a morphism is affine over an open subset `U`, then the inverse images of the affine open
subsets of `U` are affine. -/
theorem isAffineOpen_preimage_of_le {z : Z ⟶ S} {U D : S.Opens} [IsAffineHom (z ∣_ U)]
    (hD : IsAffineOpen D) (h : D ≤ U) : IsAffineOpen (z ⁻¹ᵁ D) := by
  have h₁ := ((hD.preimage_of_isOpenImmersion U.ι (by simpa using h)).preimage
    (z ∣_ U)).image_of_isOpenImmersion (z ⁻¹ᵁ U).ι
  rwa [image_morphismRestrict_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.2 h] at h₁

/-- **Morphisms with finite generic fibre.** Let `z` be a proper morphism to the spectrum of a
domain `A` with finite generic fibre, and `Ω` an algebraic closure of the fraction field of `A`.
Over every large normal subring of `Ω` the derived direct images of constructible complexes along
`z` are lisse. -/
theorem pushforwardLisse_of_isProper {A : Type u} (Ω : Type u) [CommRing A]
    [IsDomain A] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [Algebra.IsAlgebraic A Ω] (z : Z ⟶ Spec (.of A)) [IsProper z]
    (hz : (z ⁻¹' {(⊥ : PrimeSpectrum A)}).Finite) {K : AdicComplex ℓ Z} (hK : K.IsConstructible) :
    AdicComplex.pushforwardLisse Ω z K := by
  obtain ⟨U, hU, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton z _ hz
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, haU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hU U.2
  have ha0 : algebraMap A Ω a ≠ 0 := fun h0 ↦ ha (by
    rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A Ω)).1 h0]
    exact Ideal.zero_mem _)
  let D : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen a
  -- the inverse image of `D` is the spectrum of an algebra `B`
  have hW : IsAffineOpen (z ⁻¹ᵁ D) :=
    isAffineOpen_preimage_of_le (U := U) (IsAffineOpen.Spec_basicOpen a) haU
  have hqf : LocallyQuasiFinite (hW.fromSpec ≫ z) := by
    have h : Set.range hW.fromSpec ⊆ Set.range (z ⁻¹ᵁ U).ι := by
      rw [hW.range_fromSpec, Scheme.Opens.range_ι]
      exact Set.preimage_mono (f := z) haU
    rw [← IsOpenImmersion.lift_fac _ _ h, Category.assoc, ← morphismRestrict_ι]
    infer_instance
  let φ := Spec.preimage (hW.fromSpec ≫ z)
  have hφ : Spec.map φ = hW.fromSpec ≫ z := Spec.map_preimage _
  let B : Type u := Γ(Z, z ⁻¹ᵁ D)
  let _ : Algebra A B := φ.hom.toAlgebra
  have : Algebra.QuasiFinite A B :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite) (φ := φ)).1 (hφ.symm ▸ hqf)
  have : Algebra.FiniteType A B :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).1 (hφ.symm ▸ inferInstance)
  have : Module.Finite Ω (Ω ⊗[A] B) := Algebra.QuasiFinite.iff_of_isArtinianRing.1 inferInstance
  filter_upwards [eventually_isLisse_pushforward A Ω B (hK.pullback hW.fromSpec),
    eventually_mem A (algebraMap A Ω a)⁻¹] with V h hV hV' Z' p q sq
  have sq₁ : IsPullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[A] V ⊗[A] B).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap V (V ⊗[A] B)))) (hW.fromSpec ≫ z)
      (Spec.map (CommRingCat.ofHom (algebraMap A V))) :=
    hφ ▸ (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A V B)).flip
  have haV : IsUnit (algebraMap A V a) :=
    .of_mul_eq_one ⟨_, hV⟩ (Subtype.ext (mul_inv_cancel₀ ha0))
  have ht : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A V))) ⊆ D := by
    rintro _ ⟨x, rfl⟩
    exact fun hx ↦ x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx haV)
  obtain ⟨e⟩ := AdicComplex.nonempty_iso_pushforward_pullback (isPullback_comp_of_range_subset
    (hW.range_fromSpec ▸ Set.preimage_mono (f := z) ht) sq₁) sq K
  exact ObjectProperty.prop_of_iso AdicComplex.IsLisse ((AdicComplex.pushforward ℓ _).mapIso
    ((AdicComplex.pullbackComp' rfl).symm.app K) ≪≫ e) (h hV')

end ComparisonTheorems.GeometricCanonicalBasis
