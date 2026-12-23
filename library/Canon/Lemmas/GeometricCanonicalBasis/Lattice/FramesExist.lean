import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AffineCover
import Canon.Lemmas.GeometricCanonicalBasis.Generation.NormalCover
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FiniteLevel
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FramesPullback

/-!
# Congruent frames of lisse sheaves on integral affine schemes

Let `A` be a noetherian domain and `F` a lisse sheaf of `ℚ̄_ℓ`-modules on its spectrum. The inverse
image of `F` on the spectrum of the integral closure `V` of `A` in an algebraic closure of the field
of fractions is free. The local bases of `F` and their transition matrices to a basis over `V` live
on affine schemes, so they are congruent at the points with the same image in the spectrum of a
finite extension `A'` of `A`.

## Main results

* `exists_algebra_coversTop`: affine schemes have coverings by finitely many affine schemes.
* `AdicSheaf.IsLisse.exists_congruentFrames`: a lisse sheaf has congruent frames on the spectrum of
  a finite and generically étale extension of `A`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {A B V : Type u} [CommRing A] [CommRing B] [CommRing V] [Algebra A B] [Algebra A V]

/-- An open and closed subset of a fibre product of affine schemes comes from a finite level. -/
theorem exists_finset_pullback_mem_iff (p : ℕ) [ExpChar A p]
    {D : Set (pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A V))) : Scheme.{u})} (hD : IsClopen D) :
    ∃ S : Finset V, ∀ (n : ℕ) (A' : Subalgebra A V), (∀ s ∈ S, s ^ p ^ n ∈ A') →
      ∀ q : pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (Spec.map (CommRingCat.ofHom (algebraMap A V))) ⟶
        pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (Spec.map (CommRingCat.ofHom (algebraMap A A'))),
      q ≫ pullback.fst _ _ = pullback.fst _ _ → q ≫ pullback.snd _ _ = pullback.snd _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap A' V)) → ∀ y y', q y = q y' → (y ∈ D ↔ y' ∈ D) := by
  let θ := pullbackSpecIso A B V
  obtain ⟨S, hS⟩ := exists_finset_mem_iff (A := A) (B := B) (V := V) p
    (D := θ.inv ⁻¹' D) (hD.preimage θ.inv.continuous)
  refine ⟨S, fun n A' hA q h₁ h₂ y y' hy ↦ ?_⟩
  let θ' := pullbackSpecIso A B A'
  let ρ : Spec (.of (B ⊗[A] V)) ⟶ Spec (.of (B ⊗[A] A')) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (.id A B) A'.val).toRingHom)
  have hρ : q = θ.hom ≫ ρ ≫ θ'.inv := by
    refine pullback.hom_ext (h₁.trans ?_) (h₂.trans ?_)
    · simp only [Category.assoc, θ', ρ, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      refine (pullbackSpecIso_hom_fst A B V).symm.trans (congrArg (θ.hom ≫ Spec.map ·) ?_)
      ext b
      simp
    · simp only [Category.assoc, θ', ρ, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      rw [← pullbackSpecIso_hom_snd A B V, Category.assoc, ← Spec.map_comp]
      refine congrArg (θ.hom ≫ Spec.map ·) ?_
      ext b
      simp
  have h₃ : ρ (θ.hom y) = ρ (θ.hom y') := by
    refine θ'.inv.homeomorph.injective ?_
    rw [hρ] at hy
    exact hy
  have h₅ : θ.inv (θ.hom y) ∈ D ↔ θ.inv (θ.hom y') ∈ D := hS n A' hA (θ.hom y) (θ.hom y') h₃
  rwa [Scheme.hom_inv_apply, Scheme.hom_inv_apply] at h₅

end

set_option backward.isDefEq.respectTransparency false in
/-- A covering sieve on an affine scheme contains a finite covering family of spectra. -/
theorem exists_algebra_coversTop {A : Type u} [CommRing A]
    {R : Sieve (Scheme.ProEt.mk (𝟙 (Spec (.of A))))}
    (hR : R ∈ Scheme.ProEt.topology (Spec (.of A)) _) :
    ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, Algebra A (B i))
      (_ : ∀ i, WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A (B i))))),
      (Scheme.ProEt.topology (Spec (.of A))).CoversTop (fun i ↦
        Scheme.ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap A (B i))))) ∧
      ∀ i, R (proEtToTop (.mk (Spec.map (CommRingCat.ofHom (algebraMap A (B i)))))) := by
  obtain ⟨n, V, f, hV, hf, hs⟩ := exists_affine_refinement
    (U := Scheme.ProEt.mk (𝟙 (Spec (.of A)))) (inferInstanceAs (IsAffine (Spec _))) hR
  let φ (i : Fin n) : CommRingCat.of A ⟶ Γ((V i).left, ⊤) :=
    Spec.preimage ((V i).left.isoSpec.inv ≫ (V i).hom)
  have hφ (i : Fin n) : Spec.map (φ i) = (V i).left.isoSpec.inv ≫ (V i).hom := Spec.map_preimage _
  let _ (i : Fin n) : Algebra A Γ((V i).left, ⊤) := (φ i).hom.toAlgebra
  have (i : Fin n) :
      WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A Γ((V i).left, ⊤)))) := by
    change WeaklyEtale (Spec.map (φ i))
    rw [hφ]
    infer_instance
  let W (i : Fin n) : (Spec (.of A)).ProEt :=
    .mk (Spec.map (CommRingCat.ofHom (algebraMap A Γ((V i).left, ⊤))))
  let a (i : Fin n) : W i ⟶ V i := MorphismProperty.Over.homMk (V i).left.isoSpec.inv (hφ i).symm
  refine ⟨n, fun i ↦ Γ((V i).left, ⊤), inferInstance, inferInstance, this, ?_, fun i ↦ ?_⟩
  · have hT : IsTerminal (Scheme.ProEt.mk (𝟙 (Spec (.of A)))) :=
      .ofUniqueHom proEtToTop fun _ _ ↦ proEtToTop_unique _ _
    have (i : Fin n) : QuasiCompact (proEtToTop (W i)).left :=
      inferInstanceAs (QuasiCompact (Spec.map _))
    have h := ofArrows_mem_precoverage_of_finite W (fun i ↦ proEtToTop (W i)) fun x ↦ by
      obtain ⟨y, hy⟩ := hs.surj x
      obtain ⟨i, v, rfl⟩ := (sigmaOpenCover fun i ↦ (V i).left).exists_eq y
      refine ⟨i, (V i).left.isoSpec.hom v, Eq.trans ?_ hy⟩
      rw [proEtToTop_unique (proEtToTop (W i)) (a i ≫ f i)]
      refine Eq.trans (congrArg (f i).left (Scheme.hom_inv_apply (V i).left.isoSpec v)) ?_
      exact congrArg (fun k : V i ⟶ _ ↦ k.left v) (disjointUnionι_desc V f i).symm
    refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ hT _).2
      (GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck h))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact ⟨i, ⟨𝟙 _⟩⟩
  · rw [proEtToTop_unique (proEtToTop _) (a i ≫ f i)]
    exact R.downward_closed (hf i) (a i)

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B V : Type u} [CommRing A] [CommRing B] [CommRing V]
  [Algebra A B] [Algebra A V] [WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
  {F : AdicSheaf ℓ (Spec (.of A))} {I : Type*} [Fintype I] [DecidableEq I]
  {e : I → ((AdicSheaf.pullback ℓ (Spec.map (CommRingCat.ofHom (algebraMap A V)))).obj F).val.obj
    (op (.mk (𝟙 _)))} (he : IsLocalBasis e) {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}

set_option backward.isDefEq.respectTransparency false in
/-- Over a finite level the transition matrix is congruent at the points with the same image. -/
theorem IsLocalBasis.exists_finset_isCongruent (p : ℕ) [ExpChar A p]
    {m : I → F.val.obj (op (.mk (Spec.map (CommRingCat.ofHom (algebraMap A B)))))}
    (hm : ∀ y, (he.matrix m y).det ≠ 0) (hE : ∀ y i j, he.matrix m y i j ∈ E) :
    ∃ S : Finset V, ∀ (n : ℕ) (A' : Subalgebra A V), (∀ s ∈ S, s ^ p ^ n ∈ A') →
      ∀ q : ((proEtBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A V)))).obj
          (.mk (Spec.map (CommRingCat.ofHom (algebraMap A B))))).left ⟶
        ((proEtBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A A')))).obj
          (.mk (Spec.map (CommRingCat.ofHom (algebraMap A B))))).left,
      q ≫ proEtBaseChangeFst _ _ = proEtBaseChangeFst _ _ →
      q ≫ ((proEtBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A A')))).obj
          (.mk (Spec.map (CommRingCat.ofHom (algebraMap A B))))).hom =
        ((proEtBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A V)))).obj
          (.mk (Spec.map (CommRingCat.ofHom (algebraMap A B))))).hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap A' V)) →
      ∀ y y', q y = q y' → IsCongruent E ((he.matrix m y)⁻¹ * he.matrix m y') := by
  classical
  let P := pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (Spec.map (CommRingCat.ofHom (algebraMap A V)))
  let N : P → Matrix I I (PadicAlgCl ℓ) := he.matrix m
  let D (y₀ : P) : Set P :=
    {y | ∀ i j, ‖((N y₀)⁻¹ * N y) i j - (1 : Matrix I I (PadicAlgCl ℓ)) i j‖ < 1}
  have hN : Continuous N := he.continuous_matrix m
  have hD (y₀ : P) : IsClopen (D y₀) := by
    simp only [D, Set.ofPred_forall]
    refine isClopen_iInter_of_finite fun i ↦ isClopen_iInter_of_finite fun j ↦ ?_
    have h : Continuous fun y ↦ ((N y₀)⁻¹ * N y) i j :=
      (continuous_const.matrix_mul hN).matrix_elem i j
    convert (IsUltrametricDist.isClopen_ball ((1 : Matrix I I (PadicAlgCl ℓ)) i j) 1).preimage h
    ext y
    simp [dist_eq_norm]
  have hy₀ (y₀ : P) : y₀ ∈ D y₀ := fun i j ↦ by
    rw [Matrix.nonsing_inv_mul _ (hm y₀).isUnit, sub_self, norm_zero]
    exact one_pos
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover D fun y ↦ (hD y).isOpen.mem_nhds (hy₀ y)
  choose S hS using fun y₀ ↦ exists_finset_pullback_mem_iff p (hD y₀)
  refine ⟨t.biUnion S, fun n A' hA q h₁ h₂ y y' hy ↦ ?_⟩
  obtain ⟨y₀, hy₀t, hy₁⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ (y : P)))
  have hy₂ := (hS y₀ n A' (fun s hs ↦ hA s (Finset.mem_biUnion.2 ⟨y₀, hy₀t, hs⟩)) q h₁ h₂ y y'
    hy).1 hy₁
  have hE' (y : P) (i j) : ((N y₀)⁻¹ * N y) i j ∈ E :=
    sum_mem fun k _ ↦ mul_mem (inv_apply_mem (hE y₀) i k) (hE y k j)
  have h₃ := (isCongruent_iff.2 fun i j ↦ ⟨hE' y i j, hy₁ i j⟩).inv.mul
    (isCongruent_iff.2 fun i j ↦ ⟨hE' y' i j, hy₂ i j⟩)
  rwa [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (hm y₀).isUnit, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (hm y₀).isUnit] at h₃

end

section

variable (A V : Type u) [CommRing A] [CommRing V] [Algebra A V] [Algebra.IsIntegral A V]

/-- The spectrum of an integral algebra is universally closed over that of the ring. -/
theorem universallyClosed_SpecMap_of_isIntegral :
    UniversallyClosed (Spec.map (CommRingCat.ofHom (algebraMap A V))) := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap A V))) :=
    IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  infer_instance

/-- The spectrum of an integral extension is surjective onto that of the ring. -/
theorem surjective_SpecMap_of_isIntegral [FaithfulSMul A V] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A V))) :=
  ⟨Algebra.IsIntegral.comap_surjective A V⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- A lisse sheaf on the spectrum of a noetherian domain has congruent frames on the spectrum of a
finite and generically étale extension. -/
theorem AdicSheaf.IsLisse.exists_congruentFrames {F : AdicSheaf ℓ (Spec (.of A))}
    (hF : F.IsLisse) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : Algebra A A') (_ : Module.Finite A A')
      (_ : FaithfulSMul A A') (a : A) (r : ℕ) (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
      (_ : FiniteDimensional ℚ_[ℓ] E), a ≠ 0 ∧
      Algebra.Etale A (Localization.Away (algebraMap A A' a)) ∧ Nonempty (CongruentFrames E
        ((AdicSheaf.pullback ℓ (Spec.map (CommRingCat.ofHom (algebraMap A A')))).obj F)
          (Fin r)) := by
  classical
  let K := FractionRing A
  let Ω := AlgebraicClosure K
  let V := integralClosure A Ω
  have : FaithfulSMul A Ω := .trans A K Ω
  have : FaithfulSMul A V := .tower_bot A V Ω
  let f := Spec.map (CommRingCat.ofHom (algebraMap A V))
  have hf : UniversallyClosed f := universallyClosed_SpecMap_of_isIntegral A V
  have hf' : Surjective f := surjective_SpecMap_of_isIntegral A V
  obtain ⟨I, hI, ⟨φ⟩⟩ := (hF.pullback f).exists_iso_free
  have := Fintype.ofFinite I
  obtain ⟨e, he⟩ := exists_isLocalBasis_of_iso_free φ
  replace he := he.reindex (Fintype.equivFin I).symm
  obtain ⟨n, B, _, _, _, hB, hm⟩ := exists_algebra_coversTop (he.basisSieve_mem (.mk (𝟙 _)))
  choose m hm using hm
  have h₁ (i : Fin n) (j j' : Fin (Fintype.card I)) :
      ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
        ∀ y, he.matrix (m i) y j j' ∈ E := by
    have : CompactSpace ((proEtBaseChange f).obj
        (.mk (Spec.map (CommRingCat.ofHom (algebraMap A (B i)))))).left :=
      inferInstanceAs (CompactSpace (Limits.pullback (Spec.map _) f :))
    exact exists_finiteDimensional ℓ
      (he.coord (proEtToTop _) (F.pullbackMap f (𝟙 _) (m i j)) j').down
  choose E' hE' hE using h₁
  let E := ⨆ i, ⨆ j, ⨆ j', E' i j j'
  have hE'' (i y j j') : he.matrix (m i) y j j' ∈ E :=
    le_iSup (fun i ↦ ⨆ j, ⨆ j', E' i j j') i (le_iSup (fun j ↦ ⨆ j', E' i j j') j
      (le_iSup (E' i j) j' (hE i j j' y)))
  have : FiniteDimensional ℚ_[ℓ] E := inferInstance
  choose S hS using fun i ↦ he.exists_finset_isCongruent (ringExpChar A) (hm i) (hE'' i)
  have : ExpChar K (ringExpChar A) :=
    expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A K) _
  obtain ⟨k, hk⟩ := exists_pow_mem_separableClosure (K := K) (ringExpChar A)
    (Finset.univ.biUnion fun i ↦ (S i).image ((↑) : V → Ω))
  let T : Finset V := Finset.univ.biUnion fun i ↦ (S i).image fun s ↦ s ^ ringExpChar A ^ k
  let A' : Subalgebra A V := Algebra.adjoin A T
  have hA' (i : Fin n) (s : V) (hs : s ∈ S i) : s ^ ringExpChar A ^ k ∈ A' :=
    Algebra.subset_adjoin
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hs⟩)
  have : Algebra.FiniteType A A' := (Subalgebra.fg_iff_finiteType _).1 ⟨T, rfl⟩
  have : Algebra.IsIntegral A A' :=
    ⟨fun x ↦ (isIntegral_algHom_iff A'.val Subtype.val_injective).1
      (Algebra.IsIntegral.isIntegral _)⟩
  have : Algebra.IsIntegral A' V := .tower_top A
  have : FaithfulSMul A A' := .tower_bot A A' V
  have : Module.Finite A A' := Algebra.IsIntegral.finite
  have hsep (x : A') : IsSeparable K (V.val (A'.val x)) := by
    let Q : Subalgebra A V :=
      ((separableClosure K Ω).toSubalgebra.restrictScalars A).comap V.val
    have hQ : A' ≤ Q := Algebra.adjoin_le fun t ht ↦ by
      obtain ⟨i, -, ht⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact hk s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hs⟩)
    exact mem_separableClosure_iff.1 (hQ x.2)
  obtain ⟨a, ha, ha'⟩ := exists_etale_away (A' := A') (ι := V.val.comp A'.val)
    (Subtype.val_injective.comp Subtype.val_injective) hsep
  refine ⟨A', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a,
    Fintype.card I, E, inferInstance, ha, ha', ?_⟩
  let f' := Spec.map (CommRingCat.ofHom (algebraMap A' V))
  have : UniversallyClosed f' := universallyClosed_SpecMap_of_isIntegral A' V
  have : Surjective f' := surjective_SpecMap_of_isIntegral A' V
  exact exists_congruentFrames_pullback he f' _ ((Spec.map_comp _ _).symm.trans rfl) hB m hE''
    fun i q h₁ h₂ ↦ hS i k A' (hA' i) q h₁ h₂

end ComparisonTheorems.GeometricCanonicalBasis
