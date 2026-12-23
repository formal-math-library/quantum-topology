import Canon.Lemmas.GeometricCanonicalBasis.OpenCover

/-!
# Coverings for the pro-étale topology

A sieve on an object `V` of the small pro-étale site of a scheme is covering if every point of `V`
has an affine open neighbourhood that is the union of the images of finitely many quasi-compact
members of the sieve.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {S : Scheme.{u}} {V : S.ProEt}

set_option backward.isDefEq.respectTransparency false in
/-- A morphism between weakly étale schemes over `S` is weakly étale. -/
instance weaklyEtale_left {T : S.ProEt} (f : T ⟶ V) : WeaklyEtale f.left := by
  have : WeaklyEtale (f.left ≫ V.hom) := by
    rw [show f.left ≫ V.hom = T.hom from Over.w f.hom]
    infer_instance
  exact .of_comp _ V.hom

set_option backward.isDefEq.respectTransparency false in
/-- A family of objects over `V` is covering if the underlying family of morphisms of schemes is
a quasi-compact covering. -/
theorem ofArrows_mem_precoverage {ι : Type*} (T : ι → S.ProEt) (f : ∀ i, T i ⟶ V)
    (hf : Presieve.ofArrows (fun i ↦ (T i).left) (fun i ↦ (f i).left) ∈
      Scheme.qcPrecoverage V.left) (h : ∀ x : V.left, ∃ i, x ∈ Set.range (f i).left) :
    Presieve.ofArrows T f ∈ Scheme.ProEt.precoverage S V := by
  unfold Scheme.ProEt.precoverage
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  exact ⟨hf, (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨h, fun i ↦ weaklyEtale_left (f i)⟩⟩

/-- A finite jointly surjective family of quasi-compact morphisms is covering. -/
theorem ofArrows_mem_precoverage_of_finite {ι : Type*} [Finite ι] (T : ι → S.ProEt)
    (f : ∀ i, T i ⟶ V) [∀ i, QuasiCompact (f i).left]
    (h : ∀ x : V.left, ∃ i, x ∈ Set.range (f i).left) :
    Presieve.ofArrows T f ∈ Scheme.ProEt.precoverage S V := by
  refine ofArrows_mem_precoverage T f ?_ h
  let 𝒰 : V.left.Cover (Scheme.precoverage ⊤) :=
    { I₀ := ι
      X i := (T i).left
      f i := (f i).left
      mem₀ := (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨h, fun _ ↦ trivial⟩ }
  have : Finite 𝒰.I₀ := ‹_›
  have (i : 𝒰.I₀) : QuasiCompact (𝒰.f i) := inferInstanceAs (QuasiCompact (f i).left)
  exact Scheme.presieve₀_mem_qcPrecoverage_iff.2
    (QuasiCompactCover.of_finite (𝒰 := 𝒰))

instance (U : V.left.Opens) : IsOpenImmersion (proEtOpenι V U).left :=
  inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι U))

set_option backward.isDefEq.respectTransparency false in
/-- A sieve on `V` is covering if every point of `V` has an affine open neighbourhood that is the
union of the images of finitely many compact members of the sieve. -/
theorem mem_topology_of_forall_exists (R : Sieve V)
    (h : ∀ x : V.left, ∃ (U : V.left.Opens) (n : ℕ) (T : Fin n → S.ProEt) (f : ∀ i, T i ⟶ V),
      x ∈ U ∧ IsAffineOpen U ∧ (∀ i, R (f i)) ∧ (∀ i, CompactSpace (T i).left) ∧
        ⋃ i, Set.range (f i).left = U) : R ∈ Scheme.ProEt.topology S V := by
  choose U n T f hx hU hR hT hf using h
  refine (Scheme.ProEt.topology S).transitive (mem_topology_of_opens U (fun x ↦ ⟨x, hx x⟩)
    (.ofArrows _ fun x ↦ proEtOpenι V (U x)) fun x ↦ Sieve.ofArrows_mk _ _ x) R ?_
  rintro Y _ ⟨Z, a, _, ⟨x⟩, rfl⟩
  rw [Sieve.pullback_comp]
  refine (Scheme.ProEt.topology S).pullback_stable a ?_
  have hfU (i : Fin (n x)) : Set.range (f x i).left ⊆ Set.range (U x).ι := by
    rw [Scheme.Opens.range_ι, ← hf]
    exact Set.subset_iUnion (fun i ↦ Set.range (f x i).left) i
  let g (i : Fin (n x)) : T x i ⟶ proEtOpen V (U x) :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift (U x).ι (f x i).left (hfU i)) <| by
      refine (IsOpenImmersion.lift_fac_assoc (U x).ι _ (hfU i) V.hom).trans ?_
      exact Over.w (f x i).hom
  have hg (i : Fin (n x)) : g i ≫ proEtOpenι V (U x) = f x i := by
    exact MorphismProperty.Over.Hom.ext (IsOpenImmersion.lift_fac (U x).ι _ (hfU i))
  have (i : Fin (n x)) : QuasiCompact (g i).left := by
    have : IsAffine (proEtOpen V (U x)).left := hU x
    infer_instance
  refine (Scheme.ProEt.topology S).superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_precoverage_of_finite (T x) g ?_))
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    rw [Sieve.pullback_apply, hg]
    exact hR x i
  · rintro ⟨y, hy⟩
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 ((hf x).ge hy)
    refine ⟨i, z, (U x).ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun φ : (T x i).left ⟶ V.left ↦ φ z)
      (IsOpenImmersion.lift_fac (U x).ι _ (hfU i))).trans hz

set_option backward.isDefEq.respectTransparency false in
/-- A covering sieve on a compact object contains a finite jointly surjective family. -/
theorem exists_finite_of_mem_topology [CompactSpace V.left] {R : Sieve V}
    (hR : R ∈ Scheme.ProEt.topology S V) :
    ∃ (n : ℕ) (T : Fin n → S.ProEt) (f : ∀ i, T i ⟶ V), (∀ i, R (f i)) ∧
      ∀ x : V.left, ∃ i, x ∈ Set.range (f i).left := by
  have : (Scheme.ProEt.precoverage S).HasIsos := by unfold Scheme.ProEt.precoverage; infer_instance
  have : (Scheme.ProEt.precoverage S).IsStableUnderBaseChange := by
    unfold Scheme.ProEt.precoverage; infer_instance
  have : (Scheme.ProEt.precoverage S).IsStableUnderComposition := by
    unfold Scheme.ProEt.precoverage; infer_instance
  obtain ⟨P, hP, hPR⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hR
  obtain ⟨ι, T, f, rfl⟩ := P.exists_eq_ofArrows
  unfold Scheme.ProEt.precoverage at hP
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hP
  let 𝒰 : PreZeroHypercover V.left := ⟨ι, fun i ↦ (T i).left, fun i ↦ (f i).left⟩
  have : QuasiCompactCover 𝒰 := Scheme.presieve₀_mem_qcPrecoverage_iff.1 hP.1
  obtain ⟨n, a, U, -, h⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact 𝒰
    (U := ⊤) isCompact_univ
  refine ⟨n, fun k ↦ T (a k), fun k ↦ f (a k), fun k ↦ hPR _ _ ⟨a k⟩, fun x ↦ ?_⟩
  obtain ⟨k, y, -, hy⟩ := Set.mem_iUnion.1 (h.ge (Set.mem_univ x))
  exact ⟨k, y, hy⟩

end ComparisonTheorems.GeometricCanonicalBasis
