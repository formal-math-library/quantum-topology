import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.LanglandsTheory.ChartDetect.SectionCover
import Canon.Lemmas.LanglandsTheory.LoopPosition.Shape
import Canon.Lemmas.LanglandsTheory.LoopPosition.Spreading

/-!
# The position on an open part of a family

A point of the Grassmannian of one point over a domain of finite type, with base changes, has one
dominant position over a non-empty open part of the parameters: over a larger such domain its
second bundle has a section, the loop of the move to it decomposes there as `a t^l b`, and the
points of the open part lift to the larger domain.

## Main results

* `LanglandsTheory.exists_ne_zero_forall_extend`: points in fields lift on an open part.
* `LanglandsTheory.exists_open_positionShape`: the shape over the fields there.
* `LanglandsTheory.exists_open_position`: the position of the rational points there.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands InfinityCat LanglandsStatement
open DerivedGeometry (ClassicalPrestack.hasBaseChanges ClassicalPrestack.hasBaseChanges_of_hom)
open LanglandsSpectral (graphsFunctionsIdeal)
open scoped TensorProduct PowerSeries LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- **Along an injective map of domains of finite type the points in algebraically closed fields
off some hypersurface lift.** -/
theorem exists_ne_zero_forall_extend {A D : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    (γ : A →ₐ[k] D) (hγ : Function.Injective γ) :
    ∃ g : A, g ≠ 0 ∧ ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (φ : A →ₐ[k] K),
      φ g ≠ 0 → ∃ ψ : D →ₐ[k] K, ψ.comp γ = φ := by
  let _ := γ.toRingHom.toAlgebra
  have : IsScalarTower k A D := .of_algebraMap_eq fun c => (γ.commutes c).symm
  have : Algebra.FiniteType A D := .of_restrictScalars_finiteType k A D
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨g, hg, hlift⟩ := exists_ne_zero_forall_mem_range_comap
    (f := algebraMap A D) (RingHom.FinitePresentation.of_finiteType.1
      (RingHom.finiteType_algebraMap.2 inferInstance))
    ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ hγ)⟩
  refine ⟨g, hg, fun K _ _ _ φ hφ => ?_⟩
  obtain ⟨Q, hQ⟩ := hlift ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ hφ
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k A K := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have hker : ∀ a, γ a ∈ Q.asIdeal ↔ φ a = 0 := fun a =>
    SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal hQ) a
  let p := RingHom.ker φ
  let γ' : A ⧸ p →ₐ[k] D ⧸ Q.asIdeal := Ideal.Quotient.liftₐ p
    ((Ideal.Quotient.mkₐ k Q.asIdeal).comp γ) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 ((hker a).2 ha)
  let φ' : A ⧸ p →ₐ[k] K := Ideal.Quotient.liftₐ p φ fun a ha => ha
  let M := FractionRing (D ⧸ Q.asIdeal)
  let γM : A ⧸ p →ₐ[k] M := (IsScalarTower.toAlgHom k (D ⧸ Q.asIdeal) M).comp γ'
  obtain ⟨N, _, _, a, b, hab⟩ := exists_extension_pair γM φ'
    ((IsFractionRing.injective (D ⧸ Q.asIdeal) M).comp (RingHom.lift_injective_of_ker_le_ideal _ _
      fun x hx => (hker x).1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)))
    (RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl)
  let δ : D →ₐ[k] N :=
    a.comp ((IsScalarTower.toAlgHom k (D ⧸ Q.asIdeal) M).comp (Ideal.Quotient.mkₐ k Q.asIdeal))
  have hδ : ∀ x, δ (γ x) = b (φ x) := fun x => AlgHom.congr_fun hab (Ideal.Quotient.mk p x)
  let _ := (b.comp φ).toRingHom.toAlgebra
  let bA : K →ₐ[A] N := { b.toRingHom with commutes' := fun _ => rfl }
  let δA : D →ₐ[A] N := { δ.toRingHom with commutes' := hδ }
  let T := K ⊗[A] D
  have : Nontrivial T :=
    (Algebra.TensorProduct.lift bA δA fun _ _ => .all _ _).toRingHom.domain_nontrivial
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  let := Ideal.Quotient.field n
  have : Algebra.FiniteType K (T ⧸ n) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K n) Ideal.Quotient.mk_surjective
  have : Module.Finite K (T ⧸ n) := finite_of_finite_type_of_isJacobsonRing _ _
  let z : T →ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K (T ⧸ n))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K n)
  refine ⟨((z.restrictScalars A).comp Algebra.TensorProduct.includeRight).restrictScalars k,
    AlgHom.ext fun x => ?_⟩
  exact ((z.restrictScalars A).comp (Algebra.TensorProduct.includeRight :
    D →ₐ[A] T)).commutes x

variable [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : RootedGrassmannianPoint k H X 0}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- A point over a domain of finite type has a base change along an injective map of such domains
at which a coordinate and a section of the second bundle exist. -/
theorem exists_baseChange_coordinate_section
    [IsDomain A.point.chain.algebra] [Algebra.FiniteType k A.point.chain.algebra]
    (hA : ClassicalPrestack.hasBaseChanges (RootedGrassmannianPoint.toAlgebra k H X 0) A) :
    ∃ (C : RootedGrassmannianPoint k H X 0) (f : A ⟶ C), IsDomain C.point.chain.algebra ∧
      Algebra.FiniteType k C.point.chain.algebra ∧ Function.Injective f.hom.chain.map.hom ∧
      (∃ ϖ : (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ) : Type u),
        graphsFunctionsIdeal (C.point.chain.discOn Set.univ) = Ideal.span {ϖ}) ∧
      ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ)) ⟶
          (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).tot,
        s ≫ (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).proj = 𝟙 _ := by
  let D₀ := A.point.chain.discOn Set.univ
  have : IsDomain D₀.algebra := ‹IsDomain A.point.chain.algebra›
  have : Algebra.FiniteType k D₀.algebra := ‹Algebra.FiniteType k A.point.chain.algebra›
  obtain ⟨A₁, _, _, _, _, ι, hι, -, hsec⟩ := exists_section_after_cover D₀ (punctured_discOn A)
    (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ))
  obtain ⟨g₁, hg₁, c, hc⟩ :=
    exists_coordinate (D := D₀) (punctured_discOn A) (card_points_eq_one A) ⊥
  let A₂ := Localization.Away (ι g₁)
  have hle : Submonoid.powers (ι g₁) ≤ nonZeroDivisors A₁ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ((map_ne_zero_iff ι hι).2 hg₁)
  have : IsDomain A₂ := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have : Algebra.FiniteType k A₂ :=
    Algebra.FiniteType.trans ‹Algebra.FiniteType k A₁›
      (inferInstance : Algebra.FiniteType A₁ A₂)
  let γ : A.point.chain.algebra →ₐ[k] A₂ := (IsScalarTower.toAlgHom k A₁ A₂).comp ι
  have key : ∀ (S : CommAlgCat.{u} k) (h : A₁ →ₐ[k] S) (m : A.point.chain.algebra ⟶ S),
      IsDomain S → Algebra.FiniteType k S → Function.Injective m.hom → h.comp ι = m.hom →
      IsUnit (m.hom g₁) → ∃ (C : RootedGrassmannianPoint k H X 0) (f : A ⟶ C),
        IsDomain C.point.chain.algebra ∧ Algebra.FiniteType k C.point.chain.algebra ∧
        Function.Injective f.hom.chain.map.hom ∧
        (∃ ϖ : (PuncturedDiscData.functionsFunctor.obj (C.point.chain.discOn Set.univ) : Type u),
          graphsFunctionsIdeal (C.point.chain.discOn Set.univ) = Ideal.span {ϖ}) ∧
        ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj
            (C.point.chain.discOn Set.univ)) ⟶
            (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).tot,
          s ≫ (C.point.chain.torsor ((ChainPoint.endNode C.isHecke).around Set.univ)).proj =
            𝟙 _ := by
    intro S h m hd hft hinj hm hu
    obtain ⟨C, f, hf⟩ := hA.1 m
    obtain rfl : C.point.chain.algebra = S :=
      @IsHomLift.codomain_eq _ _ _ _ (RootedGrassmannianPoint.toAlgebra k H X 0) _ _ _ _ m f hf
    obtain rfl : m = f.hom.chain.map :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (RootedGrassmannianPoint.toAlgebra k H X 0) A C m f hf
    let F := ChainPoint.pushDiscHom f.hom.chain (L := Set.univ) (L' := Set.univ)
      (Set.subset_univ _)
    obtain ⟨t, ht⟩ := hsec (C.point.chain.discOn Set.univ) F (punctured_discOn C) h hm
    let T := ChainPoint.pushTorsor f.hom.chain (L := Set.univ) (L' := Set.univ) (endNode_le_lift f)
    exact ⟨C, f, hd, hft, hinj,
      ⟨_, hc (C.point.chain.discOn Set.univ) F (punctured_discOn C) (card_points_eq_one C) hu⟩,
      T.isPullback.lift t (𝟙 _) (ht.trans (Category.id_comp _).symm), T.isPullback.lift_snd _ _ _⟩
  exact key (CommAlgCat.of k A₂) (IsScalarTower.toAlgHom k A₁ A₂) (CommAlgCat.ofHom γ) ‹_› ‹_›
    ((IsLocalization.injective A₂ hle).comp hι) rfl
    (IsLocalization.Away.algebraMap_isUnit (S := A₂) (ι g₁))

/-- **A family over a domain of finite type has one dominant shape over a non-empty open part.** -/
theorem exists_open_positionShape (hH : IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
    [IsDomain A.point.chain.algebra] [Algebra.FiniteType k A.point.chain.algebra]
    (hA : ClassicalPrestack.hasBaseChanges (RootedGrassmannianPoint.toAlgebra k H X 0) A) :
    ∃ g : A.point.chain.algebra, g ≠ 0 ∧ ∃ l : Λ →+ ℤ, P.IsDominant l ∧
      ∀ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B) (K : Type u) [Field K] [Algebra k K]
        [IsAlgClosed K], Nonempty (B.point.chain.algebra ≅ CommAlgCat.of k K) →
        f.hom.chain.map.hom g ≠ 0 → HasPositionShape B P l := by
  obtain ⟨C, f₀, _, _, hinj, ⟨ϖ, hϖ⟩, s, hs⟩ := exists_baseChange_coordinate_section hA
  obtain ⟨φ, ψ, hφ, hφc, hψ⟩ := exists_discSeries (punctured_discOn C) (card_points_eq_one C) hϖ
    C.offHom rfl
  obtain ⟨b, hb⟩ := (ChainMoves.existsUnique_isMove C.startNode_le_offNode
    ((ChainPoint.endNode C.isHecke).around_le_offPoints _) C.frame_proj hs).exists
  let R : Type u := C.point.chain.algebra
  let L := AlgebraicClosure (FractionRing R)
  let ιL : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  have hιL : Function.Injective ιL := by
    change Function.Injective (algebraMap R L)
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) L]
    exact (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R _)
  obtain ⟨l, hl, a, c, hac⟩ :=
    exists_cartan_extension P L hH (LoopGroup.map k H ιL (testPointsEquiv ψ b))
  obtain ⟨D, hD, hfg, a', c', he⟩ := exists_cartan_spreading P l ιL (testPointsEquiv ψ b) hac
  let γ : R →ₐ[k] D := (Subalgebra.inclusion hD).comp ιL.rangeRestrict
  have hγ : Function.Injective γ := fun x y h => hιL (congrArg Subtype.val h :)
  have : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).1 hfg
  obtain ⟨g, hg, hext⟩ := exists_ne_zero_forall_extend (γ.comp f₀.hom.chain.map.hom)
    (hγ.comp hinj)
  refine ⟨g, hg, l, hl, fun B f K _ _ _ ⟨e⟩ hfg' => ?_⟩
  let ε := CommAlgCat.algEquivOfIso e
  obtain ⟨η, hη⟩ := hext K (ε.toAlgHom.comp f.hom.chain.map.hom)
    (fun h => hfg' ((map_eq_zero_iff ε ε.injective).1 h))
  let q : C.point.chain.algebra ⟶ B.point.chain.algebra :=
    CommAlgCat.ofHom (ε.symm.toAlgHom.comp (η.comp γ))
  have hq : f₀.hom.chain.map ≫ q = f.hom.chain.map := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (congrArg ε.symm (AlgHom.congr_fun hη x)).trans (ε.symm_apply_apply _))
  let p₀ := RootedGrassmannianPoint.toAlgebra k H X 0
  have := hA.2 C f₀
  have : p₀.IsHomLift (p₀.map f₀ ≫ q) f := by
    rw [show p₀.map f₀ ≫ q = p₀.map f from hq]
    exact IsHomLift.map p₀ f
  let χ := Functor.IsStronglyCocartesian.map p₀ (p₀.map f₀) f₀ (f' := p₀.map f₀ ≫ q) rfl f
  have hχ : χ.hom.chain.map = q := (@IsHomLift.eq_of_isHomLift _ _ _ _ p₀ _ _ q χ
    (Functor.IsStronglyCocartesian.map_isHomLift p₀ (p₀.map f₀) f₀ rfl f)).symm
  let θ : D →ₐ[k] B.point.chain.algebra := ε.symm.toAlgHom.comp η
  refine hasPositionShape_of_loop χ hϖ φ hφ hφc ψ hψ hb
    (a' := ArcGroup.map k H θ a') (b' := ArcGroup.map k H θ c') ?_
  rw [hχ]
  have h := congrArg (LoopGroup.map k H θ) he
  rw [map_mul, map_mul] at h
  have harc : ∀ y : ArcGroup k H D, LoopGroup.map k H θ (ArcGroup.toLoopGroup k H D y) =
      ArcGroup.toLoopGroup k H _ (ArcGroup.map k H θ y) := fun y => by
    refine Points.toAlgHom_injective (AlgHom.ext fun x => ?_)
    simp only [ArcGroup.toLoopGroup, ArcGroup.map, LoopGroup.map, Points.toAlgHom_pointsMap,
      AlgHom.comp_apply]
    refine HahnSeries.ext (funext fun n => ?_)
    change θ ((HahnSeries.ofPowerSeries ℤ D _).coeff n) =
      (HahnSeries.ofPowerSeries ℤ _ _).coeff n
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero θ
    · simp [PowerSeries.mapAlgHom_apply]
  rw [harc, harc, show LoopGroup.map k H θ (loopTranslation P l D) =
    loopTranslation P l B.point.chain.algebra from ?_] at h
  · refine Eq.trans ?_ h
    refine Points.toAlgHom_injective (AlgHom.ext fun x => ?_)
    simp only [LoopGroup.map, Points.toAlgHom_pointsMap, AlgHom.comp_apply]
    exact HahnSeries.ext (funext fun n => rfl)
  · rw [loopTranslation, loopTranslation, LoopGroup.map, pointsMap_cocharacterUnitPoint]
    congr 1
    refine Units.ext ((HahnSeries.map_single
      (θ : D →+* B.point.chain.algebra).toAddMonoidHom.toZeroHom (a := (1 : ℤ)) (r := 1)).trans ?_)
    exact congrArg _ (map_one θ)

/-- **The rational points of a non-empty open part of a family have one dominant position.** -/
theorem exists_open_position (hH : IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
    [IsDomain A.point.chain.algebra] [Algebra.FiniteType k A.point.chain.algebra]
    (hA : ClassicalPrestack.hasBaseChanges (RootedGrassmannianPoint.toAlgebra k H X 0) A) :
    ∃ g : A.point.chain.algebra, g ≠ 0 ∧ ∃ l : Λ →+ ℤ, P.IsDominant l ∧
      (∀ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B),
        Nonempty (B.point.chain.algebra ≅ CommAlgCat.of k k) →
        f.hom.chain.map.hom g ≠ 0 → B.HasPosition P l) ∧
      ∀ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B) (K : Type u) [Field K] [Algebra k K]
        [IsAlgClosed K], Nonempty (B.point.chain.algebra ≅ CommAlgCat.of k K) →
        f.hom.chain.map.hom g ≠ 0 → HasPositionShape B P l := by
  obtain ⟨g, hg, l, hl, hshape⟩ := exists_open_positionShape hH P hA
  exact ⟨g, hg, l, hl, fun B f hB hne => hasPosition_iff_shape.2 ⟨hB, hshape B f k hB hne⟩, hshape⟩

end LanglandsTheory

end
