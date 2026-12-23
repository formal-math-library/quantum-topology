/-
Smoothness of maps into Grassmannians from lifts of matrices.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.GraphPoints
import Canon.Lemmas.LanglandsSatake.Convolution.GraphLifting
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# Smooth maps to disjoint unions of Grassmannians

A map of schemes locally of finite presentation over a field into the union of the Grassmannians
of `K^κ` is smooth when near every point its value is the kernel of a matrix such that every lift
of the matrix along a square-zero extension comes from a lift of the point.

## Main results

* `LanglandsSatake.IsPointOf.map_ker`: the point of a kernel under a map of algebras.
* `LanglandsSatake.smooth_of_exists_matrix_lift`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

universe u v

namespace LanglandsSatake

/-- A map of algebras takes the point of the kernel of a matrix to that of the mapped matrix. -/
theorem IsPointOf.map_ker {K : Type u} [CommRing K] {ι : Type u} [Fintype ι] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] {n : Type v} [Fintype n] [DecidableEq n]
    {P : Matrix n ι A} {T : Matrix ι n A} (hT : P * T = 1)
    {z : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι).left}
    (hz : IsPointOf z (LinearMap.ker P.mulVecLin)) (φ : A →ₐ[K] B) :
    IsPointOf (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z)
      (LinearMap.ker (P.map φ).mulVecLin) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h := hz.map B
  have e := extendSubmodule_algHom (A := A) (B := A) (C := B) (N := LinearMap.ker P.mulVecLin)
    (Algebra.ofId A B) hT (extendSubmodule_self _)
  rw [e] at h
  exact h

/-- The map to the quotient by an ideal of square zero reflects units. -/
theorem isLocalHom_quotient_mk {C : Type u} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    IsLocalHom (Ideal.Quotient.mk I) :=
  ⟨fun _ hx => (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 hx⟩

/-- The spectrum of the quotient by an ideal of square zero is the whole spectrum. -/
theorem surjective_comap_quotient_mk {C : Type u} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
  intro p
  have hle : I ≤ p.asIdeal := fun x hx => p.2.mem_of_pow_mem 2 <| by
    have h := Ideal.pow_mem_pow hx 2
    rw [hI, Ideal.mem_bot] at h
    rw [h]
    exact zero_mem _
  have hq : p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact hle
  exact hq

variable {K : Type u} [Field K] {κ : Type u} [Fintype κ]

/-- Every point of the union of Grassmannians has an affine chart of finite type whose points are
points of kernels of right invertible matrices. -/
theorem exists_chart_latticeFactor (w : (latticeFactor K κ).left) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
      (i : Spec (CommRingCat.of A) ⟶ (latticeFactor K κ).left), IsOpenImmersion i ∧
      w ∈ Set.range i ∧
      i ≫ (latticeFactor K κ).hom = Spec.map (CommRingCat.ofHom (algebraMap K A)) ∧
      ∀ (C : Type u) [CommRing C] [Algebra K C] (ψ : A →ₐ[K] C),
        ∃ (d : ℕ) (M : Matrix (Fin d) κ C) (S : Matrix κ (Fin d) C), M * S = 1 ∧
          IsPointOf (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ i)
            (LinearMap.ker M.mulVecLin) := by
  classical
  obtain ⟨d, v, rfl⟩ := exists_latticeFactorι K κ w
  obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_basicOpen_coordinate K κ d).ge (Set.mem_univ v))
  let i := Proj.awayι (grading K κ d) _ (coordinate_mem_grading J) one_pos ≫ latticeFactorι K κ d
  have hi : i ≫ (latticeFactor K κ).hom = Spec.map (CommRingCat.ofHom (algebraMap K
      (HomogeneousLocalization.Away (grading K κ d) (coordinate (k := K) J)))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (latticeFactorι_hom K κ d)).trans ?_)
    rw [toBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  refine ⟨_, inferInstance, inferInstance, finiteType_away J, i, inferInstance, ?_, hi,
    fun C _ _ ψ => ?_⟩
  · have hmem : latticeFactorι K κ d v ∈ i.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
      exact ⟨v, hJ, rfl⟩
    exact hmem
  · have hb : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Proj.awayι (grading K κ d) _ (coordinate_mem_grading J) one_pos ≫ toBase K κ d =
          Spec.map (CommRingCat.ofHom (algebraMap K C)) := by
      rw [← latticeFactorι_hom K κ d, ← Category.assoc (Proj.awayι _ _ _ _), hi, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext ψ.commutes
    obtain ⟨M, hM, hMy⟩ := exists_chartPoint_eq J _ hb
    obtain ⟨S, hS⟩ := exists_rightInverse hM
    refine ⟨d, M, S, hS, d, ⟨chartPoint M J hM, point_toBase _ _ _ _⟩,
      pointsEquiv_chartPoint M J hM _, ?_⟩
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ latticeFactorι K κ d) hMy)

/-- **A map into the union of Grassmannians is smooth when its matrices lift.** -/
theorem smooth_of_exists_matrix_lift {X : Over (Spec (CommRingCat.of K))}
    [LocallyOfFinitePresentation X.hom] (f : X ⟶ latticeFactor K κ)
    (h : ∀ x : X.left, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B)
      (j : Spec (CommRingCat.of B) ⟶ X.left) (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (P : Matrix n κ B) (T : Matrix κ n B), IsOpenImmersion j ∧ x ∈ Set.range j ∧ P * T = 1 ∧
      IsPointOf (j ≫ f.left) (LinearMap.ker P.mulVecLin) ∧
      ∀ (C : Type u) [CommRing C] [Algebra K C] (I : Ideal C), I ^ 2 = ⊥ →
        ∀ (θ : B →ₐ[K] C ⧸ I) (W : Matrix n κ C), W.map (Ideal.Quotient.mk I) = P.map θ →
          ∃ z : Spec (CommRingCat.of C) ⟶ X.left,
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ z =
              Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ j ∧
            IsPointOf (z ≫ f.left) (LinearMap.ker W.mulVecLin)) :
    Smooth f.left := by
  classical
  -- near every point the map is one of affine schemes, formally smooth and finitely presented
  suffices key : ∀ x : X.left, ∃ (B : CommRingCat.{u}) (j : Spec B ⟶ X.left),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ Smooth (j ≫ f.left) by
    choose B j hj hx hs using key
    let 𝒰 : X.left.OpenCover := Scheme.Cover.mkOfCovers X.left (fun y => Spec (B y)) j
      (fun y => ⟨y, hx y⟩) (fun y => hj y)
    have := isZariskiLocalAtSource_smooth.{u}
    exact (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) 𝒰).2 hs
  intro x
  obtain ⟨B, _, _, j, n, _, _, P, T, hj, hx, hT, hP, hlift⟩ := h x
  obtain ⟨y, rfl⟩ := hx
  -- a chart of the target
  obtain ⟨A, _, _, _, i, _, hpi, hi, hchart⟩ := exists_chart_latticeFactor ((j ≫ f.left) y)
  obtain ⟨_, ⟨g, rfl⟩, hyg, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open (a := y) (ou := ((j ≫ f.left) ⁻¹ᵁ i.opensRange).isOpen) hpi
  let R : Type u := Localization.Away g
  let a : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B R))
  have : IsOpenImmersion a := IsOpenImmersion.of_isLocalization g
  obtain ⟨y', hy'⟩ : y ∈ Set.range a :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge hyg
  refine ⟨CommRingCat.of R, a ≫ j, inferInstance, ⟨y', by
    rw [Scheme.Hom.comp_apply, hy']⟩, ?_⟩
  have hrange : Set.range (a ≫ j ≫ f.left) ⊆ Set.range i := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hsub ((PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).le ⟨q, rfl⟩)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift i _ hrange)
  have hfac : Spec.map φ ≫ i = a ≫ j ≫ f.left := by
    rw [hφ]
    exact IsOpenImmersion.lift_fac _ _ _
  have hjX : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K B)) :=
    (congrArg (j ≫ ·) (Over.w f).symm).trans ((Category.assoc _ _ _).symm.trans hP.comp_hom)
  have hbase : ∀ r, φ.hom (algebraMap K A r) = algebraMap K R r := by
    have e : CommRingCat.ofHom (algebraMap K A) ≫ φ = CommRingCat.ofHom (algebraMap K R) := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← hi, ← Category.assoc, hfac, Category.assoc, Category.assoc, Over.w,
        hjX, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    intro r
    exact congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of R => t.hom r) e
  let _ : Algebra A R := φ.hom.toAlgebra
  have : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq fun r => (hbase r).symm
  -- finite presentation
  have : Algebra.FinitePresentation K R := by
    have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
      rw [IsScalarTower.algebraMap_eq K B R, CommRingCat.ofHom_comp, Spec.map_comp, ← hjX]
      infer_instance
    exact RingHom.finitePresentation_algebraMap.1
      ((LocallyOfFinitePresentation.SpecMap_iff _).1 this)
  have hfp : Algebra.FinitePresentation A R :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation K A R
  -- lifting
  have hfs : Algebra.FormallySmooth A R := by
    refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI θ => ?_
    let _ : Algebra K C := ((algebraMap A C).comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let q := Ideal.Quotient.mk I
    have : IsLocalHom q := isLocalHom_quotient_mk hI
    let yC : Spec (CommRingCat.of C) ⟶ (latticeFactor K κ).left :=
      Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ i
    -- the matrix of the point of the chart
    obtain ⟨d, M, S, hS, hy⟩ : ∃ (d : ℕ) (M : Matrix (Fin d) κ C) (S : Matrix κ (Fin d) C),
        M * S = 1 ∧ IsPointOf yC (LinearMap.ker M.mulVecLin) :=
      hchart C (IsScalarTower.toAlgHom K A C)
    let θB : B →ₐ[K] C ⧸ I := (θ.restrictScalars K).comp (IsScalarTower.toAlgHom K B R)
    have hcomp : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ K I).toRingHom) ≫ yC =
        Spec.map (CommRingCat.ofHom θB.toRingHom) ≫ j ≫ f.left := by
      have e : Spec.map (CommRingCat.ofHom θB.toRingHom) =
          Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ a := by
        rw [← Spec.map_comp]
        rfl
      rw [e, Category.assoc, ← hfac, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun r => (θ.commutes r).symm)
    have hker := (hy.map_ker hS (Ideal.Quotient.mkₐ K I)).submodule_unique
      (hcomp ▸ hP.map_ker hT θB)
    have hT' : P.map θB * T.map θB = 1 := by
      rw [← Matrix.map_mul, hT, Matrix.map_one _ (map_zero θB) (map_one θB)]
    obtain ⟨W, hW, hWker⟩ :=
      exists_ker_eq_of_ker_map_eq (q := q) Ideal.Quotient.mk_surjective hS hT' hker.symm
    obtain ⟨z, hz, hzW⟩ := hlift C I hI θB W hW
    have hzy : z ≫ f.left = yC := hzW.unique (hWker.symm ▸ hy)
    have hzr : Set.range z ⊆ Set.range (a ≫ j) := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨p', rfl⟩ := surjective_comap_quotient_mk hI p
      refine ⟨Spec.map (CommRingCat.ofHom θ.toRingHom) p', ?_⟩
      have e := congrArg (fun t : Spec (CommRingCat.of (C ⧸ I)) ⟶ X.left => t p') hz
      simp only [Scheme.Hom.comp_apply] at e ⊢
      rw [show z (PrimeSpectrum.comap q p') = _ from e]
      rfl
    obtain ⟨ζ, hζ⟩ := Spec.map_surjective (IsOpenImmersion.lift (a ≫ j) _ hzr)
    have hζz : Spec.map ζ ≫ a ≫ j = z := by
      rw [hζ]
      exact IsOpenImmersion.lift_fac _ _ _
    have hcomm : φ ≫ ζ = CommRingCat.ofHom (algebraMap A C) := by
      apply Spec.map_injective
      rw [← cancel_mono i, Spec.map_comp, Category.assoc, hfac, ← Category.assoc a,
        ← Category.assoc, hζz]
      exact hzy
    refine ⟨{ ζ.hom with
              commutes' := fun r => congrArg (fun t : CommRingCat.of A ⟶ CommRingCat.of C =>
                t.hom r) hcomm }, AlgHom.ext fun r => ?_⟩
    have e : ζ ≫ CommRingCat.ofHom q = CommRingCat.ofHom θ.toRingHom := by
      apply Spec.map_injective
      rw [← cancel_mono (a ≫ j), Spec.map_comp, Category.assoc, hζz, hz, ← Category.assoc]
      congr 1
      rw [← Spec.map_comp]
      rfl
    exact congrArg (fun t : CommRingCat.of R ⟶ CommRingCat.of (C ⧸ I) => t.hom r) e
  have hs : φ.hom.Smooth := by
    show Algebra.Smooth A R
    exact ⟨hfs, hfp⟩
  have : Smooth (Spec.map φ) := (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 hs
  rw [Category.assoc, ← hfac]
  infer_instance

end LanglandsSatake
