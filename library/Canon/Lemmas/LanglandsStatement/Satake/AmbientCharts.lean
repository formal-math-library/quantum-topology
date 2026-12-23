import Canon.Lemmas.AlgebraicGeometry.AffineChartSections
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ChartTransition
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints

/-!
# Affine-space charts of the lattice ambient varieties

For a dimension, a list of columns and a frame in every factor, the row spans of `M * g`, with `M`
the identity in those columns, form an open affine space of the ambient; these cover it.

## Main definitions

* `MatrixRealisation.frameChart`, `MatrixRealisation.frameChartEquiv`,
  `MatrixRealisation.frameCoordinates`: the charts, their functions and coordinates.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry

universe u

noncomputable section

namespace LanglandsStatement

section Factor

variable (K : Type u) [CommRing K] {ι : Type u} [Fintype ι] {d : Fin (Fintype.card ι + 1)}
  {J : Fin d → ι} (hJ : Function.Injective J)

include hJ in
theorem isUnit_det_normalMatrix :
    IsUnit ((Grassmannian.normalMatrix K J).submatrix id J).det := by
  rw [Grassmannian.normalMatrix_submatrix hJ, Matrix.det_one]
  exact isUnit_one

/-- The chart of the columns `J` in the union of the Grassmannians. -/
def latticeFactorChart :
    Spec (CommRingCat.of (MvPolynomial (Grassmannian.ChartVariables J) K)) ⟶
      (latticeFactor K ι).left :=
  Grassmannian.chartPoint (Grassmannian.normalMatrix K J) J (isUnit_det_normalMatrix K hJ) ≫
    latticeFactorι K ι d

theorem isIso_normalMatrix_liftPoint :
    IsIso (CommRingCat.ofHom (Grassmannian.liftPoint (Grassmannian.normalMatrix K J)
      (Grassmannian.isUnit_eval_normalMatrix (k := K) hJ)).toRingHom) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (Grassmannian.chartEquiv K hJ).symm.bijective

theorem isOpenImmersion_latticeFactorChart : IsOpenImmersion (latticeFactorChart K hJ) := by
  have := isIso_normalMatrix_liftPoint K hJ
  unfold latticeFactorChart Grassmannian.chartPoint Grassmannian.point
  infer_instance

theorem range_chartPoint_normalMatrix :
    Set.range (Grassmannian.chartPoint (k := K) (Grassmannian.normalMatrix K J) J
      (isUnit_det_normalMatrix K hJ)) =
      (Proj.basicOpen (Grassmannian.grading K ι d) (Grassmannian.coordinate J) :
        Set (Grassmannian.scheme K ι d)) := by
  have := isIso_normalMatrix_liftPoint K hJ
  refine Eq.trans ?_ (congrArg SetLike.coe
    (Proj.opensRange_awayι (Grassmannian.grading K ι d) (Grassmannian.coordinate J)
      (Grassmannian.coordinate_mem_grading J) one_pos))
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := (Spec.map (CommRingCat.ofHom (Grassmannian.liftPoint
      (Grassmannian.normalMatrix K J)
      (Grassmannian.isUnit_eval_normalMatrix (k := K) hJ)).toRingHom)).homeomorph.surjective w
    exact ⟨x, rfl⟩

theorem latticeFactorι_mem_range_chart (z : Grassmannian.scheme K ι d) :
    latticeFactorι K ι d z ∈ Set.range (latticeFactorChart K hJ) ↔
      z ∈ Proj.basicOpen (Grassmannian.grading K ι d) (Grassmannian.coordinate J) := by
  rw [← SetLike.mem_coe, ← range_chartPoint_normalMatrix K hJ, latticeFactorChart]
  constructor
  · rintro ⟨x, hx⟩
    rw [Scheme.Hom.comp_apply] at hx
    exact ⟨x, (latticeFactorι K ι d).isOpenEmbedding.injective hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [Scheme.Hom.comp_apply, hx]⟩

theorem eq_of_latticeFactorι_mem_range {d' : Fin (Fintype.card ι + 1)}
    {z : Grassmannian.scheme K ι d'}
    (h : latticeFactorι K ι d' z ∈ Set.range (latticeFactorChart K hJ)) : d' = d := by
  obtain ⟨x, hx⟩ := h
  rw [latticeFactorChart, Scheme.Hom.comp_apply] at hx
  exact (latticeFactorι_eq K ι hx).symm

end Factor

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : Type u) [CommRing K] {d : ρ.AmbientDim N}
  {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) K)

include hJ in
theorem isUnit_det_productNormal (j : Fin ρ.count) :
    IsUnit ((Grassmannian.productNormal J K j).submatrix id (J j)).det := by
  rw [Grassmannian.productNormal_submatrix hJ, Matrix.det_one]
  exact isUnit_one

include hJ in
theorem isUnit_det_map_productNormal {S : Type u} [CommRing S] {F : Type*}
    [FunLike F (MvPolynomial (Grassmannian.ProductVariables J) K) S]
    [RingHomClass F (MvPolynomial (Grassmannian.ProductVariables J) K) S] (f : F)
    (j : Fin ρ.count) :
    IsUnit (((Grassmannian.productNormal J K j).map f).submatrix id (J j)).det := by
  rw [Matrix.submatrix_map, Grassmannian.productNormal_submatrix hJ,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
  exact isUnit_one

/-- The chart of the columns `J`: matrices with the identity in those columns. -/
def standardChart :
    Spec (CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables J) K)) ⟶
      (ρ.latticeAmbient N K).left :=
  ρ.ambientPoint N (Grassmannian.productNormal J K) J (ρ.isUnit_det_productNormal N K hJ)

theorem standardChart_hom :
    ρ.standardChart N K hJ ≫ (ρ.latticeAmbient N K).hom =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) :=
  (ρ.ambientPoint_hom N _ _ _).trans (by rw [MvPolynomial.algebraMap_eq])

theorem standardChart_factor (j : Fin ρ.count) :
    ρ.standardChart N K hJ ≫ ρ.ambientFactor N K j =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K)
        (Sigma.mk (β := fun j => Grassmannian.ChartVariables (J j)) j)).toRingHom) ≫
        latticeFactorChart K (hJ j) := by
  rw [standardChart, ambientPoint_factor, latticeFactorChart, ← Category.assoc]
  congr 1
  exact (Grassmannian.point_map _ _ _ one_pos _).symm

theorem isOpenImmersion_standardChart : IsOpenImmersion (ρ.standardChart N K hJ) := by
  have := fun j => isOpenImmersion_latticeFactorChart K (hJ j)
  exact isOpenImmersion_productChart (Y := fun j => latticeFactor K (ρ.Slots j N))
    (fun j => latticeFactorChart K (hJ j))
    (fun j => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (latticeFactorι_hom K (ρ.Slots j N) (d j))).trans
        ((Grassmannian.point_toBase _ _ _ _).trans (by rw [MvPolynomial.algebraMap_eq]))))
    (ρ.standardChart N K hJ) (ρ.standardChart_hom N K hJ) (ρ.standardChart_factor N K hJ)

/-- The standard chart consists of the points lying in the chart of `J` in every factor. -/
theorem mem_range_standardChart (x : (ρ.latticeAmbient N K).left) :
    x ∈ Set.range (ρ.standardChart N K hJ) ↔
      ∀ j, ρ.ambientFactor N K j x ∈ Set.range (latticeFactorChart K (hJ j)) := by
  have := fun j => isOpenImmersion_latticeFactorChart K (hJ j)
  refine (Set.ext_iff.1 (range_productChart (Y := fun j => latticeFactor K (ρ.Slots j N))
    (fun j => latticeFactorChart K (hJ j))
    (fun j => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (latticeFactorι_hom K (ρ.Slots j N) (d j))).trans
        ((Grassmannian.point_toBase _ _ _ _).trans (by rw [MvPolynomial.algebraMap_eq]))))
    (ρ.standardChart N K hJ) (ρ.standardChart_hom N K hJ)
    (ρ.standardChart_factor N K hJ)) x).trans Set.mem_iInter

/-- Every point of the ambient lies in the standard chart of some columns. -/
theorem exists_mem_range_standardChart (x : (ρ.latticeAmbient N K).left) :
    ∃ (d : ρ.AmbientDim N) (J : ∀ j, Fin (d j) → ρ.Slots j N)
      (hJ : ∀ j, Function.Injective (J j)), x ∈ Set.range (ρ.standardChart N K hJ) := by
  have h : ∀ j, ∃ (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (J : Fin d → ρ.Slots j N)
      (hJ : Function.Injective J),
      ρ.ambientFactor N K j x ∈ Set.range (latticeFactorChart K hJ) := fun j => by
    obtain ⟨d, z, hz⟩ := exists_latticeFactorι K (ρ.Slots j N) (ρ.ambientFactor N K j x)
    obtain ⟨J, hJz⟩ := Opens.mem_iSup.1
      ((Grassmannian.iSup_basicOpen_coordinate K (ρ.Slots j N) d).ge (Opens.mem_top z))
    have hinj : Function.Injective J := by
      intro a b hab
      by_contra ne
      refine hJz ?_
      have h0 : Grassmannian.coordinate (k := K) J = 0 := Subtype.ext (by
        rw [Grassmannian.coe_coordinate, Grassmannian.minorInAmbient,
          Matrix.det_zero_of_column_eq ne (fun i => by simp [hab]), map_zero]
        rfl)
      rw [h0]
      exact zero_mem _
    exact ⟨d, J, hinj, hz ▸ (latticeFactorι_mem_range_chart K hinj z).2 hJz⟩
  choose d J hJ hx using h
  exact ⟨d, J, hJ, (ρ.mem_range_standardChart N K hJ x).2 hx⟩

theorem map_frame_rightInverse {K' : Type u} [CommRing K'] (φ : K →+* K') (j : Fin ρ.count) :
    ∃ D, (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map φ * D = 1 :=
  ⟨(↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map φ, by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The change of frame of the ambient over a ring over `K`. -/
def frameMap (K' : Type u) [CommRing K'] [Algebra K K'] :
    (ρ.latticeAmbient N K').left ⟶ (ρ.latticeAmbient N K').left :=
  ρ.ambientMap N (RingHom.id K')
    (fun j => (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K'))
    (ρ.map_frame_rightInverse N K g (algebraMap K K'))

instance isIso_frameMap (K' : Type u) [CommRing K'] [Algebra K K'] :
    IsIso (ρ.frameMap N K g K') := by
  have h : ∀ (g₁ g₂ : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) K),
      (∀ j, g₁ j * g₂ j = 1) → ρ.frameMap N K g₁ K' ≫ ρ.frameMap N K g₂ K' = 𝟙 _ := by
    intro g₁ g₂ hg
    have e : ∀ j, (g₁ j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') *
        ((g₂ j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K')).map
          (RingHom.id K') = 1 := fun j => by
      rw [RingHom.coe_id, Matrix.map_id, ← Matrix.map_mul, ← Units.val_mul, hg, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    unfold frameMap
    rw [ρ.ambientMap_comp N _ _ _ (RingHom.id K') _ _ fun j => ⟨1, by rw [mul_one, e j]⟩]
    simp only [RingHom.comp_id, e]
    exact ρ.ambientMap_one N _
  exact ⟨ρ.frameMap N K (fun j => (g j)⁻¹) K', h _ _ fun j => mul_inv_cancel _,
    h _ _ fun j => inv_mul_cancel _⟩

/-- The chart of the columns `J` in the frames `g`: the row spans of `M * g` with `M` the identity
in those columns. -/
def frameChart :
    Spec (CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables J) K)) ⟶
      (ρ.latticeAmbient N K).left :=
  ρ.standardChart N K hJ ≫ ρ.frameMap N K g K

instance isOpenImmersion_frameChart : IsOpenImmersion (ρ.frameChart N K hJ g) := by
  have := ρ.isOpenImmersion_standardChart N K hJ
  unfold frameChart
  infer_instance

theorem frameChart_hom :
    ρ.frameChart N K hJ g ≫ (ρ.latticeAmbient N K).hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (MvPolynomial (Grassmannian.ProductVariables J) K))) := by
  rw [frameChart, Category.assoc, frameMap, ambientMap_hom,
    show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id,
    standardChart_hom, MvPolynomial.algebraMap_eq]

/-- In the standard frames the chart is the standard one. -/
theorem frameChart_one : ρ.frameChart N K hJ (fun _ => 1) = ρ.standardChart N K hJ := by
  have h : ρ.frameMap N K (fun _ => 1) K = 𝟙 _ := by
    simp only [frameMap, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    exact ρ.ambientMap_one N _
  rw [frameChart, h, Category.comp_id]

/-- A chart is an affine open. -/
theorem isAffineOpen_frameChart : IsAffineOpen (ρ.frameChart N K hJ g).opensRange :=
  isAffineOpen_opensRange _

attribute [local instance] sectionsAlgebra

/-- The functions on a chart are the polynomials in the entries. -/
def frameChartEquiv : MvPolynomial (Grassmannian.ProductVariables J) K ≃ₐ[K]
    Γ((ρ.latticeAmbient N K).left, (ρ.frameChart N K hJ g).opensRange) :=
  chartSectionsAlgEquiv _ (ρ.frameChart_hom N K hJ g)

/-- The coordinates of a chart, in any order of the entries. -/
def frameCoordinates {n : ℕ} (e : Grassmannian.ProductVariables J ≃ Fin n) :
    CoordinateSystem K Γ((ρ.latticeAmbient N K).left, (ρ.frameChart N K hJ g).opensRange)
      (Fin n) :=
  CoordinateSystem.ofMvPolynomial
    ((MvPolynomial.renameEquiv K e).symm.trans (ρ.frameChartEquiv N K hJ g))

theorem frameCoordinates_coord {n : ℕ} (e : Grassmannian.ProductVariables J ≃ Fin n)
    (p : Grassmannian.ProductVariables J) :
    (ρ.frameCoordinates N K hJ g e).coord (e p) =
      ρ.frameChartEquiv N K hJ g (MvPolynomial.X p) := by
  rw [frameCoordinates, CoordinateSystem.ofMvPolynomial_coord, AlgEquiv.trans_apply]
  congr 1
  rw [AlgEquiv.symm_apply_eq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

/-- The coordinates of a chart identify its functions with all polynomials. -/
theorem bijective_aeval_frameCoordinates {n : ℕ} (e : Grassmannian.ProductVariables J ≃ Fin n) :
    Function.Bijective (MvPolynomial.aeval (ρ.frameCoordinates N K hJ g e).coord :
      MvPolynomial (Fin n) K →ₐ[K] _) :=
  CoordinateSystem.bijective_aeval_ofMvPolynomial _

/-- The centre of a chart is the point of the rows `J` of the frames. -/
theorem centre_frameChart (J' : ∀ j, Fin (d j) → ρ.Slots j N)
    (h : ∀ j, IsUnit (((g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).submatrix
      (J j) id).submatrix id (J' j)).det) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K)
        (fun _ : Grassmannian.ProductVariables J => (0 : K))).toRingHom) ≫
        ρ.frameChart N K hJ g =
      ρ.ambientPoint N (fun j => (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).submatrix (J j) id)
        J' h := by
  classical
  have h1 : ∀ j, (Grassmannian.productNormal J K j).map (MvPolynomial.aeval (R := K)
      fun _ : Grassmannian.ProductVariables J => (0 : K)) =
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K).submatrix (J j) id := fun j => by
    refine Grassmannian.map_productNormal J hJ _ ?_ fun p => ?_
    · ext a b
      simp [Matrix.one_apply, (hJ j).eq_iff]
    · rw [MvPolynomial.aeval_X, Matrix.submatrix_apply, id,
        Matrix.one_apply_ne fun e => p.2.2 ⟨p.1, e⟩]
  have h2 : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K).submatrix (J j) id *
      ((g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K)).map (algebraMap K K) =
      (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).submatrix (J j) id := fun j => by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [frameChart, standardChart, ← Category.assoc,
    ρ.map_ambientPoint (K := K) N _ _ _ _ fun j => ρ.isUnit_det_map_productNormal N K hJ _ j]
  simp only [h1]
  rw [frameMap, ρ.ambientPoint_ambientMap N (RingHom.id K) _ _ (RingHom.comp_id _) _ _ J' _
    fun j => by rw [h2]; exact h j]
  simp only [h2]

end MatrixRealisation

end LanglandsStatement
