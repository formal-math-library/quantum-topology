import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ChartTransitionFields
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts

/-!
# The action on the charts of the lattice ambient varieties

Where a family of matrices over an algebra `K'` keeps a chart, the map of that family is the one
of rings `Grassmannian.actionHom`, and the projection is `Grassmannian.projectionHom`. The action
of the jets is such a map.

## Main definitions

* `MatrixRealisation.sourceChart`, `MatrixRealisation.sourceChartEquiv`: the locus over `K'`.

## Main results

* `MatrixRealisation.opensRange_sourceChart_jets`, `MatrixRealisation.appLE_ambientAction`,
  `MatrixRealisation.appLE_ambientProjection`: the case of the jets.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry

universe u

noncomputable section

namespace LanglandsStatement

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : Type u) [CommRing K] {d : ρ.AmbientDim N}
  {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) K)

attribute [local instance] sectionsAlgebra

section Source

variable {K' : Type u} [CommRing K'] [Algebra K K']
  (C : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K')

/-- A family of matrices read in the frames. -/
def conjugate (j : Fin ρ.count) : Matrix (ρ.Slots j N) (ρ.Slots j N) K' :=
  (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') * C j *
    (↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K')

theorem conjugate_mul_frame (j : Fin ρ.count) :
    ρ.conjugate N K g C j * (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') =
      (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') * C j := by
  rw [conjugate, Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

theorem conjugate_rightInverse (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) :
    ∃ D, ρ.conjugate N K g C j * D = 1 := by
  obtain ⟨D, hD⟩ := hC j
  refine ⟨(g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') * D *
    (↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K'), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjugate_mul_frame,
    Matrix.mul_assoc _ (C j) D, hD, Matrix.mul_one, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- Read in the frames, matrices specialising to the identity still do. -/
theorem map_conjugate_eq_one {ε : K' →ₐ[K] K} {j : Fin ρ.count} (h : (C j).map ε = 1) :
    (ρ.conjugate N K g C j).map ε = 1 := by
  have e : ∀ A : Matrix (ρ.Slots j N) (ρ.Slots j N) K, (A.map (algebraMap K K')).map ε = A :=
    fun A => by ext a b; simp
  rw [conjugate, Matrix.map_mul, Matrix.map_mul, e, e, h, Matrix.mul_one, Units.mul_inv]

/-- A derivation with `δ C = C Ξ` has `δ C' = C' (g Ξ g⁻¹)` on the matrices read in the frames. -/
theorem map_derivation_conjugate (δ : Derivation K K' K') {j : Fin ρ.count}
    {Ξ : Matrix (ρ.Slots j N) (ρ.Slots j N) K}
    (h : (C j).map δ = C j * Ξ.map (algebraMap K K')) :
    (ρ.conjugate N K g C j).map δ = ρ.conjugate N K g C j *
      ((g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K) * Ξ *
        (↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) K)).map (algebraMap K K') := by
  have e : ∀ A : Matrix (ρ.Slots j N) (ρ.Slots j N) K, (A.map (algebraMap K K')).map δ = 0 :=
    fun A => by ext a b; simp
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    conjugate_mul_frame, conjugate, Grassmannian.map_derivation_mul,
    Grassmannian.map_derivation_mul, e, e, h]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]

/-- Changes of frame turn the map of a family into that of the family read in the frames. -/
theorem frameMap_ambientMap (hC : ∀ j, ∃ D, C j * D = 1) :
    ρ.frameMap N K g K' ≫ ρ.ambientMap N (algebraMap K K') C hC =
      ρ.ambientMap N (algebraMap K K') (ρ.conjugate N K g C)
          (ρ.conjugate_rightInverse N K g C hC) ≫ ρ.frameMap N K g K := by
  have h : ∀ j, ∃ E, (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') *
      (C j).map (RingHom.id K') * E = 1 := fun j => by
    obtain ⟨D, hD⟩ := hC j
    refine ⟨D * (↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K'), ?_⟩
    rw [RingHom.coe_id, Matrix.map_id, Matrix.mul_assoc, ← Matrix.mul_assoc (C j), hD,
      Matrix.one_mul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have e : ∀ j, (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K') *
      (C j).map (RingHom.id K') = ρ.conjugate N K g C j *
        ((g j : Matrix (ρ.Slots j N) (ρ.Slots j N) K).map (algebraMap K K)).map
          (algebraMap K K') := fun j => by
    rw [RingHom.coe_id, Matrix.map_id, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id,
      conjugate_mul_frame]
  unfold frameMap
  rw [ρ.ambientMap_comp N _ C hC (RingHom.id K') _ _ h,
    ρ.ambientMap_comp N (RingHom.id K) _ _ (algebraMap K K') _ _ fun j => e j ▸ h j]
  exact ρ.ambientMap_congr N (by rw [RingHom.id_comp, RingHom.comp_id]) (funext e) _ _

/-- Changes of frame commute with the projection. -/
theorem frameMap_projection :
    ρ.frameMap N K g K' ≫ ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) =
      ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) ≫
        ρ.frameMap N K g K := by
  rw [frameMap_ambientMap]
  refine congrArg (· ≫ ρ.frameMap N K g K) (ρ.ambientMap_congr N rfl (funext fun j => ?_) _ _)
  rw [conjugate, Matrix.mul_one, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

variable {K}

/-- Where the moved point of a matrix lies in the standard chart. -/
theorem ambientPoint_ambientMap_mem_range (hC : ∀ j, ∃ D, C j * D = 1) {R : Type u} [CommRing R]
    [Algebra K R] [Algebra K' R] [IsScalarTower K K' R]
    (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) R) (J₀ : ∀ j, Fin (d j) → ρ.Slots j N)
    (h : ∀ j, IsUnit ((M j).submatrix id (J₀ j)).det) (x : Spec (CommRingCat.of R)) :
    (ρ.ambientPoint (K := K') N M J₀ h ≫ ρ.ambientMap N (algebraMap K K') C hC) x ∈
        Set.range (ρ.standardChart N K hJ) ↔
      x ∈ PrimeSpectrum.basicOpen
        (∏ j, ((M j * (C j).map (algebraMap K' R)).submatrix id (J j)).det) := by
  have hφ : (algebraMap K' R).comp (algebraMap K K') = algebraMap K R :=
    (IsScalarTower.algebraMap_eq K K' R).symm
  refine (ρ.mem_range_standardChart N K hJ _).trans
    (Iff.trans ?_ (not_congr (Ideal.IsPrime.prod_mem_iff (hp := x.isPrime))).symm)
  simp only [Finset.mem_univ, true_and, not_exists]
  refine forall_congr' fun j => ?_
  rw [← Scheme.Hom.comp_apply, Category.assoc, ambientMap_factor, ← Category.assoc,
    ambientPoint_factor, Category.assoc, latticeFactorι_latticeFactorMap, ← Category.assoc,
    Scheme.Hom.comp_apply, latticeFactorι_mem_range_chart]
  change x ∈ Grassmannian.chartPoint (M j) (J₀ j) (h j) ⁻¹ᵁ
    (Grassmannian.substitution (d j) (algebraMap K K') (C j) (hC j) ⁻¹ᵁ
      Proj.basicOpen (Grassmannian.grading K (ρ.Slots j N) (d j))
        (Grassmannian.coordinate (J j))) ↔ _
  rw [Grassmannian.substitution, Proj.map_preimage_basicOpen, Grassmannian.chartPoint,
    Grassmannian.point_preimage_basicOpen _ _ one_pos _
      (GradedFunLike.map_mem _ (Grassmannian.coordinate_mem_grading (J j))) one_pos,
    Grassmannian.eval_substitutionHom hφ, Grassmannian.eval_coordinate]
  rfl

variable (K) in
/-- The projection takes exactly the standard chart into the standard chart. -/
theorem projection_mem_range_standardChart (y : (ρ.latticeAmbient N K').left) :
    ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) y ∈
        Set.range (ρ.standardChart N K hJ) ↔
      y ∈ Set.range (ρ.standardChart N K' hJ) := by
  rw [mem_range_standardChart, mem_range_standardChart]
  refine forall_congr' fun j => ?_
  obtain ⟨d', z, hz⟩ := exists_latticeFactorι K' (ρ.Slots j N) (ρ.ambientFactor N K' j y)
  rw [← Scheme.Hom.comp_apply, ambientMap_factor, Scheme.Hom.comp_apply, ← hz,
    ← Scheme.Hom.comp_apply (latticeFactorι K' (ρ.Slots j N) d'),
    latticeFactorι_latticeFactorMap, Scheme.Hom.comp_apply]
  by_cases hd : d' = d j
  swap
  · exact iff_of_false (fun h => hd (eq_of_latticeFactorι_mem_range K (hJ j) h))
      fun h => hd (eq_of_latticeFactorι_mem_range K' (hJ j) h)
  subst hd
  rw [latticeFactorι_mem_range_chart, latticeFactorι_mem_range_chart]
  change z ∈ Grassmannian.substitution (d j) (algebraMap K K')
    (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K') ⟨1, one_mul 1⟩ ⁻¹ᵁ
      Proj.basicOpen (Grassmannian.grading K (ρ.Slots j N) (d j))
        (Grassmannian.coordinate (J j)) ↔ _
  rw [Grassmannian.substitution, Proj.map_preimage_basicOpen,
    show Grassmannian.substitutionHom (d j) (algebraMap K K')
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K') (Grassmannian.coordinate (J j)) =
      Grassmannian.coordinate (k := K') (J j) from Subtype.ext (by
        rw [Grassmannian.substitutionHom_coordinate, Grassmannian.coe_coordinate,
          Grassmannian.minorInAmbient, Grassmannian.substitutedMatrix,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one])]

variable (K) in
/-- The locus over `K'` of the chart which the matrices take into the chart. -/
def sourceChart : Spec (CommRingCat.of (Grassmannian.SourceRing J (ρ.conjugate N K g C))) ⟶
    (ρ.latticeAmbient N K').left :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Grassmannian.ProductVariables J) K')
      (Grassmannian.SourceRing J (ρ.conjugate N K g C)))) ≫
    ρ.standardChart N K' hJ ≫ ρ.frameMap N K g K'

instance isOpenImmersion_sourceChart : IsOpenImmersion (ρ.sourceChart N K hJ g C) := by
  have := ρ.isOpenImmersion_standardChart N K' hJ
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Grassmannian.ProductVariables J) K')
        (Grassmannian.SourceRing J (ρ.conjugate N K g C))))) :=
    IsOpenImmersion.of_isLocalization (Grassmannian.minorProduct J (ρ.conjugate N K g C))
  unfold sourceChart
  infer_instance

theorem sourceChart_eq :
    ρ.sourceChart N K hJ g C =
      ρ.ambientPoint (K := K') N (fun j => (Grassmannian.productNormal J K' j).map
          (algebraMap _ (Grassmannian.SourceRing J (ρ.conjugate N K g C)))) J
        (fun j => ρ.isUnit_det_map_productNormal N K' hJ _ j) ≫ ρ.frameMap N K g K' := by
  rw [sourceChart, ← Category.assoc]
  congr 1
  exact ρ.map_ambientPoint (K := K') N _ _ _ (IsScalarTower.toAlgHom K'
    (MvPolynomial (Grassmannian.ProductVariables J) K')
    (Grassmannian.SourceRing J (ρ.conjugate N K g C))) _

/-- On the locus the map of the matrices is `actionHom`. -/
theorem sourceChart_ambientMap (hC : ∀ j, ∃ D, C j * D = 1) :
    ρ.sourceChart N K hJ g C ≫ ρ.ambientMap N (algebraMap K K') C hC =
      Spec.map (CommRingCat.ofHom
        (Grassmannian.actionHom J K (ρ.conjugate N K g C)).toRingHom) ≫
        ρ.frameChart N K hJ g := by
  rw [sourceChart_eq, Category.assoc, frameMap_ambientMap, frameChart, ← Category.assoc,
    ← Category.assoc]
  congr 1
  have e : ∀ j, (Grassmannian.productNormal J K' j).map
      (algebraMap _ (Grassmannian.SourceRing J (ρ.conjugate N K g C))) *
        (ρ.conjugate N K g C j).map (algebraMap K' _) =
      Grassmannian.sourceMatrix J (ρ.conjugate N K g C) j := fun j => by
    rw [Grassmannian.sourceMatrix, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  rw [ρ.ambientPoint_ambientMap N (algebraMap K K') _ _
    (IsScalarTower.algebraMap_eq K K' _).symm _ J J _ fun j => by
      rw [e]; exact Grassmannian.isUnit_det_sourceMatrix J _ j]
  rw [standardChart, ρ.map_ambientPoint (K := K) N _ _ _ _ fun j => by
    rw [Grassmannian.map_actionHom_productNormal _ hJ, Grassmannian.actionMatrix_submatrix,
      Matrix.det_one]
    exact isUnit_one]
  simp only [e, Grassmannian.map_actionHom_productNormal _ hJ]
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [ambientPoint_hom, ambientPoint_hom]
  · rw [ambientPoint_factor, ambientPoint_factor]
    refine congrArg (· ≫ latticeFactorι K (ρ.Slots j N) (d j)) ?_
    exact (Grassmannian.chartPoint_mul (k := K) _
      (Matrix.isUnit_nonsing_inv_det _ (Grassmannian.isUnit_det_sourceMatrix J _ j)) _ _ _).symm

/-- On the locus the projection is `projectionHom`. -/
theorem sourceChart_projection :
    ρ.sourceChart N K hJ g C ≫
        ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) =
      Spec.map (CommRingCat.ofHom
        (Grassmannian.projectionHom J K (ρ.conjugate N K g C)).toRingHom) ≫
        ρ.frameChart N K hJ g := by
  rw [sourceChart_eq, Category.assoc, frameMap_projection, frameChart, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [ρ.ambientPoint_ambientMap N (algebraMap K K') _ _
    (IsScalarTower.algebraMap_eq K K' _).symm _ J J _ fun j => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      exact ρ.isUnit_det_map_productNormal N K' hJ _ j]
  rw [standardChart,
    ρ.map_ambientPoint (K := K) N _ _ _ _ fun j => ρ.isUnit_det_map_productNormal N K hJ _ j]
  simp only [Grassmannian.map_projectionHom_productNormal _ hJ,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- The locus is where the projection and the map both land in the chart. -/
theorem opensRange_sourceChart (hC : ∀ j, ∃ D, C j * D = 1) :
    (ρ.sourceChart N K hJ g C).opensRange =
      ρ.ambientMap N (algebraMap K K') C hC ⁻¹ᵁ (ρ.frameChart N K hJ g).opensRange ⊓
        ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) ⁻¹ᵁ
          (ρ.frameChart N K hJ g).opensRange := by
  refine le_antisymm (le_inf (opensRange_le_preimage _ (ρ.sourceChart_ambientMap N hJ g C hC))
    (opensRange_le_preimage _ (ρ.sourceChart_projection N hJ g C))) ?_
  rintro y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨y₀, rfl⟩ := (ρ.frameMap N K g K').homeomorph.surjective y
  have hinj := (ρ.frameMap N K g K).homeomorph.injective
  have hv' : ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) y₀ ∈
      Set.range (ρ.standardChart N K hJ) := by
    refine ⟨v, hinj ?_⟩
    change (ρ.frameChart N K hJ g) v = _
    rw [hv]
    exact congrArg (fun f : (ρ.latticeAmbient N K').left ⟶ _ => f y₀)
      (ρ.frameMap_projection N K g)
  obtain ⟨x, rfl⟩ := (ρ.projection_mem_range_standardChart N K hJ y₀).1 hv'
  have hu' : (ρ.standardChart N K' hJ ≫ ρ.ambientMap N (algebraMap K K') (ρ.conjugate N K g C)
      (ρ.conjugate_rightInverse N K g C hC)) x ∈ Set.range (ρ.standardChart N K hJ) := by
    refine ⟨u, hinj ?_⟩
    change (ρ.frameChart N K hJ g) u = _
    rw [hu]
    exact congrArg (fun f : (ρ.latticeAmbient N K').left ⟶ _ => f (ρ.standardChart N K' hJ x))
      (ρ.frameMap_ambientMap N K g C hC)
  have hx : x ∈ PrimeSpectrum.basicOpen
      (Grassmannian.minorProduct J (ρ.conjugate N K g C)) := by
    have := (ρ.ambientPoint_ambientMap_mem_range N hJ _ _ _ _ _ x).1 hu'
    rwa [Grassmannian.minorProduct, ← MvPolynomial.algebraMap_eq]
  obtain ⟨w, hw⟩ := (Set.ext_iff.1 (PrimeSpectrum.localization_away_comap_range
    (Grassmannian.SourceRing J (ρ.conjugate N K g C))
    (Grassmannian.minorProduct J (ρ.conjugate N K g C))) x).2 hx
  refine ⟨w, ?_⟩
  exact congrArg (fun z => ρ.frameMap N K g K' (ρ.standardChart N K' hJ z)) hw

/-- The locus is an affine open. -/
theorem isAffineOpen_sourceChart : IsAffineOpen (ρ.sourceChart N K hJ g C).opensRange :=
  isAffineOpen_opensRange _

theorem sourceChart_hom :
    ρ.sourceChart N K hJ g C ≫ ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj
        (ρ.latticeAmbient N K')).hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (Grassmannian.SourceRing J (ρ.conjugate N K g C)))) := by
  change ρ.sourceChart N K hJ g C ≫ (ρ.latticeAmbient N K').hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap K K')) = _
  rw [sourceChart_eq, Category.assoc, frameMap, reassoc_of% (ρ.ambientMap_hom N (RingHom.id K')
    _ _), show CommRingCat.ofHom (RingHom.id K') = 𝟙 _ from rfl, Spec.map_id, Category.id_comp,
    reassoc_of% (ρ.ambientPoint_hom (K := K') N _ _ _), ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

/-- The functions on the locus. -/
def sourceChartEquiv : Grassmannian.SourceRing J (ρ.conjugate N K g C) ≃ₐ[K]
    Γ(((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj
      (ρ.latticeAmbient N K')).left, (ρ.sourceChart N K hJ g C).opensRange) :=
  chartSectionsAlgEquiv (X := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj
    (ρ.latticeAmbient N K')) (ρ.sourceChart N K hJ g C) (ρ.sourceChart_hom N hJ g C)

/-- Pulling functions of the chart back along the map of the matrices. -/
theorem appLE_ambientMap_frameChartEquiv (hC : ∀ j, ∃ D, C j * D = 1)
    (f : MvPolynomial (Grassmannian.ProductVariables J) K) :
    (ρ.ambientMap N (algebraMap K K') C hC).appLE (ρ.frameChart N K hJ g).opensRange
        (ρ.sourceChart N K hJ g C).opensRange
        (opensRange_le_preimage _ (ρ.sourceChart_ambientMap N hJ g C hC))
        (ρ.frameChartEquiv N K hJ g f) =
      ρ.sourceChartEquiv N hJ g C (Grassmannian.actionHom J K (ρ.conjugate N K g C) f) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (chartSections_naturality _ (ρ.sourceChart_ambientMap N hJ g C hC))) f

/-- Pulling functions of the chart back along the projection. -/
theorem appLE_projection_frameChartEquiv
    (f : MvPolynomial (Grassmannian.ProductVariables J) K) :
    (ρ.ambientMap N (algebraMap K K') (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩)).appLE
        (ρ.frameChart N K hJ g).opensRange (ρ.sourceChart N K hJ g C).opensRange
        (opensRange_le_preimage _ (ρ.sourceChart_projection N hJ g C))
        (ρ.frameChartEquiv N K hJ g f) =
      ρ.sourceChartEquiv N hJ g C (Grassmannian.projectionHom J K (ρ.conjugate N K g C) f) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (chartSections_naturality _ (ρ.sourceChart_projection N hJ g C))) f

end Source

section Jets

variable (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)

/-- The matrices of the jets read in the frames. -/
abbrev frameJetMatrix (j : Fin ρ.count) :
    Matrix (ρ.Slots j N) (ρ.Slots j N) (JetAlgebra k H (2 * N)) :=
  ρ.conjugate N k g (fun j => ρ.jetMatrix j N) j

/-- The locus of the jets is where the action and the projection land in the chart. -/
theorem opensRange_sourceChart_jets :
    (ρ.sourceChart N k hJ g fun j => ρ.jetMatrix j N).opensRange =
      (ρ.ambientAction N).left ⁻¹ᵁ (ρ.frameChart N k hJ g).opensRange ⊓
        (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹ᵁ
          (ρ.frameChart N k hJ g).opensRange := by
  rw [ambientAction_left_eq_ambientMap, ambientProjection_left_eq_ambientMap]
  exact ρ.opensRange_sourceChart N hJ g _ fun j => ρ.jetMatrix_rightInverse j N

/-- The action on the functions of a chart. -/
theorem appLE_ambientAction (f : MvPolynomial (Grassmannian.ProductVariables J) k)
    (e : (ρ.sourceChart N k hJ g fun j => ρ.jetMatrix j N).opensRange ≤
      (ρ.ambientAction N).left ⁻¹ᵁ (ρ.frameChart N k hJ g).opensRange) :
    (ρ.ambientAction N).left.appLE (ρ.frameChart N k hJ g).opensRange _ e
        (ρ.frameChartEquiv N k hJ g f) =
      ρ.sourceChartEquiv N hJ g (fun j => ρ.jetMatrix j N)
        (Grassmannian.actionHom J k (ρ.frameJetMatrix N g) f) := by
  revert e
  rw [ambientAction_left_eq_ambientMap]
  exact fun _ => ρ.appLE_ambientMap_frameChartEquiv N hJ g _
    (fun j => ρ.jetMatrix_rightInverse j N) f

/-- The projection on the functions of a chart. -/
theorem appLE_ambientProjection (f : MvPolynomial (Grassmannian.ProductVariables J) k)
    (e : (ρ.sourceChart N k hJ g fun j => ρ.jetMatrix j N).opensRange ≤
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹ᵁ
        (ρ.frameChart N k hJ g).opensRange) :
    (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left.appLE
        (ρ.frameChart N k hJ g).opensRange _ e (ρ.frameChartEquiv N k hJ g f) =
      ρ.sourceChartEquiv N hJ g (fun j => ρ.jetMatrix j N)
        (Grassmannian.projectionHom J k (ρ.frameJetMatrix N g) f) := by
  revert e
  rw [ambientProjection_left_eq_ambientMap]
  exact fun _ => ρ.appLE_projection_frameChartEquiv N hJ g (fun j => ρ.jetMatrix j N) f

end Jets

end MatrixRealisation

end LanglandsStatement
