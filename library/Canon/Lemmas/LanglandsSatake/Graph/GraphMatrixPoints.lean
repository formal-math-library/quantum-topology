/-
Points and charts of the graph ambient given by matrices.
-/
import Canon.LanglandsSatake.GraphAmbient
import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Points of the graph ambient given by matrices

A family of matrices with one invertible minor whose columns contain all slots of the source and
one inside the slots of the target gives a point of the graph ambient. The matrices with the
identity in the first columns, where the second minor is inverted, form an affine open of it.

## Main definitions

* `LanglandsSatake.graphMatrixPoint`: the point of a family of matrices.
* `LanglandsSatake.GraphChartRing`, `LanglandsSatake.graphChart`: the charts.

## Main results

* `LanglandsSatake.map_graphMatrixPoint`: naturality in the algebra.
* `LanglandsSatake.graphMatrixPoint_mul`: only the span matters.
* `LanglandsSatake.isOpenImmersion_graphChart`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

/-- A map is an open immersion when its composite with a monomorphism is one. -/
theorem CategoryTheory.Mono.isOpenImmersion_of_comp {X Y Z : Scheme.{u}} {g : Y ⟶ Z} (hg : Mono g)
    (f : X ⟶ Y) (h : IsOpenImmersion (f ≫ g)) : IsOpenImmersion f := by
  have hpb : IsPullback (𝟙 X) f (f ≫ g) g := IsPullback.of_isLimit'
    ⟨by rw [Category.id_comp]⟩ (PullbackCone.IsLimit.mk _ (fun s => s.fst)
      (fun s => Category.comp_id _)
      (fun s => by rw [← cancel_mono g, Category.assoc, s.condition])
      fun s m h1 _ => (Category.comp_id m).symm.trans h1)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb h

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (M L : ℕ)

/-- A dimension for every factor of the graph ambient. -/
abbrev GraphDim : Type :=
  ∀ j : Fin ρ.count, Fin (Fintype.card (ρ.Slots j M ⊕ ρ.Slots j L) + 1)

/-- The projection of the graph ambient to a Grassmannian. -/
def graphAmbientFactor (j : Fin ρ.count) :
    (graphAmbient ρ M L).left ⟶ (latticeFactor k (ρ.Slots j M ⊕ ρ.Slots j L)).left :=
  (Pi.π (fun j => graphFactor k (ρ.Slots j M) (ρ.Slots j L)) j ≫
    graphFactorι k (ρ.Slots j M) (ρ.Slots j L)).left

/-- Maps into the graph ambient agree when they agree to the base and on every factor. -/
theorem graphAmbient_left_hom_ext {T : Scheme.{u}} {f g : T ⟶ (graphAmbient ρ M L).left}
    (w : f ≫ (graphAmbient ρ M L).hom = g ≫ (graphAmbient ρ M L).hom)
    (h : ∀ j, f ≫ graphAmbientFactor ρ M L j = g ≫ graphAmbientFactor ρ M L j) : f = g := by
  refine over_pi_hom_ext w fun j => ?_
  have := isOpenImmersion_graphFactorι k (ρ.Slots j M) (ρ.Slots j L)
  rw [← cancel_mono (graphFactorι k (ρ.Slots j M) (ρ.Slots j L)).left]
  refine (Category.assoc _ _ _).trans ((h j).trans ?_)
  exact (Category.assoc _ _ _).symm

section Point

variable {R : Type u} [CommRing R] [Algebra k R] {d : GraphDim ρ M L}
  (N : ∀ j, Matrix (Fin (d j)) (ρ.Slots j M ⊕ ρ.Slots j L) R)
  (J : ∀ j, Fin (d j) → ρ.Slots j M ⊕ ρ.Slots j L) (J' : ∀ j, Fin (d j) → ρ.Slots j L)
  (hsub : ∀ j a, Sum.inl a ∈ Set.range (J j))
  (h : ∀ j, IsUnit ((N j).submatrix id (J j)).det)
  (h' : ∀ j, IsUnit ((N j).submatrix id (Sum.inr ∘ J' j)).det)

/-- The point of one matrix in the union of the Grassmannians. -/
def graphMatrixFactorPoint (j : Fin ρ.count) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶
      latticeFactor k (ρ.Slots j M ⊕ ρ.Slots j L) :=
  Over.homMk (Grassmannian.chartPoint (N j) (J j) (h j) ≫
      latticeFactorι k (ρ.Slots j M ⊕ ρ.Slots j L) (d j))
    ((Category.assoc _ _ _).trans ((congrArg (Grassmannian.chartPoint (N j) (J j) (h j) ≫ ·)
      (latticeFactorι_hom k (ρ.Slots j M ⊕ ρ.Slots j L) (d j))).trans
        (Grassmannian.point_toBase _ _ _ _)))

include hsub h' in
/-- The point lies among the graphs. -/
theorem graphMatrixFactorPoint_mem (j : Fin ρ.count) (x : PrimeSpectrum R) :
    (graphMatrixFactorPoint ρ M L N J h j).left.base x ∈
      graphOpens k (ρ.Slots j M) (ρ.Slots j L) := by
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨d j, ?_⟩
  have hmem : ∀ J₀ : Fin (d j) → ρ.Slots j M ⊕ ρ.Slots j L,
      IsUnit ((N j).submatrix id J₀).det →
        Grassmannian.chartPoint (k := k) (N j) (J j) (h j) x ∈
          Proj.basicOpen (Grassmannian.grading k _ _) (Grassmannian.coordinate J₀) := by
    intro J₀ hJ₀
    have e := Grassmannian.chartPoint_preimage_basicOpen (k := k) (N j) (h j) J₀
    have hx : x ∈ PrimeSpectrum.basicOpen ((N j).submatrix id J₀).det :=
      fun hx => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hJ₀)
    rw [← e] at hx
    exact hx
  exact ⟨Grassmannian.chartPoint (k := k) (N j) (J j) (h j) x,
    ⟨TopologicalSpace.Opens.mem_iSup.2 ⟨J' j, hmem _ (h' j)⟩,
      TopologicalSpace.Opens.mem_iSup.2 ⟨⟨J j, hsub j⟩, hmem _ (h j)⟩⟩, rfl⟩

/-- The point of the graph ambient of a family of matrices. -/
def graphMatrixPoint : Spec (CommRingCat.of R) ⟶ (graphAmbient ρ M L).left :=
  (Pi.lift fun j => liftGraphFactor (graphMatrixFactorPoint ρ M L N J h j)
    (graphMatrixFactorPoint_mem ρ M L N J J' hsub h h' j)).left

/-- The factors of the point of a family of matrices. -/
theorem graphMatrixPoint_factor (j : Fin ρ.count) :
    graphMatrixPoint ρ M L N J J' hsub h h' ≫ graphAmbientFactor ρ M L j =
      Grassmannian.chartPoint (N j) (J j) (h j) ≫
        latticeFactorι k (ρ.Slots j M ⊕ ρ.Slots j L) (d j) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (graphFactorι k (ρ.Slots j M) (ρ.Slots j L)).left)
    (over_pi_lift_left _ j)).trans ?_
  have := isOpenImmersion_graphFactorι k (ρ.Slots j M) (ρ.Slots j L)
  exact IsOpenImmersion.lift_fac _ _ _

/-- It lies over the base. -/
theorem graphMatrixPoint_hom :
    graphMatrixPoint ρ M L N J J' hsub h h' ≫ (graphAmbient ρ M L).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
  Over.w (Pi.lift _)

/-- The point is natural in maps of algebras. -/
theorem map_graphMatrixPoint {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (g : ∀ j, IsUnit (((N j).map f).submatrix id (J j)).det)
    (g' : ∀ j, IsUnit (((N j).map f).submatrix id (Sum.inr ∘ J' j)).det) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ graphMatrixPoint ρ M L N J J' hsub h h' =
      graphMatrixPoint ρ M L (fun j => (N j).map f) J J' hsub g g' := by
  refine graphAmbient_left_hom_ext ρ M L ?_ fun j => ?_
  · rw [Category.assoc, graphMatrixPoint_hom, graphMatrixPoint_hom, ← Spec.map_comp]
    congr 1
    ext c
    exact f.commutes c
  · rw [Category.assoc, graphMatrixPoint_factor, graphMatrixPoint_factor, ← Category.assoc]
    congr 1
    exact Grassmannian.point_map f (N j) _ one_pos _

/-- Changing the bases of the spans does not change the point. -/
theorem graphMatrixPoint_mul (g : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R)
    (hg : ∀ j, IsUnit (g j).det) (f : ∀ j, IsUnit ((g j * N j).submatrix id (J j)).det)
    (f' : ∀ j, IsUnit ((g j * N j).submatrix id (Sum.inr ∘ J' j)).det) :
    graphMatrixPoint ρ M L (fun j => g j * N j) J J' hsub f f' =
      graphMatrixPoint ρ M L N J J' hsub h h' := by
  refine graphAmbient_left_hom_ext ρ M L ?_ fun j => ?_
  · rw [graphMatrixPoint_hom, graphMatrixPoint_hom]
  · rw [graphMatrixPoint_factor, graphMatrixPoint_factor]
    exact congrArg (· ≫ _) (Grassmannian.chartPoint_mul (N j) (hg j) (J j) (h j) (f j))

end Point

section Chart

variable {d : GraphDim ρ M L} {J : ∀ j, Fin (d j) → ρ.Slots j M ⊕ ρ.Slots j L}
  (J' : ∀ j, Fin (d j) → ρ.Slots j L)

variable (J) in
/-- The second minors of the matrices with the identity in the columns `J`. -/
def graphChartMinor : MvPolynomial (Grassmannian.ProductVariables J) k :=
  ∏ j, ((Grassmannian.productNormal J k j).submatrix id (Sum.inr ∘ J' j)).det

variable (J) in
/-- The ring of a chart of the graph ambient. -/
abbrev GraphChartRing : Type u :=
  Localization.Away (graphChartMinor ρ M L J J')

variable (J) in
/-- The matrices of a chart. -/
def graphChartMatrix (j : Fin ρ.count) :
    Matrix (Fin (d j)) (ρ.Slots j M ⊕ ρ.Slots j L) (GraphChartRing ρ M L J J') :=
  (Grassmannian.productNormal J k j).map (algebraMap _ _)

variable (hsub : ∀ j a, Sum.inl a ∈ Set.range (J j)) (hJ : ∀ j, Function.Injective (J j))

include hJ in
/-- The first minor of a chart is one. -/
theorem graphChartMatrix_submatrix (j : Fin ρ.count) :
    (graphChartMatrix ρ M L J J' j).submatrix id (J j) = 1 := by
  rw [graphChartMatrix, Matrix.submatrix_map, Grassmannian.productNormal_submatrix hJ,
    Matrix.map_one _ (map_zero _) (map_one _)]

include hJ in
theorem isUnit_det_graphChartMatrix (j : Fin ρ.count) :
    IsUnit ((graphChartMatrix ρ M L J J' j).submatrix id (J j)).det := by
  rw [graphChartMatrix_submatrix ρ M L J' hJ, Matrix.det_one]
  exact isUnit_one

/-- The second minor of a chart is invertible. -/
theorem isUnit_det_graphChartMatrix_inr (j : Fin ρ.count) :
    IsUnit ((graphChartMatrix ρ M L J J' j).submatrix id (Sum.inr ∘ J' j)).det := by
  rw [graphChartMatrix, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem
      (fun i => ((Grassmannian.productNormal J k i).submatrix id (Sum.inr ∘ J' i)).det)
      (Finset.mem_univ j)))
    (IsLocalization.Away.algebraMap_isUnit (graphChartMinor ρ M L J J'))

/-- The chart of the graph ambient. -/
def graphChart : Spec (CommRingCat.of (GraphChartRing ρ M L J J')) ⟶ (graphAmbient ρ M L).left :=
  graphMatrixPoint ρ M L (graphChartMatrix ρ M L J J') J J' hsub
    (isUnit_det_graphChartMatrix ρ M L J' hJ) (isUnit_det_graphChartMatrix_inr ρ M L J')

include hJ in
theorem isUnit_det_chartMatrix (j : Fin ρ.count) :
    IsUnit ((Grassmannian.productNormal J k j).submatrix id (J j)).det := by
  rw [Grassmannian.productNormal_submatrix hJ, Matrix.det_one]
  exact isUnit_one

/-- The Grassmannians of the graphs from one window to the other. -/
abbrev graphTargets (j : Fin ρ.count) : Over (Spec (CommRingCat.of k)) :=
  latticeFactor k (ρ.Slots j M ⊕ ρ.Slots j L)

/-- The chart of the product of the Grassmannians of the columns `J`. -/
def chartProductPoint : Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap k (MvPolynomial (Grassmannian.ProductVariables J) k)))) ⟶
      ∏ᶜ graphTargets ρ M L :=
  Pi.lift fun j => graphMatrixFactorPoint ρ M L (Grassmannian.productNormal J k) J
    (isUnit_det_chartMatrix ρ M L hJ) j

/-- The factors of the chart of the product. -/
theorem chartProductPoint_factor (j : Fin ρ.count) :
    (chartProductPoint ρ M L hJ).left ≫ (Pi.π (graphTargets ρ M L) j).left =
      Grassmannian.chartPoint (Grassmannian.productNormal J k j) (J j)
          (isUnit_det_chartMatrix ρ M L hJ j) ≫
        latticeFactorι k (ρ.Slots j M ⊕ ρ.Slots j L) (d j) :=
  over_pi_lift_left _ j

/-- The chart of the product is an open immersion. -/
theorem isOpenImmersion_chartProductPoint : IsOpenImmersion (chartProductPoint ρ M L hJ).left := by
  have := fun j => isOpenImmersion_latticeFactorChart k (hJ j)
  refine isOpenImmersion_productChart (Y := graphTargets ρ M L)
    (fun j => latticeFactorChart k (hJ j)) (fun j => ?_) _ ?_ fun j => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (latticeFactorι_hom k (ρ.Slots j M ⊕ ρ.Slots j L) (d j))).trans ?_)
    exact Grassmannian.point_toBase _ _ _ _
  · exact Over.w _
  · refine (chartProductPoint_factor ρ M L hJ j).trans ?_
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    exact (Grassmannian.point_map _ _ _ one_pos _).symm

/-- The graph ambient in the product of the Grassmannians. -/
def graphInclusion : graphAmbient ρ M L ⟶ ∏ᶜ graphTargets ρ M L :=
  Limits.Pi.map fun j => graphFactorι k (ρ.Slots j M) (ρ.Slots j L)

/-- The inclusion of the graph ambient is a monomorphism. -/
theorem mono_graphInclusion : Mono (graphInclusion ρ M L).left := by
  have : ∀ j, Mono (graphFactorι k (ρ.Slots j M) (ρ.Slots j L)) := fun j => by
    have := isOpenImmersion_graphFactorι k (ρ.Slots j M) (ρ.Slots j L)
    exact Over.mono_of_mono_left _
  have : Mono (graphInclusion ρ M L) := Pi.map_mono _
  exact Over.mono_left_of_mono _

/-- A chart of the graph ambient in the product of the Grassmannians. -/
theorem graphChart_graphInclusion :
    graphChart ρ M L J' hsub hJ ≫ (graphInclusion ρ M L).left =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Grassmannian.ProductVariables J) k)
        (GraphChartRing ρ M L J J'))) ≫ (chartProductPoint ρ M L hJ).left := by
  refine over_pi_hom_ext ?_ fun j => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (graphInclusion ρ M L))).trans
      ((graphMatrixPoint_hom ρ M L _ J J' hsub _ _).trans ?_))
    refine ((congrArg (fun g => Spec.map (CommRingCat.ofHom g))
      (IsScalarTower.algebraMap_eq k (MvPolynomial (Grassmannian.ProductVariables J) k)
        (GraphChartRing ρ M L J J'))).trans ((congrArg Spec.map
          (CommRingCat.ofHom_comp _ _)).trans (Spec.map_comp _ _))).trans ?_
    exact ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Over.w (chartProductPoint ρ M L hJ)))).symm
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (chartProductPoint_factor ρ M L hJ j))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (graphChart ρ M L J' hsub hJ ≫ ·)
      (congrArg Over.Hom.left
        (Pi.map_π (fun j => graphFactorι k (ρ.Slots j M) (ρ.Slots j L)) j))).trans ?_)
    refine (graphMatrixPoint_factor ρ M L _ J J' hsub _ _ j).trans ?_
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    exact (Grassmannian.point_map (IsScalarTower.toAlgHom k
      (MvPolynomial (Grassmannian.ProductVariables J) k) (GraphChartRing ρ M L J J'))
        (Grassmannian.productNormal J k j) _ one_pos _).symm

/-- A chart is an open immersion. -/
theorem isOpenImmersion_graphChart : IsOpenImmersion (graphChart ρ M L J' hsub hJ) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap
      (MvPolynomial (Grassmannian.ProductVariables J) k) (GraphChartRing ρ M L J J')))) :=
    IsOpenImmersion.of_isLocalization (graphChartMinor ρ M L J J')
  have := isOpenImmersion_chartProductPoint ρ M L hJ
  have hc : IsOpenImmersion
      (graphChart ρ M L J' hsub hJ ≫ (graphInclusion ρ M L).left) := by
    rw [graphChart_graphInclusion]
    infer_instance
  exact (mono_graphInclusion ρ M L).isOpenImmersion_of_comp _ hc

end Chart

end LanglandsSatake

end
