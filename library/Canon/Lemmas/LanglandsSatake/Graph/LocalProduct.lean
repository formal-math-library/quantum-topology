/-
The slices of the graph ambient over opens of the lattice ambient.
-/
import Canon.Lemmas.LanglandsSatake.Graph.GraphMatrixPoints
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Slices of the graph ambient

Over a `k`-algebra `R` let the rows of `X` be the images of the slots of the window of radius `a`
and let those of `Y` span the image of zero, such that `[X; Y]` and `Y` have invertible maximal
minors.  For an invertible matrix `C` over an `R`-algebra `S` the span of `[1 C X; 0 Y]` is the
point of the relation of `X`, `Y` composed with that of `C`.  When `C` and the inverse of its
determinant generate `S` over `R` this embeds `Spec S` as a closed subscheme of an open of the
graph ambient, for any map of the graph ambient that takes it to an open copy of `Spec R`.  For a
local section of the loop graphs and `C` the jets this is the local product structure.

## Main definitions

* `LanglandsSatake.SliceData`: the matrices `X`, `Y` with their minors.
* `LanglandsSatake.SliceData.point`: the point of `[1 C X; 0 Y]`.

## Main results

* `LanglandsSatake.SliceData.chartHom_comp_graphChart`: the point lies in one chart.
* `LanglandsSatake.SliceData.isClosedImmersion_point`: the closed immersion.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open scoped TensorProduct

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ) (R : Type u) [CommRing R]

/-- Images of the slots and spanning rows of the image of zero, with invertible minors. -/
structure SliceData where
  /-- The number of rows spanning the image of zero. -/
  rank : Fin ρ.count → ℕ
  /-- The images of the slots of the source. -/
  image : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j b) R
  /-- The rows spanning the image of zero. -/
  upper : ∀ j, Matrix (Fin (rank j)) (ρ.Slots j b) R
  /-- The columns of a minor of those rows. -/
  upperColumns : ∀ j, Fin (rank j) → ρ.Slots j b
  upperColumns_injective : ∀ j, Function.Injective (upperColumns j)
  isUnit_upper : ∀ j, IsUnit ((upper j).submatrix id (upperColumns j)).det
  /-- The columns of a minor of all the rows. -/
  columns : ∀ j, ρ.Slots j a ⊕ Fin (rank j) → ρ.Slots j b
  columns_injective : ∀ j, Function.Injective (columns j)
  isUnit_columns :
    ∀ j, IsUnit ((Matrix.fromRows (image j) (upper j)).submatrix id (columns j)).det

namespace SliceData

variable {ρ a b R} (D : SliceData ρ a b R)

/-- The rows fit into the target. -/
theorem rank_le (j : Fin ρ.count) :
    Fintype.card (ρ.Slots j a) + D.rank j ≤ Fintype.card (ρ.Slots j b) := by
  have := Fintype.card_le_of_injective _ (D.columns_injective j)
  rwa [Fintype.card_sum, Fintype.card_fin] at this

/-- The dimensions of the graphs. -/
abbrev dim : GraphDim ρ a b :=
  fun j => ⟨Fintype.card (ρ.Slots j a) + D.rank j, by
    have := D.rank_le j
    rw [Fintype.card_sum]
    omega⟩

/-- The rows of a graph: the slots of the source, then the rows spanning the image of zero. -/
def rowEquiv (j : Fin ρ.count) :
    Fin (D.dim j) ≃ ρ.Slots j a ⊕ Fin (D.rank j) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin _).symm (Equiv.refl _))

/-- The columns of the first minor. -/
def firstColumns (j : Fin ρ.count) : Fin (D.dim j) → ρ.Slots j a ⊕ ρ.Slots j b :=
  Sum.map id (D.upperColumns j) ∘ D.rowEquiv j

/-- The columns of the second minor. -/
def secondColumns (j : Fin ρ.count) : Fin (D.dim j) → ρ.Slots j b :=
  D.columns j ∘ D.rowEquiv j

theorem firstColumns_injective (j : Fin ρ.count) : Function.Injective (D.firstColumns j) :=
  (Sum.map_injective.2 ⟨Function.injective_id, D.upperColumns_injective j⟩).comp
    (D.rowEquiv j).injective

theorem inl_mem_range_firstColumns (j : Fin ρ.count) (p : ρ.Slots j a) :
    Sum.inl p ∈ Set.range (D.firstColumns j) :=
  ⟨(D.rowEquiv j).symm (.inl p), by simp [firstColumns]⟩

variable {S : Type u} [CommRing S] [Algebra R S]
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S) (hC : ∀ j, IsUnit (C j).det)

/-- The matrix `[1 C X; 0 Y]`. -/
def blocks (j : Fin ρ.count) :
    Matrix (ρ.Slots j a ⊕ Fin (D.rank j)) (ρ.Slots j a ⊕ ρ.Slots j b) S :=
  Matrix.fromBlocks 1 (C j * (D.image j).map (algebraMap R S)) 0
    ((D.upper j).map (algebraMap R S))

/-- The matrix of the point. -/
def rows (j : Fin ρ.count) : Matrix (Fin (D.dim j)) (ρ.Slots j a ⊕ ρ.Slots j b) S :=
  (D.blocks C j).submatrix (D.rowEquiv j) id

/-- The first minor. -/
def firstMinor (j : Fin ρ.count) : Matrix (Fin (D.dim j)) (Fin (D.dim j)) S :=
  (D.rows C j).submatrix id (D.firstColumns j)

/-- The first minor in blocks. -/
theorem firstMinor_eq (j : Fin ρ.count) : D.firstMinor C j =
    (Matrix.fromBlocks 1 ((C j * (D.image j).map (algebraMap R S)).submatrix id (D.upperColumns j))
      0 (((D.upper j).submatrix id (D.upperColumns j)).map (algebraMap R S))).submatrix
        (D.rowEquiv j) (D.rowEquiv j) := by
  ext x y
  simp only [firstMinor, rows, blocks, firstColumns, Matrix.submatrix_apply, Function.comp_apply,
    id]
  rcases D.rowEquiv j x with p | p <;> rcases D.rowEquiv j y with q | q <;> rfl

/-- The determinant of the first minor. -/
theorem det_firstMinor (j : Fin ρ.count) : (D.firstMinor C j).det =
    algebraMap R S ((D.upper j).submatrix id (D.upperColumns j)).det := by
  rw [firstMinor_eq, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- The second minor. -/
theorem det_secondMinor (j : Fin ρ.count) :
    ((D.rows C j).submatrix id (Sum.inr ∘ D.secondColumns j)).det = (C j).det *
      algebraMap R S ((Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j)).det := by
  have h : (D.rows C j).submatrix id (Sum.inr ∘ D.secondColumns j) =
      (Matrix.fromBlocks (C j) 0 0 1 *
        Matrix.fromRows (((D.image j).map (algebraMap R S)).submatrix id (D.columns j))
          (((D.upper j).map (algebraMap R S)).submatrix id (D.columns j))).submatrix
        (D.rowEquiv j) (D.rowEquiv j) := by
    rw [Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul, add_zero,
      zero_add]
    ext x y
    simp only [rows, blocks, secondColumns, Matrix.submatrix_apply, Function.comp_apply, id]
    rcases D.rowEquiv j x with p | p <;> rfl
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 2
  ext x y
  rcases x with p | p <;> rfl

theorem isUnit_det_firstMinor (j : Fin ρ.count) : IsUnit (D.firstMinor C j).det := by
  rw [det_firstMinor]
  exact (D.isUnit_upper j).map _

include hC in
theorem isUnit_det_secondMinor (j : Fin ρ.count) :
    IsUnit ((D.rows C j).submatrix id (Sum.inr ∘ D.secondColumns j)).det := by
  rw [det_secondMinor]
  exact (hC j).mul ((D.isUnit_columns j).map _)

/-- The matrix of the point with the identity in the columns of the first minor. -/
def normalRows (j : Fin ρ.count) : Matrix (Fin (D.dim j)) (ρ.Slots j a ⊕ ρ.Slots j b) S :=
  (D.firstMinor C j)⁻¹ * D.rows C j

theorem normalRows_submatrix (j : Fin ρ.count) :
    (D.normalRows C j).submatrix id (D.firstColumns j) = 1 := by
  rw [normalRows, Matrix.submatrix_mul _ _ id id (D.firstColumns j) Function.bijective_id,
    Matrix.submatrix_id_id]
  exact Matrix.nonsing_inv_mul _ (D.isUnit_det_firstMinor C j)

/-- The second minor of the normalised matrix. -/
theorem det_normalRows_submatrix_inr (j : Fin ρ.count) :
    ((D.normalRows C j).submatrix id (Sum.inr ∘ D.secondColumns j)).det =
      ((D.firstMinor C j)⁻¹).det *
        ((D.rows C j).submatrix id (Sum.inr ∘ D.secondColumns j)).det := by
  rw [normalRows, Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul]

include hC in
theorem isUnit_det_normalRows_inr (j : Fin ρ.count) :
    IsUnit ((D.normalRows C j).submatrix id (Sum.inr ∘ D.secondColumns j)).det := by
  rw [det_normalRows_submatrix_inr]
  exact (Matrix.isUnit_nonsing_inv_det _ (D.isUnit_det_firstMinor C j)).mul
    (D.isUnit_det_secondMinor C hC j)

variable [Algebra k S]

/-- The point of the graph ambient of `[1 C X; 0 Y]`. -/
def point : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b).left :=
  graphMatrixPoint ρ a b (D.rows C) D.firstColumns D.secondColumns D.inl_mem_range_firstColumns
    (D.isUnit_det_firstMinor C) (D.isUnit_det_secondMinor C hC)

/-- The point lies over the base. -/
theorem point_hom : D.point C hC ≫ (graphAmbient ρ a b).hom =
    Spec.map (CommRingCat.ofHom (algebraMap k S)) :=
  graphMatrixPoint_hom ρ a b _ _ _ _ _ _

/-- The values of the variables of the chart at the point. -/
def variableHom :
    MvPolynomial (Grassmannian.ProductVariables D.firstColumns) k →ₐ[k] S :=
  MvPolynomial.aeval fun p => D.normalRows C p.1 p.2.1 p.2.2.1

theorem map_variableHom (j : Fin ρ.count) :
    (Grassmannian.productNormal D.firstColumns k j).map (D.variableHom C) =
      D.normalRows C j :=
  Grassmannian.map_productNormal D.firstColumns D.firstColumns_injective _
    (D.normalRows_submatrix C j) fun _ => MvPolynomial.aeval_X _ _

include hC in
theorem isUnit_variableHom_minor :
    IsUnit (D.variableHom C (graphChartMinor ρ a b D.firstColumns D.secondColumns)) := by
  rw [graphChartMinor, map_prod]
  refine IsUnit.prod_iff.2 fun j _ => ?_
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, map_variableHom]
  exact D.isUnit_det_normalRows_inr C hC j

/-- The map from the ring of the chart. -/
def chartHom : GraphChartRing ρ a b D.firstColumns D.secondColumns →ₐ[k] S :=
  { IsLocalization.Away.lift (graphChartMinor ρ a b D.firstColumns D.secondColumns)
      (g := (D.variableHom C).toRingHom) (D.isUnit_variableHom_minor C hC) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [IsScalarTower.algebraMap_apply k
        (MvPolynomial (Grassmannian.ProductVariables D.firstColumns) k)
        (GraphChartRing ρ a b D.firstColumns D.secondColumns) c, IsLocalization.Away.lift_eq]
      exact (D.variableHom C).commutes c }

theorem chartHom_algebraMap (p : MvPolynomial (Grassmannian.ProductVariables D.firstColumns) k) :
    D.chartHom C hC (algebraMap _ _ p) = D.variableHom C p :=
  IsLocalization.Away.lift_eq _ (D.isUnit_variableHom_minor C hC) p

theorem map_chartHom (j : Fin ρ.count) :
    (graphChartMatrix ρ a b D.firstColumns D.secondColumns j).map (D.chartHom C hC) =
      D.normalRows C j := by
  rw [← map_variableHom, graphChartMatrix, Matrix.map_map]
  exact congrArg _ (funext (D.chartHom_algebraMap C hC))

/-- **The point lies in one chart.** -/
theorem chartHom_comp_graphChart :
    Spec.map (CommRingCat.ofHom (D.chartHom C hC).toRingHom) ≫
      graphChart ρ a b D.secondColumns D.inl_mem_range_firstColumns D.firstColumns_injective =
        D.point C hC := by
  have h1 : ∀ j, IsUnit (((graphChartMatrix ρ a b D.firstColumns D.secondColumns j).map
      (D.chartHom C hC)).submatrix id (D.firstColumns j)).det := fun j => by
    rw [map_chartHom, normalRows_submatrix, Matrix.det_one]
    exact isUnit_one
  have h2 : ∀ j, IsUnit (((graphChartMatrix ρ a b D.firstColumns D.secondColumns j).map
      (D.chartHom C hC)).submatrix id (Sum.inr ∘ D.secondColumns j)).det := fun j => by
    rw [map_chartHom]
    exact D.isUnit_det_normalRows_inr C hC j
  rw [graphChart, map_graphMatrixPoint ρ a b _ _ _ _ _ _ _ h1 h2]
  refine Eq.trans ?_ (graphMatrixPoint_mul ρ a b (D.rows C) D.firstColumns D.secondColumns
    D.inl_mem_range_firstColumns (D.isUnit_det_firstMinor C) (D.isUnit_det_secondMinor C hC)
    (fun j => (D.firstMinor C j)⁻¹)
    (fun j => Matrix.isUnit_nonsing_inv_det _ (D.isUnit_det_firstMinor C j))
    (fun j => by
      change IsUnit ((D.normalRows C j).submatrix id (D.firstColumns j)).det
      rw [normalRows_submatrix, Matrix.det_one]
      exact isUnit_one)
    (fun j => D.isUnit_det_normalRows_inr C hC j))
  congr 1
  exact funext (D.map_chartHom C hC)

omit [Algebra k S] in
/-- The first columns of the normalised matrix recover `C`. -/
theorem exists_mul_eq (j : Fin ρ.count) :
    ∃ T : Matrix (ρ.Slots j a ⊕ ρ.Slots j b) (ρ.Slots j a) R, ∀ p q,
      (D.normalRows C j * T.map (algebraMap R S)) ((D.rowEquiv j).symm (.inl p)) q = C j p q := by
  let W := ((Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j))⁻¹
  let E : Matrix (ρ.Slots j b) (ρ.Slots j a) R :=
    (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R).submatrix id (D.columns j) * W.submatrix id Sum.inl
  have hE : Matrix.fromRows (D.image j) (D.upper j) * E =
      Matrix.fromRows (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) R) 0 := by
    rw [← Matrix.mul_assoc, show Matrix.fromRows (D.image j) (D.upper j) *
        (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R).submatrix id (D.columns j) =
      (Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j) from
        by ext x y; simp [Matrix.mul_apply, Matrix.one_apply]]
    rw [← Matrix.submatrix_id_id ((Matrix.fromRows (D.image j) (D.upper j)).submatrix id
        (D.columns j)), ← Matrix.submatrix_mul _ _ id id Sum.inl Function.bijective_id,
      Matrix.mul_nonsing_inv _ (D.isUnit_columns j)]
    ext (p | p) q <;> simp [Matrix.one_apply]
  rw [Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at hE
  refine ⟨Matrix.fromRows 0 E, fun p q => ?_⟩
  let V : Matrix (Fin (D.dim j)) (ρ.Slots j a) S :=
    (Matrix.fromRows (C j) 0).submatrix (D.rowEquiv j) id
  have hrows : D.rows C j * (Matrix.fromRows 0 E).map (algebraMap R S) = V := by
    rw [Matrix.fromRows_map, Matrix.map_zero _ (map_zero _), rows,
      ← Matrix.submatrix_id_id (Matrix.fromRows (0 : Matrix (ρ.Slots j a) (ρ.Slots j a) S) _),
      ← Matrix.submatrix_mul _ _ _ id id Function.bijective_id, blocks,
      Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add,
      Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, hE.1, hE.2,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _), Matrix.mul_one]
  have hfix : D.firstMinor C j * V = V := by
    rw [firstMinor_eq, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_mul_fromRows, Matrix.one_mul,
      Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, Matrix.zero_mul]
  have hV : D.normalRows C j * (Matrix.fromRows 0 E).map (algebraMap R S) = V := by
    rw [normalRows, Matrix.mul_assoc, hrows]
    conv_lhs => rw [← hfix, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (D.isUnit_det_firstMinor C j), Matrix.one_mul]
  rw [hV]
  simp [V]

section Immersion

variable [Algebra k R] [IsScalarTower k R S]
  (hgen : Algebra.adjoin R (⋃ j, Set.range (fun p : ρ.Slots j a × ρ.Slots j a => C j p.1 p.2) ∪
    {Ring.inverse (C j).det}) = ⊤)

include hgen in
/-- The functions on the open copy of `Spec R` and on the chart generate `S`. -/
theorem surjective_productMap : Function.Surjective
    (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k R S) (D.chartHom C hC)) := by
  set Φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k R S) (D.chartHom C hC)
  let T : Subalgebra R S :=
    { Φ.range.toSubsemiring with
      algebraMap_mem' := fun r => ⟨r ⊗ₜ 1,
        Algebra.TensorProduct.productMap_left_apply _ _ r⟩ }
  have hchart : ∀ y, D.chartHom C hC y ∈ T :=
    fun y => ⟨1 ⊗ₜ y, Algebra.TensorProduct.productMap_right_apply _ _ y⟩
  have hN : ∀ j x y, D.normalRows C j x y ∈ T := fun j x y => by
    rw [← D.map_chartHom C hC j]
    exact hchart _
  have hentry : ∀ j p q, C j p q ∈ T := fun j p q => by
    obtain ⟨W, hW⟩ := D.exists_mul_eq C j
    rw [← hW p q, Matrix.mul_apply]
    exact sum_mem fun z _ => mul_mem (hN j _ z) (T.algebraMap_mem _)
  have hinv : ∀ j, Ring.inverse (C j).det ∈ T := fun j => by
    set e := ((Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j)).det
    set f := ((D.upper j).submatrix id (D.upperColumns j)).det
    obtain ⟨u, hu⟩ := isUnit_det_graphChartMatrix_inr ρ a b D.secondColumns (J := D.firstColumns) j
    have hN2 : D.chartHom C hC ↑u =
        ((D.normalRows C j).submatrix id (Sum.inr ∘ D.secondColumns j)).det := by
      rw [hu, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, map_chartHom]
    have hf : ((D.firstMinor C j)⁻¹).det * algebraMap R S f = 1 := by
      rw [← det_firstMinor, ← Matrix.det_mul,
        Matrix.nonsing_inv_mul _ (D.isUnit_det_firstMinor C j), Matrix.det_one]
    obtain ⟨v, hv⟩ := D.isUnit_upper j
    have hkey : (C j).det * (algebraMap R S e * D.chartHom C hC ↑u⁻¹ *
        algebraMap R S ↑v⁻¹) = 1 := by
      have h1 : D.chartHom C hC ↑u * D.chartHom C hC ↑u⁻¹ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have h2 : algebraMap R S ↑v * algebraMap R S ↑v⁻¹ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hN2, det_normalRows_submatrix_inr, det_secondMinor] at h1
      rw [hv] at h2
      calc _ = (((D.firstMinor C j)⁻¹).det * algebraMap R S f) * ((C j).det * (algebraMap R S e *
            D.chartHom C hC ↑u⁻¹ * algebraMap R S ↑v⁻¹)) := by rw [hf, one_mul]
        _ = (((D.firstMinor C j)⁻¹).det * ((C j).det * algebraMap R S e) *
            D.chartHom C hC ↑u⁻¹) * (algebraMap R S f * algebraMap R S ↑v⁻¹) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    rw [Ring.inverse_of_isUnit (hC j)]
    rw [show (↑(hC j).unit⁻¹ : S) = algebraMap R S e * D.chartHom C hC ↑u⁻¹ *
        algebraMap R S ↑v⁻¹ from Units.inv_eq_of_mul_eq_one_right
          (by rwa [IsUnit.unit_spec])]
    exact mul_mem (mul_mem (T.algebraMap_mem _) (hchart _)) (T.algebraMap_mem _)
  intro x
  have hx : x ∈ T := by
    refine Algebra.adjoin_le (Set.iUnion_subset fun j => ?_) (hgen.ge (Algebra.mem_top (x := x)))
    rintro _ (⟨⟨p, q⟩, rfl⟩ | rfl)
    exacts [hentry j p q, hinv j]
  exact hx

variable {Z : Over (Spec (CommRingCat.of k))} (q : (graphAmbient ρ a b).left ⟶ Z.left)
  (hq : q ≫ Z.hom = (graphAmbient ρ a b).hom) (u : Spec (CommRingCat.of R) ⟶ Z.left)
  [IsOpenImmersion u] (hu : u ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (hpq : D.point C hC ≫ q = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u)

/-- The part of the chart over the open copy of `Spec R`. -/
def chartOpen : (graphAmbient ρ a b).left.Opens :=
  haveI := isOpenImmersion_graphChart ρ a b D.secondColumns D.inl_mem_range_firstColumns
    D.firstColumns_injective
  (graphChart ρ a b D.secondColumns D.inl_mem_range_firstColumns
    D.firstColumns_injective).opensRange ⊓ q ⁻¹ᵁ u.opensRange

include hpq in
omit [Algebra k R] [IsScalarTower k R S] in
/-- The slice lies in that open. -/
theorem range_point_subset :
    Set.range (D.point C hC) ⊆ Set.range (D.chartOpen q u).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨Spec.map (CommRingCat.ofHom (D.chartHom C hC).toRingHom) x, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, chartHom_comp_graphChart]
  · exact ⟨Spec.map (CommRingCat.ofHom (algebraMap R S)) x, by
      rw [← Scheme.Hom.comp_apply, ← hpq, Scheme.Hom.comp_apply]⟩

include hgen hq hu in
/-- **The slice is a closed subscheme of an open of the graph ambient.** -/
theorem isClosedImmersion_point :
    IsClosedImmersion (IsOpenImmersion.lift (D.chartOpen q u).ι (D.point C hC)
      (D.range_point_subset C hC q u hpq)) := by
  set c := graphChart ρ a b D.secondColumns D.inl_mem_range_firstColumns D.firstColumns_injective
    with hc
  have : IsOpenImmersion c := isOpenImmersion_graphChart ρ a b D.secondColumns
    D.inl_mem_range_firstColumns D.firstColumns_injective
  set W := D.chartOpen q u
  have hW₁ : Set.range W.ι ⊆ Set.range c := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => hx.1
  have hW₂ : Set.range (W.ι ≫ q) ⊆ Set.range u := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact x.2.2
  let g : W.toScheme ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap k (GraphChartRing ρ a b D.firstColumns D.secondColumns)))) :=
    pullback.lift (IsOpenImmersion.lift u (W.ι ≫ q) hW₂) (IsOpenImmersion.lift c W.ι hW₁) (by
      have hchom : c ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom
          (algebraMap k (GraphChartRing ρ a b D.firstColumns D.secondColumns))) :=
        graphMatrixPoint_hom ρ a b _ _ _ _ _ _
      rw [← hu, ← hchom, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc,
        Category.assoc, hq])
  have hg : g ≫ pullback.snd _ _ ≫ c = W.ι := by
    rw [pullback.lift_snd_assoc, IsOpenImmersion.lift_fac]
  have : IsSeparated (g ≫ pullback.snd _ _ ≫ c) := hg ▸ inferInstance
  have : IsSeparated g := IsSeparated.of_comp g (pullback.snd _ _ ≫ c)
  set κ := IsOpenImmersion.lift W.ι (D.point C hC) (D.range_point_subset C hC q u hpq)
  have : IsClosedImmersion (κ ≫ g) := by
    set Φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k R S) (D.chartHom C hC)
    have e : κ ≫ g = Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫
        (pullbackSpecIso k R (GraphChartRing ρ a b D.firstColumns D.secondColumns)).inv := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← cancel_mono u, Category.assoc,
          IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac_assoc, hpq]
        congr 3
        exact RingHom.ext fun r => (Algebra.TensorProduct.productMap_left_apply
          (IsScalarTower.toAlgHom k R S) (D.chartHom C hC) r).symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← cancel_mono c, Category.assoc,
          IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, hc, ← chartHom_comp_graphChart]
        congr 3
        exact RingHom.ext fun y =>
          (Algebra.TensorProduct.productMap_right_apply _ (D.chartHom C hC) y).symm
    rw [e]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom Φ.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ (D.surjective_productMap C hC hgen)
    infer_instance
  exact IsClosedImmersion.of_comp κ g

end Immersion

end SliceData

end LanglandsSatake

end
