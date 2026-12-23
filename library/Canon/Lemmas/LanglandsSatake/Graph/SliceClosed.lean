/-
The slices are closed over the whole open of their lattices.
-/
import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.LanglandsSatake.GraphComposition.GraphPoints
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The slices are closed in the preimage of their base

Over the open copy `U` of `Spec R` the image of zero and the image of the whole window are two
morphisms to the separated lattice ambient.  A slice takes on them the values given by the rows `Y`
and by all the rows `[X; Y]`, and a graph over a field with these two values is a slice.  So the
points with these values form a closed set inside the chart of the slice, where the slice is
closed: the slice is closed in the whole preimage of `U`.

## Main results

* `LanglandsSatake.GraphMatrix.exists_ker_eq`: a graph with the two values of a slice is one.
* `LanglandsSatake.SliceData.exists_point_eq`: the same for points over fields.
* `LanglandsSatake.SliceData.isClosedImmersion_point_preimage`: the closed immersion.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open scoped Matrix

namespace LanglandsSatake

/-- The kernel of no rows and more rows is that of the latter. -/
theorem ker_fromRows_of_isEmpty {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] {m n : Type*}
    [IsEmpty m] (P : Matrix m ι A) (Q : Matrix n ι A) :
    LinearMap.ker (Matrix.fromRows P Q).mulVecLin = LinearMap.ker Q.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
  exact ⟨fun h => funext fun i => congrFun h (.inr i),
    fun h => funext fun i => match i with
      | .inl i => isEmptyElim i
      | .inr i => congrFun h i⟩

/-- Rows that vanish on the kernel of a matrix with a right inverse are combinations of its
rows. -/
theorem eq_mul_of_ker_le {A : Type*} [CommRing A] {q S ι : Type*} [Fintype ι] [Fintype S]
    [DecidableEq S] (M : Matrix S ι A) (T : Matrix ι S A) (P : Matrix q ι A) (hM : M * T = 1)
    (hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker P.mulVecLin) : P = P * T * M := by
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have : v - (T * M) *ᵥ v ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hM, Matrix.one_mul, sub_self]
  have := hle this
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero,
    Matrix.mulVec_mulVec] at this
  rw [this, Matrix.mul_assoc]

namespace GraphMatrix

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- The kernel of a graph matrix in the form `[1 P; 0 Q]`. -/
theorem ker_matrix (G : GraphMatrix A ι κ n r) :
    LinearMap.ker G.matrix.mulVecLin =
      LinearMap.ker (Matrix.fromBlocks 1 (G.leftInv * G.target) 0
        (G.rest * G.target)).mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix, Matrix.fromCols_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add,
    ← Matrix.mulVec_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  constructor
  · intro h
    have h1 := congrArg (G.leftInv *ᵥ ·) h
    have h2 := congrArg (G.rest *ᵥ ·) h
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, G.leftInv_mul_source, G.rest_mul_source,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero] at h1 h2
    exact ⟨by rwa [Matrix.mulVec_mulVec], by rwa [Matrix.mulVec_mulVec]⟩
  · rintro ⟨h1, h2⟩
    have := congrArg (· *ᵥ (G.target *ᵥ (v ∘ Sum.inr))) G.add_eq_one
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] at this
    rw [← this, ← Matrix.mulVec_add, h1, Matrix.mulVec_zero]

/-- **A graph with the image of zero and the image of everything of a slice is a slice.** -/
theorem exists_ker_eq (G : GraphMatrix A ι κ n r) {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix ι κ A) (Y : Matrix p κ A) {T : Matrix κ (ι ⊕ p) A}
    (hT : Matrix.fromRows X Y * T = 1)
    (hY : LinearMap.ker (G.rest * G.target).mulVecLin = LinearMap.ker Y.mulVecLin)
    (hXY : LinearMap.ker (Matrix.fromRows (G.leftInv * G.target) (G.rest * G.target)).mulVecLin =
      LinearMap.ker (Matrix.fromRows X Y).mulVecLin) :
    ∃ C : Matrix ι ι A, IsUnit C.det ∧ LinearMap.ker G.matrix.mulVecLin =
      LinearMap.ker (Matrix.fromBlocks 1 (C * X) 0 Y).mulVecLin := by
  set P := G.leftInv * G.target with hPdef
  set Q := G.rest * G.target with hQdef
  obtain ⟨T', hT'⟩ : ∃ T' : Matrix κ (ι ⊕ r) A, Matrix.fromRows P Q * T' = 1 := by
    obtain ⟨T', hT'⟩ := G.exists_image_mul_eq_one (L := (1 : Matrix ι ι A)) (one_mul 1)
    refine ⟨T', ?_⟩
    rwa [image, Matrix.one_mul] at hT'
  have hPle : LinearMap.ker (Matrix.fromRows X Y).mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rw [← hXY]
    intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hv ⊢
    exact funext fun i => congrFun hv (.inl i)
  have hXle : LinearMap.ker (Matrix.fromRows P Q).mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rw [hXY]
    intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hv ⊢
    exact funext fun i => congrFun hv (.inl i)
  set C := (P * T).toCols₁
  set C' := (X * T').toCols₁
  have hP : ∀ v, Y *ᵥ v = 0 → P *ᵥ v = C *ᵥ (X *ᵥ v) := fun v hv => by
    conv_lhs => rw [eq_mul_of_ker_le _ T P hT hPle]
    rw [← Matrix.mulVec_mulVec, ← Matrix.fromCols_toCols (P * T), Matrix.fromRows_mulVec,
      Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hv, Matrix.mulVec_zero,
      add_zero]
  have hX : ∀ v, Q *ᵥ v = 0 → X *ᵥ v = C' *ᵥ (P *ᵥ v) := fun v hv => by
    conv_lhs => rw [eq_mul_of_ker_le _ T' X hT' hXle]
    rw [← Matrix.mulVec_mulVec, ← Matrix.fromCols_toCols (X * T'), Matrix.fromRows_mulVec,
      Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hv, Matrix.mulVec_zero,
      add_zero]
  have hker : ∀ v, Q *ᵥ v = 0 ↔ Y *ᵥ v = 0 := fun v => by
    simpa using SetLike.ext_iff.1 hY v
  have hCC : C' * C = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp only [Matrix.toLin'_apply, Matrix.one_mulVec]
    let v := T *ᵥ Sum.elim w 0
    have hv : Matrix.fromRows X Y *ᵥ v = Sum.elim w 0 := by
      rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
    rw [Matrix.fromRows_mulVec, Sum.elim_eq_iff] at hv
    rw [← Matrix.mulVec_mulVec, ← hv.1, ← hP v hv.2, ← hX v ((hker v).2 hv.2)]
  refine ⟨C, Matrix.isUnit_det_of_left_inverse hCC, ?_⟩
  rw [G.ker_matrix]
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, ← Matrix.mulVec_mulVec,
    ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp only [Matrix.mulVec_mulVec, ← hPdef, ← hQdef]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' := (hker _).1 h2
    exact ⟨by rw [← Matrix.mulVec_mulVec, ← hP _ h2']; exact h1, h2'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [hP _ h2, Matrix.mulVec_mulVec]; exact h1, (hker _).2 h2⟩

end GraphMatrix

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

section Constant

variable {a : ℕ} {d : ρ.AmbientDim a} (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j a) k)
  (J : ∀ j, Fin (d j) → ρ.Slots j a) (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)

/-- A family of matrices over the ground field as a constant map to the lattice ambient. -/
def constantPoint (Z : Over (Spec (CommRingCat.of k))) : Z ⟶ ρ.latticeAmbient a k :=
  Over.homMk (Z.hom ≫ ρ.ambientPoint (K := k) a M J h) (by
    rw [Category.assoc, MatrixRealisation.ambientPoint_hom, Algebra.algebraMap_self,
      show CommRingCat.ofHom (RingHom.id k) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id])

variable (b : ℕ)

/-- The image of a constant subspace under the graphs. -/
def imageOfConstant : graphAmbient ρ a b ⟶ ρ.latticeAmbient b k :=
  prod.lift (𝟙 _) (constantPoint ρ M J h _) ≫ graphAct ρ a b

/-- The image of a constant subspace at an affine point. -/
theorem isPointOf_imageOfConstant {A : Type u} [CommRing A] [Algebra k A]
    (x : Spec (CommRingCat.of A) ⟶ (graphAmbient ρ a b).left)
    (hx : x ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (j : Fin ρ.count) {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)}
    (hN : IsPointOf (x ≫ graphAmbientFactor ρ a b j) N) :
    IsPointOf ((x ≫ (imageOfConstant ρ M J h b).left) ≫ ρ.ambientFactor b k j)
      (relationImage N (LinearMap.ker ((M j).map (algebraMap k A)).mulVecLin)) := by
  let y := x ≫ (prod.lift (𝟙 _) (constantPoint ρ M J h _) :
    graphAmbient ρ a b ⟶ graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).left
  have h1 : y ≫ (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left = x := by
    rw [Category.assoc, ← Over.comp_left, prod.lift_fst]
    exact Category.comp_id _
  have hu : IsUnit (((M j).map (algebraMap k A)).submatrix id (J j)).det := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (h j).map _
  have h2 : IsPointOf ((y ≫ (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left) ≫
      ρ.ambientFactor a k j) (LinearMap.ker ((M j).map (algebraMap k A)).mulVecLin) := by
    rw [Category.assoc x, ← Over.comp_left, prod.lift_snd,
      show (constantPoint ρ M J h (graphAmbient ρ a b)).left =
        (graphAmbient ρ a b).hom ≫ ρ.ambientPoint (K := k) a M J h from rfl,
      ← Category.assoc x, hx]
    have e : (Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫ ρ.ambientPoint (K := k) a M J h) ≫
        ρ.ambientFactor a k j =
          Grassmannian.chartPoint ((M j).map (algebraMap k A)) (J j) hu ≫
            latticeFactorι k (ρ.Slots j a) (d j) := by
      rw [Category.assoc, MatrixRealisation.ambientPoint_factor, ← Category.assoc]
      exact congrArg (· ≫ _) (Grassmannian.point_map (Algebra.ofId k A) (M j) _ one_pos _)
    rw [e]
    exact isPointOf_chartPoint (d j) _ _ hu
  convert isPointOf_graphAct_factor ρ y j (h1.symm ▸ hN) h2 using 1
  exact congrArg (· ≫ _) (Category.assoc _ _ _).symm

end Constant

/-- The image of zero. -/
def imageOfZero (a b : ℕ) : graphAmbient ρ a b ⟶ ρ.latticeAmbient b k :=
  imageOfConstant ρ (d := fun _ => ⟨0, Nat.succ_pos _⟩)
    (fun _ => (0 : Matrix (Fin 0) _ k)) (fun _ => Fin.elim0)
    (fun _ => (congrArg IsUnit Matrix.det_fin_zero).mpr isUnit_one) b

/-- The image of the whole window. -/
def imageOfWindow (a b : ℕ) : graphAmbient ρ a b ⟶ ρ.latticeAmbient b k :=
  imageOfConstant ρ (d := fun j => ⟨Fintype.card (ρ.Slots j a), Nat.lt_succ_self _⟩)
    (fun _ => (1 : Matrix _ _ k).submatrix (Fintype.equivFin _).symm id)
    (fun _ => (Fintype.equivFin _).symm)
    (fun j => (congrArg IsUnit ((congrArg Matrix.det
      (Matrix.submatrix_one_equiv (α := k) (Fintype.equivFin (ρ.Slots j a)).symm)).trans
        Matrix.det_one)).mpr isUnit_one) b

/-- The image of zero at an affine point. -/
theorem isPointOf_imageOfZero {a b : ℕ} {A : Type u} [CommRing A] [Algebra k A]
    (x : Spec (CommRingCat.of A) ⟶ (graphAmbient ρ a b).left)
    (hx : x ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (j : Fin ρ.count) {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)}
    (hN : IsPointOf (x ≫ graphAmbientFactor ρ a b j) N) :
    IsPointOf ((x ≫ (imageOfZero ρ a b).left) ≫ ρ.ambientFactor b k j)
      (relationImage N (LinearMap.ker (0 : Matrix (Fin 0) (ρ.Slots j a) A).mulVecLin)) := by
  have h := isPointOf_imageOfConstant ρ (d := fun _ => ⟨0, Nat.succ_pos _⟩)
    (fun _ => (0 : Matrix (Fin 0) _ k)) (fun _ => Fin.elim0)
    (fun _ => (congrArg IsUnit Matrix.det_fin_zero).mpr isUnit_one) b x hx j hN
  have e : LinearMap.ker ((0 : Matrix (Fin 0) (ρ.Slots j a) k).map (algebraMap k A)).mulVecLin =
      LinearMap.ker (0 : Matrix (Fin 0) (ρ.Slots j a) A).mulVecLin := by
    rw [Matrix.map_zero _ (map_zero _)]
  exact e ▸ h

/-- The image of the whole window at an affine point. -/
theorem isPointOf_imageOfWindow {a b : ℕ} {A : Type u} [CommRing A] [Algebra k A]
    (x : Spec (CommRingCat.of A) ⟶ (graphAmbient ρ a b).left)
    (hx : x ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (j : Fin ρ.count) {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)}
    (hN : IsPointOf (x ≫ graphAmbientFactor ρ a b j) N) :
    IsPointOf ((x ≫ (imageOfWindow ρ a b).left) ≫ ρ.ambientFactor b k j)
      (relationImage N (LinearMap.ker (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A).mulVecLin)) := by
  have h := isPointOf_imageOfConstant ρ
    (d := fun j => ⟨Fintype.card (ρ.Slots j a), Nat.lt_succ_self _⟩)
    (fun _ => (1 : Matrix _ _ k).submatrix (Fintype.equivFin _).symm id)
    (fun _ => (Fintype.equivFin _).symm)
    (fun j => (congrArg IsUnit ((congrArg Matrix.det
      (Matrix.submatrix_one_equiv (α := k) (Fintype.equivFin (ρ.Slots j a)).symm)).trans
        Matrix.det_one)).mpr isUnit_one) b x hx j hN
  have e : LinearMap.ker (((1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k).submatrix
      (Fintype.equivFin (ρ.Slots j a)).symm id).map (algebraMap k A)).mulVecLin =
      LinearMap.ker (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A).mulVecLin := by
    rw [← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact ker_mulVecLin_submatrix_equiv _ _
  exact e ▸ h

namespace SliceData

variable {ρ} {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] (D : SliceData ρ a b R)
  {F : Type u} [Field F] [Algebra k F] [Algebra R F] [IsScalarTower k R F]

/-- The rows of the whole of the data. -/
def allRows (j : Fin ρ.count) : Matrix (Fin (D.dim j)) (ρ.Slots j b) R :=
  (Matrix.fromRows (D.image j) (D.upper j)).submatrix (D.rowEquiv j) id

omit [Algebra k R] in
/-- The minor of all the rows. -/
theorem isUnit_allRows (j : Fin ρ.count) :
    IsUnit ((D.allRows j).submatrix id (D.secondColumns j)).det := by
  have e : (D.allRows j).submatrix id (D.secondColumns j) =
      ((Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j)).submatrix
        (D.rowEquiv j) (D.rowEquiv j) := rfl
  rw [e, Matrix.det_submatrix_equiv_self]
  exact D.isUnit_columns j

/-- The point of the rows spanning the image of zero. -/
def upperPoint : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient b k).left :=
  ρ.ambientPoint b (d := fun j => ⟨D.rank j, by have := D.rank_le j; omega⟩) D.upper
    D.upperColumns D.isUnit_upper

/-- The point of all the rows. -/
def rowsPoint : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient b k).left :=
  ρ.ambientPoint b (d := fun j => ⟨Fintype.card (ρ.Slots j a) + D.rank j, by
    have := D.rank_le j; omega⟩) D.allRows D.secondColumns D.isUnit_allRows

theorem isPointOf_upperPoint (j : Fin ρ.count) :
    IsPointOf (D.upperPoint ≫ ρ.ambientFactor b k j) (LinearMap.ker (D.upper j).mulVecLin) := by
  rw [upperPoint, MatrixRealisation.ambientPoint_factor]
  exact isPointOf_chartPoint _ _ _ _

theorem isPointOf_rowsPoint (j : Fin ρ.count) :
    IsPointOf (D.rowsPoint ≫ ρ.ambientFactor b k j)
      (LinearMap.ker (Matrix.fromRows (D.image j) (D.upper j)).mulVecLin) := by
  rw [rowsPoint, MatrixRealisation.ambientPoint_factor,
    ← ker_mulVecLin_submatrix_equiv _ (D.rowEquiv j)]
  exact isPointOf_chartPoint _ _ _ _

section Slice

variable {S : Type u} [CommRing S] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S) (hC : ∀ j, IsUnit (C j).det)

/-- The image of zero under a slice. -/
theorem point_imageOfZero :
    D.point C hC ≫ (imageOfZero ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ D.upperPoint := by
  refine ρ.ambient_hom_ext b ?_ fun j => ?_
  · rw [Category.assoc, Over.w, point_hom, Category.assoc, upperPoint,
      MatrixRealisation.ambientPoint_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have hl := isPointOf_imageOfZero ρ (D.point C hC)
    (D.point_hom C hC) j (D.isPointOf_point C hC j)
  have hr := (D.isPointOf_upperPoint j).map S
  obtain ⟨T, hT⟩ := Grassmannian.exists_rightInverse (D.isUnit_upper j)
  rw [Grassmannian.extendSubmodule_ker hT] at hr
  rw [blocks, relationImage_ker_fromBlocks, ker_fromRows_of_isEmpty] at hl
  exact (hl.unique hr).trans (Category.assoc _ _ _).symm

/-- The image of the window under a slice. -/
theorem point_imageOfWindow :
    D.point C hC ≫ (imageOfWindow ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ D.rowsPoint := by
  refine ρ.ambient_hom_ext b ?_ fun j => ?_
  · rw [Category.assoc, Over.w, point_hom, Category.assoc, rowsPoint,
      MatrixRealisation.ambientPoint_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have hl := isPointOf_imageOfWindow ρ (D.point C hC)
    (D.point_hom C hC) j (D.isPointOf_point C hC j)
  have hr := (D.isPointOf_rowsPoint j).map S
  obtain ⟨T, hT⟩ := Grassmannian.exists_rightInverse (D.isUnit_allRows j)
  have hT' : Matrix.fromRows (D.image j) (D.upper j) * T.submatrix id (D.rowEquiv j).symm = 1 := by
    have e : Matrix.fromRows (D.image j) (D.upper j) =
        (D.allRows j).submatrix (D.rowEquiv j).symm id := by
      ext x y
      simp [allRows]
    rw [e, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hT,
      Matrix.submatrix_one_equiv]
  rw [extendSubmodule_ker_fintype hT'] at hr
  rw [blocks, relationImage_ker_fromBlocks, Matrix.one_mul] at hl
  have hker : LinearMap.ker (Matrix.fromRows (C j * (D.image j).map (algebraMap R S))
      ((D.upper j).map (algebraMap R S))).mulVecLin =
      LinearMap.ker ((Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R S)).mulVecLin := by
    have hinj : Function.Injective (C j).mulVec :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hC j))
    rw [Matrix.fromRows_map]
    ext η
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
      ← Sum.elim_zero_zero, Sum.elim_eq_iff, ← Matrix.mulVec_mulVec]
    refine and_congr_left fun _ => ⟨fun h => hinj (by rw [h, Matrix.mulVec_zero]), fun h => ?_⟩
    rw [h, Matrix.mulVec_zero]
  rw [hker] at hl
  exact (hl.unique hr).trans (Category.assoc _ _ _).symm

end Slice

/-- A point over a field of the open of graphs has a graph matrix. -/
theorem exists_graphMatrix (x : Spec (CommRingCat.of F) ⟶ (graphAmbient ρ a b).left)
    (hx : x ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (j : Fin ρ.count) :
    ∃ (d : ℕ) (G : GraphMatrix F (ρ.Slots j a) (ρ.Slots j b) (Fin d)
      (Fin (d - Fintype.card (ρ.Slots j a)))),
      IsPointOf (x ≫ graphAmbientFactor ρ a b j) (LinearMap.ker G.matrix.mulVecLin) := by
  classical
  set z := x ≫ graphAmbientFactor ρ a b j with hz
  let p : PrimeSpectrum F := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨d, w, hw⟩ := exists_latticeFactorι k (ρ.Slots j a ⊕ ρ.Slots j b) (z p)
  have hrange : Set.range z ⊆
      Set.range (latticeFactorι k (ρ.Slots j a ⊕ ρ.Slots j b) d) := by
    rintro _ ⟨y, rfl⟩
    obtain rfl : y = p := Subsingleton.elim _ _
    exact ⟨w, hw⟩
  have hfac := IsOpenImmersion.lift_fac _ _ hrange
  have hzhom : z ≫ (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    rw [hz, Category.assoc, ← hx]
    exact congrArg (x ≫ ·) (Over.w _)
  let φ : {φ : Spec (CommRingCat.of F) ⟶ Grassmannian.scheme k (ρ.Slots j a ⊕ ρ.Slots j b) d //
      φ ≫ Grassmannian.toBase k (ρ.Slots j a ⊕ ρ.Slots j b) d =
        Spec.map (CommRingCat.ofHom (algebraMap k F))} :=
    ⟨IsOpenImmersion.lift _ _ hrange, by
      rw [← latticeFactorι_hom k (ρ.Slots j a ⊕ ρ.Slots j b) d, ← Category.assoc]
      exact (congrArg (· ≫ _) hfac).trans hzhom⟩
  obtain ⟨g, hg, G, hG⟩ := exists_away_graphMatrix φ (fun y => by
    change (φ.1 ≫ latticeFactorι k (ρ.Slots j a ⊕ ρ.Slots j b) d) y ∈ _
    rw [hfac]
    change (graphOpens k (ρ.Slots j a) (ρ.Slots j b)).ι _ ∈ _
    exact (Scheme.Opens.range_ι _).le ⟨_, rfl⟩) p
  have hgu : IsUnit (algebraMap F F g) :=
    IsUnit.map _ (isUnit_iff_ne_zero.2 fun h => hg (h ▸ p.asIdeal.zero_mem))
  let ψ : Localization.Away g →ₐ[F] F :=
    { IsLocalization.Away.lift g (g := algebraMap F F) hgu with
      commutes' := IsLocalization.Away.lift_eq g hgu }
  refine ⟨d.1, G.map ψ.toRingHom, d, φ, ?_, hfac.symm⟩
  have h := extendSubmodule_algHom ψ G.matrix_mul_eq_one hG
  have hpt : IsPointOf z (Grassmannian.pointsEquiv k _ d F φ).1 := ⟨d, φ, rfl, hfac.symm⟩
  have e : (Grassmannian.pointsEquiv k _ d F φ).1 =
      Grassmannian.extendSubmodule F (Grassmannian.pointsEquiv k _ d F φ).1 :=
    hpt.submodule_unique (by
      have := hpt.map F
      rwa [Algebra.algebraMap_self, show CommRingCat.ofHom (RingHom.id F) = 𝟙 _ from rfl,
        Spec.map_id, Category.id_comp] at this)
  rw [GraphMatrix.map_matrix]
  exact e.trans h

/-- **A point over a field with the two values of a slice is a slice.** -/
theorem exists_point_eq (x : Spec (CommRingCat.of F) ⟶ (graphAmbient ρ a b).left)
    (hx : x ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (h0 : x ≫ (imageOfZero ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ D.upperPoint)
    (h1 : x ≫ (imageOfWindow ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ D.rowsPoint) :
    ∃ (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) F) (hC : ∀ j, IsUnit (C j).det),
      x = D.point C hC := by
  have key : ∀ j, ∃ C : Matrix (ρ.Slots j a) (ρ.Slots j a) F, IsUnit C.det ∧
      IsPointOf (x ≫ graphAmbientFactor ρ a b j)
        (LinearMap.ker (Matrix.fromBlocks 1 (C * (D.image j).map (algebraMap R F)) 0
          ((D.upper j).map (algebraMap R F))).mulVecLin) := fun j => by
    obtain ⟨d, G, hG⟩ := exists_graphMatrix x hx j
    obtain ⟨T₀, hT₀⟩ := Grassmannian.exists_rightInverse (D.isUnit_upper j)
    have hY := isPointOf_imageOfZero ρ x hx j hG
    rw [GraphMatrix.relationImage_ker, GraphMatrix.image, ker_fromRows_of_isEmpty] at hY
    have hY' := (D.isPointOf_upperPoint j).map F
    rw [Grassmannian.extendSubmodule_ker hT₀, ← Category.assoc, ← h0] at hY'
    obtain ⟨T₁, hT₁⟩ := Grassmannian.exists_rightInverse (D.isUnit_allRows j)
    have hT : Matrix.fromRows (D.image j) (D.upper j) * T₁.submatrix id (D.rowEquiv j).symm = 1 := by
      have e : Matrix.fromRows (D.image j) (D.upper j) =
          (D.allRows j).submatrix (D.rowEquiv j).symm id := by
        ext x y
        simp [allRows]
      rw [e, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hT₁,
        Matrix.submatrix_one_equiv]
    have hXY := isPointOf_imageOfWindow ρ x hx j hG
    rw [GraphMatrix.relationImage_ker, GraphMatrix.image, Matrix.one_mul] at hXY
    have hXY' := (D.isPointOf_rowsPoint j).map F
    rw [extendSubmodule_ker_fintype hT, ← Category.assoc, ← h1, Matrix.fromRows_map] at hXY'
    have hTF := congrArg (fun M : Matrix _ _ R => M.map (algebraMap R F)) hT
    simp only [Matrix.map_mul, Matrix.fromRows_map, Matrix.map_one _ (map_zero _) (map_one _)]
      at hTF
    obtain ⟨C, hCu, hC⟩ := G.exists_ker_eq _ _ hTF (hY.submodule_unique hY')
      (hXY.submodule_unique hXY')
    exact ⟨C, hCu, hC ▸ hG⟩
  choose C hC hpt using key
  refine ⟨C, hC, graphAmbient_left_hom_ext ρ a b ?_ fun j => ?_⟩
  · rw [hx, point_hom]
  · exact (hpt j).unique (D.isPointOf_point C hC j)

/-- A map with the two values of slices has its image in the chart of the slices. -/
theorem mem_range_graphChart {W : Scheme.{u}} (ξ : W ⟶ (graphAmbient ρ a b).left)
    (ψ : W ⟶ Spec (CommRingCat.of R))
    (hbase : ξ ≫ (graphAmbient ρ a b).hom = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (h0 : ξ ≫ (imageOfZero ρ a b).left = ψ ≫ D.upperPoint)
    (h1 : ξ ≫ (imageOfWindow ρ a b).left = ψ ≫ D.rowsPoint) (z : W) :
    ξ z ∈ Set.range (graphChart ρ a b D.secondColumns D.inl_mem_range_firstColumns
      D.firstColumns_injective) := by
  let F : Type u := IsLocalRing.ResidueField (W.presheaf.stalk z)
  let r : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of R) := W.fromSpecResidueField z ≫ ψ
  let φ : R →+* F := (Spec.preimage r).hom
  let : Algebra R F := φ.toAlgebra
  let : Algebra k F := (φ.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq' rfl
  have hr : Spec.map (CommRingCat.ofHom (algebraMap R F)) = r := Spec.map_preimage r
  let x : Spec (CommRingCat.of F) ⟶ (graphAmbient ρ a b).left := W.fromSpecResidueField z ≫ ξ
  have hx : x ≫ (graphAmbient ρ a b).hom = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    rw [show algebraMap k F = (algebraMap R F).comp (algebraMap k R) from rfl,
      CommRingCat.ofHom_comp, Spec.map_comp, hr]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hbase).trans (Category.assoc _ _ _).symm)
  obtain ⟨C, hC, hx'⟩ := D.exists_point_eq x hx
    (by
      rw [hr]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h0).trans (Category.assoc _ _ _).symm))
    (by
      rw [hr]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans (Category.assoc _ _ _).symm))
  have hy : x (IsLocalRing.closedPoint F) = ξ z :=
    (Scheme.Hom.comp_apply _ _ _).trans
      (congrArg ξ (Scheme.fromSpecResidueField_apply z _))
  rw [← hy, hx', ← D.chartHom_comp_graphChart C hC]
  exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩

section Immersion

variable {S : Type u} [CommRing S] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S) (hC : ∀ j, IsUnit (C j).det)
  (hgen : Algebra.adjoin R (⋃ j, Set.range (fun p : ρ.Slots j a × ρ.Slots j a => C j p.1 p.2) ∪
    {Ring.inverse (C j).det}) = ⊤)
  {Z : Over (Spec (CommRingCat.of k))} (q : graphAmbient ρ a b ⟶ Z)
  (u : Spec (CommRingCat.of R) ⟶ Z.left) [IsOpenImmersion u]
  (hu : u ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (hpq : D.point C hC ≫ q.left = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u)

include hpq in
omit [IsScalarTower k R S] [Algebra k R] in
/-- The slice lies in the preimage of its base. -/
theorem range_point_subset_preimage :
    Set.range (D.point C hC) ⊆ Set.range (q.left ⁻¹ᵁ u.opensRange).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  exact ⟨Spec.map (CommRingCat.ofHom (algebraMap R S)) x, by
    rw [← Scheme.Hom.comp_apply, ← hpq, Scheme.Hom.comp_apply]⟩

include hgen hu in
/-- **The slice is closed in the whole preimage of its base.** -/
theorem isClosedImmersion_point_preimage :
    IsClosedImmersion (IsOpenImmersion.lift (q.left ⁻¹ᵁ u.opensRange).ι (D.point C hC)
      (D.range_point_subset_preimage C hC q u hpq)) := by
  set V := q.left ⁻¹ᵁ u.opensRange
  set κ := IsOpenImmersion.lift V.ι (D.point C hC) (D.range_point_subset_preimage C hC q u hpq)
  have hκι : κ ≫ V.ι = D.point C hC := IsOpenImmersion.lift_fac _ _ _
  have hVu : Set.range (V.ι ≫ q.left) ⊆ Set.range u := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact x.2
  set ψ := IsOpenImmersion.lift u (V.ι ≫ q.left) hVu
  have hψ : ψ ≫ u = V.ι ≫ q.left := IsOpenImmersion.lift_fac _ _ _
  have hκψ : κ ≫ ψ = Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    rw [← cancel_mono u, Category.assoc, hψ, ← Category.assoc, hκι, hpq]
  have hψbase : ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
      V.ι ≫ (graphAmbient ρ a b).hom := by
    rw [← hu, ← Category.assoc, hψ, Category.assoc, Over.w q]
  let Vk : Over (Spec (CommRingCat.of k)) := Over.mk (V.ι ≫ (graphAmbient ρ a b).hom)
  let ι' : Vk ⟶ graphAmbient ρ a b := Over.homMk V.ι rfl
  let c : (Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient b k).left) → Prop := fun v =>
    v ≫ (ρ.latticeAmbient b k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R))
  let g : ∀ v, c v → (Vk ⟶ ρ.latticeAmbient b k) := fun v hv => Over.homMk (ψ ≫ v) (by
    rw [Category.assoc, hv, hψbase]
    rfl)
  let g₀ := g D.upperPoint (MatrixRealisation.ambientPoint_hom ρ b _ _ _)
  let g₁ := g D.rowsPoint (MatrixRealisation.ambientPoint_hom ρ b _ _ _)
  let e₀ := equalizer.ι (ι' ≫ imageOfZero ρ a b) g₀
  let e₁ := equalizer.ι (e₀ ≫ ι' ≫ imageOfWindow ρ a b) (e₀ ≫ g₁)
  let e := e₁.left ≫ e₀.left
  have he : IsClosedImmersion e := inferInstance
  -- the slice factors through the two equalisers
  let κ' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k S))) ⟶ Vk := Over.homMk κ (by
    change κ ≫ V.ι ≫ _ = _
    rw [← Category.assoc, hκι, point_hom]
    rfl)
  have hκ₀ : κ' ≫ ι' ≫ imageOfZero ρ a b = κ' ≫ g₀ := by
    refine Over.OverMorphism.ext ?_
    change κ ≫ V.ι ≫ (imageOfZero ρ a b).left = κ ≫ ψ ≫ D.upperPoint
    rw [← Category.assoc, hκι, ← Category.assoc, hκψ, point_imageOfZero]
  have hκ₁ : κ' ≫ ι' ≫ imageOfWindow ρ a b = κ' ≫ g₁ := by
    refine Over.OverMorphism.ext ?_
    change κ ≫ V.ι ≫ (imageOfWindow ρ a b).left = κ ≫ ψ ≫ D.rowsPoint
    rw [← Category.assoc, hκι, ← Category.assoc, hκψ, point_imageOfWindow]
  let κ₀ := equalizer.lift κ' hκ₀
  let κ₁ := equalizer.lift κ₀ (show κ₀ ≫ e₀ ≫ ι' ≫ imageOfWindow ρ a b = κ₀ ≫ e₀ ≫ g₁ by
    rw [← Category.assoc κ₀, ← Category.assoc κ₀ e₀, equalizer.lift_ι, hκ₁])
  have hκe : κ₁.left ≫ e = κ := by
    rw [← Category.assoc, ← Over.comp_left, equalizer.lift_ι, ← Over.comp_left, equalizer.lift_ι]
    rfl
  -- their points lie in the chart of the slice
  have hchart : ∀ z, V.ι (e z) ∈ D.chartOpen q.left u := fun z => by
    refine ⟨?_, (e z).2⟩
    refine D.mem_range_graphChart (e ≫ V.ι) (e ≫ ψ) ?_ ?_ ?_ z
    · exact (Category.assoc _ _ _).trans
        ((congrArg (e ≫ ·) hψbase.symm).trans (Category.assoc _ _ _).symm)
    · simp only [e, Category.assoc]
      exact congrArg (fun f => e₁.left ≫ Over.Hom.left f) (equalizer.condition
        (ι' ≫ imageOfZero ρ a b) g₀)
    · simp only [e, Category.assoc]
      exact congrArg Over.Hom.left (equalizer.condition
        (e₀ ≫ ι' ≫ imageOfWindow ρ a b) (e₀ ≫ g₁))
  -- so the slice is closed
  have : IsPreimmersion κ := by
    have := D.isClosedImmersion_point C hC hgen q.left (Over.w q) u hu hpq
    have : IsPreimmersion (κ ≫ V.ι) := by
      rw [hκι, ← IsOpenImmersion.lift_fac (D.chartOpen q.left u).ι (D.point C hC)
        (D.range_point_subset C hC q.left u hpq)]
      infer_instance
    exact IsPreimmersion.of_comp κ V.ι
  refine IsClosedImmersion.of_isPreimmersion κ ?_
  have hsub : Set.range κ ⊆ Set.range e := by
    rw [← hκe]
    rintro _ ⟨x, rfl⟩
    exact ⟨κ₁.left x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  set W := D.chartOpen q.left u
  set κW := IsOpenImmersion.lift W.ι (D.point C hC) (D.range_point_subset C hC q.left u hpq)
  have := D.isClosedImmersion_point C hC hgen q.left (Over.w q) u hu hpq
  have hκW : ∀ x, (V.ι (κ x)) = W.ι (κW x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hκι, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
  -- closed in the chart, with closure inside the chart
  refine isClosed_of_closure_subset fun y hy => ?_
  have hye : y ∈ Set.range e :=
    closure_minimal hsub e.isClosedEmbedding.isClosed_range hy
  obtain ⟨z, rfl⟩ := hye
  obtain ⟨w, hw⟩ : V.ι (e z) ∈ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact hchart z
  have hw' : w ∈ closure (Set.range κW) := by
    have h1 : V.ι (e z) ∈ closure (Set.range (D.point C hC)) := by
      have := image_closure_subset_closure_image V.ι.continuous ⟨_, hy, rfl⟩
      rwa [← Set.range_comp, show (⇑V.ι ∘ ⇑κ) = ⇑(D.point C hC) from
        funext fun x => by rw [← hκι]; rfl] at this
    rw [W.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, hw,
      ← Set.range_comp]
    rwa [show (⇑W.ι ∘ ⇑κW) = ⇑(D.point C hC) from funext fun x => by
      rw [Function.comp_apply, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]]
  rw [κW.isClosedEmbedding.isClosed_range.closure_eq] at hw'
  obtain ⟨x, rfl⟩ := hw'
  exact ⟨x, V.ι.isOpenEmbedding.injective ((hκW x).trans hw)⟩

end Immersion

end SliceData

end LanglandsSatake

end
