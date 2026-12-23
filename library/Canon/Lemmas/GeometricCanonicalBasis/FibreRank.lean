import Canon.Lemmas.GeometricCanonicalBasis.SpanImage
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices of functions, point by point

A matrix of functions on a scheme is a linear map at every point. The points at which it is
injective, or surjective, form an open set, and both properties are kept by morphisms of schemes.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Field

variable {K L m n : Type*} [Field K] [Field L] [Fintype m] [Fintype n]

/-- Over a field, a matrix gives an injective map exactly when it has a left inverse. -/
theorem injective_mulVec_iff [DecidableEq n] (A : Matrix m n K) :
    Function.Injective A.mulVec ↔ ∃ B : Matrix n m K, B * A = 1 := by
  classical
  refine ⟨fun h => ?_, fun ⟨B, hB⟩ => ?_⟩
  · obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
    refine ⟨g.toMatrix', ?_⟩
    rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
      Matrix.toLin'_one]
    exact hg
  · refine Function.LeftInverse.injective (g := B.mulVec) fun v => ?_
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]

/-- Over a field, a matrix gives a surjective map exactly when its transpose gives an injective
one. -/
theorem surjective_mulVec_iff (A : Matrix m n K) :
    Function.Surjective A.mulVec ↔ Function.Injective A.transpose.mulVec := by
  classical
  rw [Matrix.mulVec_surjective_iff_exists_right_inverse, injective_mulVec_iff]
  refine ⟨fun ⟨B, h⟩ => ⟨B.transpose, ?_⟩, fun ⟨B, h⟩ => ⟨B.transpose, ?_⟩⟩
  · rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  · rw [← A.transpose_transpose, ← Matrix.transpose_mul, h, Matrix.transpose_one]

/-- A matrix is injective exactly when it is so over a larger field. -/
theorem injective_mulVec_map_iff (A : Matrix m n K) (f : K →+* L) :
    Function.Injective (A.map f).mulVec ↔ Function.Injective A.mulVec := by
  classical
  refine ⟨fun h v w hvw => ?_, fun h => ?_⟩
  · refine f.injective.comp_left (h ?_)
    ext i
    rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, hvw]
  · obtain ⟨B, hB⟩ := (injective_mulVec_iff A).1 h
    refine (injective_mulVec_iff _).2 ⟨B.map f, ?_⟩
    rw [← Matrix.map_mul, hB, Matrix.map_one _ f.map_zero f.map_one]

/-- A matrix is surjective exactly when it is so over a larger field. -/
theorem surjective_mulVec_map_iff (A : Matrix m n K) (f : K →+* L) :
    Function.Surjective (A.map f).mulVec ↔ Function.Surjective A.mulVec := by
  rw [surjective_mulVec_iff, surjective_mulVec_iff]
  exact injective_mulVec_map_iff A.transpose f

end Field

open Matrix in
/-- In a split exact sequence of free modules, the bases of the two ends give one of the middle. -/
theorem exists_basis_of_splitting {R l m n : Type*} [CommRing R] [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n]
    (h : Fintype.card n = Fintype.card l + Fintype.card m) {A : Matrix n m R} {B : Matrix n l R}
    {P : Matrix l n R} {C : Matrix m n R} (hPA : P * A = 0) (hPB : P * B = 1) (hCA : C * A = 1) :
    ∃ b : Module.Basis (l ⊕ m) R (n → R), ⇑b = Sum.elim B.col A.col := by
  have h₁ : P.fromRows (C - C * B * P) * B.fromCols A = 1 := by
    rw [fromRows_mul_fromCols, hPB, hPA, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, hPB,
      Matrix.mul_one, sub_self, Matrix.mul_assoc (C * B), hPA, Matrix.mul_zero, hCA, sub_zero,
      fromBlocks_one]
  have h₂ := (mul_eq_one_comm_of_card_eq _ _ R (by rw [Fintype.card_sum, h])).1 h₁
  refine ⟨.ofEquivFun (toLin'OfInv h₂ h₁), funext fun j => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  ext i
  rcases j with j | j <;> simp [toLin'OfInv]

section Span

variable {R R' κ ι : Type*} [CommRing R] [CommRing R'] [Fintype ι] (φ : R →+* R')

/-- The image of the range of a matrix spans the range of the matrix of the images. -/
theorem span_image_range_mulVecLin (A : Matrix κ ι R) :
    Submodule.span R' ((φ ∘ ·) '' (A.mulVecLin.range : Set (κ → R))) =
      (A.map φ).mulVecLin.range := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, span_comp_image_span, ← Set.range_comp]
  rfl

/-- The image of all vectors spans all vectors. -/
theorem span_image_top [Finite κ] :
    Submodule.span R' ((φ ∘ ·) '' ((⊤ : Submodule R (κ → R)) : Set (κ → R))) = ⊤ := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨b, hb⟩ := exists_basis_comp φ (Pi.basisFun R κ)
  refine eq_top_iff.2 (b.span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  exact ⟨_, trivial, (hb j).symm⟩

end Span

variable {X : Scheme.{u}}

/-- The value of a function at a point is that of its restriction. -/
theorem evaluation_map {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (f : Γ(X, V)) :
    X.evaluation U x hx (X.presheaf.map i.op f) = X.evaluation V x (i.le hx) f :=
  congrArg (X.residue x) (TopCat.Presheaf.germ_res_apply X.presheaf i x hx f)

/-- The value of a matrix of functions after a morphism of schemes. -/
theorem map_appTop_evaluation {Y : Scheme.{u}} {m n : Type*} (A : Matrix m n Γ(X, ⊤)) (f : Y ⟶ X)
    (y : Y) : (A.map f.appTop).map (Y.evaluation ⊤ y trivial) =
      (A.map (X.evaluation ⊤ (f y) trivial)).map (f.residueFieldMap y) :=
  Matrix.ext fun i j => (Scheme.Γevaluation_naturality_apply f y (A i j)).symm

/-- A matrix of functions with a left inverse is injective at every point. -/
theorem injective_mulVec_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n Γ(X, ⊤)} {B : Matrix n m Γ(X, ⊤)} (h : B * A = 1) (x : X) :
    Function.Injective (A.map (X.evaluation ⊤ x trivial)).mulVec := by
  refine (injective_mulVec_iff _).2 ⟨B.map (X.evaluation ⊤ x trivial), ?_⟩
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- A matrix of functions with a right inverse is surjective at every point. -/
theorem surjective_mulVec_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n Γ(X, ⊤)} {B : Matrix n m Γ(X, ⊤)} (h : A * B = 1) (x : X) :
    Function.Surjective (A.map (X.evaluation ⊤ x trivial)).mulVec := by
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.2 ⟨B.map (X.evaluation ⊤ x trivial), ?_⟩
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- A matrix over the residue field of a point is the value of a matrix of functions near it. -/
theorem exists_matrix_evaluation {m n : Type*} [Finite m] [Finite n] (x : X)
    (M : Matrix m n (X.residueField x)) : ∃ (U : X.Opens) (hx : x ∈ U) (N : Matrix m n Γ(X, U)),
      N.map (X.evaluation U x hx) = M := by
  have key (i : m) (j : n) : ∃ (U : X.Opens) (hx : x ∈ U) (f : Γ(X, U)),
      X.evaluation U x hx f = M i j := by
    obtain ⟨s, hs⟩ := X.residue_surjective x (M i j)
    obtain ⟨U, hx, f, rfl⟩ := X.presheaf.exists_germ_eq s
    exact ⟨U, hx, f, hs⟩
  choose U hx f hf using key
  let W : X.Opens := ⟨⋂ i, ⋂ j, U i j, isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => (U i j).2⟩
  have hW (i : m) (j : n) : W ≤ U i j := (Set.iInter_subset _ i).trans (Set.iInter_subset _ j)
  exact ⟨W, Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => hx i j,
    .of fun i j => X.presheaf.map (homOfLE (hW i j)).op (f i j),
    Matrix.ext fun i j => (evaluation_map _ _ _ _).trans (hf i j)⟩

/-- The restriction of a matrix of functions to an open set. -/
def restrictMatrix {m n : Type*} (A : Matrix m n Γ(X, ⊤)) (U : X.Opens) : Matrix m n Γ(X, U) :=
  A.map (X.presheaf.map (homOfLE le_top).op)

/-- A matrix of functions and its restriction to an open set have the same values at the points of
this set. -/
theorem restrictMatrix_evaluation {m n : Type*} (A : Matrix m n Γ(X, ⊤)) {U : X.Opens} (x : X)
    (hx : x ∈ U) :
    (restrictMatrix A U).map (X.evaluation U x hx) = A.map (X.evaluation ⊤ x trivial) :=
  Matrix.ext fun _ _ => evaluation_map _ _ _ _

/-- The restriction of a matrix of functions to `U` and then to `V` is its restriction to `V`. -/
theorem restrictMatrix_map {m n : Type*} (A : Matrix m n Γ(X, ⊤)) {U V : X.Opens} (i : V ⟶ U) :
    (restrictMatrix A U).map (X.presheaf.map i.op) = restrictMatrix A V :=
  Matrix.ext fun _ _ => (X.presheaf.map_comp_apply _ _ _).symm

/-- A square matrix of functions that is the identity at a point is invertible near it. -/
theorem exists_opens_isUnit {n : Type*} [Fintype n] [DecidableEq n] {U : X.Opens} {x : X}
    (hx : x ∈ U) (M : Matrix n n Γ(X, U)) (h : M.map (X.evaluation U x hx) = 1) :
    ∃ (V : X.Opens) (i : V ⟶ U), x ∈ V ∧ IsUnit (M.map (X.presheaf.map i.op)) := by
  refine ⟨X.basicOpen M.det, homOfLE (X.basicOpen_le _), ?_, ?_⟩
  · rw [← X.evaluation_ne_zero_iff_mem_basicOpen x hx]
    have h' : X.evaluation U x hx M.det = (M.map (X.evaluation U x hx)).det :=
      (X.evaluation U x hx).hom.map_det M
    rw [h', h, Matrix.det_one]
    exact one_ne_zero
  · rw [Matrix.isUnit_iff_isUnit_det]
    exact ((X.presheaf.map (homOfLE (X.basicOpen_le M.det)).op).hom.map_det M) ▸
      RingedSpace.isUnit_res_basicOpen X.toRingedSpace M.det

/-- A matrix of functions that is injective at a point has a left inverse near it. -/
theorem exists_opens_left_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n Γ(X, ⊤)) (x : X)
    (h : Function.Injective (A.map (X.evaluation ⊤ x trivial)).mulVec) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ B : Matrix n m Γ(X, U), B * restrictMatrix A U = 1 := by
  obtain ⟨B, hB⟩ := (injective_mulVec_iff _).1 h
  obtain ⟨U, hx, N, rfl⟩ := exists_matrix_evaluation x B
  obtain ⟨V, i, hxV, hV⟩ := exists_opens_isUnit hx (N * restrictMatrix A U) (by
    rw [Matrix.map_mul, restrictMatrix_evaluation, hB])
  obtain ⟨C, hC⟩ := hV.exists_left_inv
  refine ⟨V, hxV, C * N.map (X.presheaf.map i.op), ?_⟩
  rw [Matrix.mul_assoc, ← restrictMatrix_map A i, ← Matrix.map_mul, hC]

/-- The points at which a matrix of functions is injective form an open set. -/
theorem isOpen_setOf_injective_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n Γ(X, ⊤)) :
    IsOpen {x : X | Function.Injective (A.map (X.evaluation ⊤ x trivial)).mulVec} := by
  classical
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨U, hxU, B, hB⟩ := exists_opens_left_inverse A x hx
  refine ⟨U, fun y hy => (injective_mulVec_iff _).2 ⟨B.map (X.evaluation U y hy), ?_⟩, U.2, hxU⟩
  rw [← restrictMatrix_evaluation A y hy, ← Matrix.map_mul, hB]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- A matrix of functions that is surjective at a point has a right inverse near it. -/
theorem exists_opens_right_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n Γ(X, ⊤)) (x : X)
    (h : Function.Surjective (A.map (X.evaluation ⊤ x trivial)).mulVec) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ B : Matrix n m Γ(X, U), restrictMatrix A U * B = 1 := by
  obtain ⟨U, hx, B, hB⟩ := exists_opens_left_inverse A.transpose x ((surjective_mulVec_iff _).1 h)
  refine ⟨U, hx, B.transpose, ?_⟩
  rw [← Matrix.transpose_one, ← hB, Matrix.transpose_mul]
  rfl

/-- The points at which a matrix of functions is surjective form an open set. -/
theorem isOpen_setOf_surjective_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n Γ(X, ⊤)) :
    IsOpen {x : X | Function.Surjective (A.map (X.evaluation ⊤ x trivial)).mulVec} := by
  simp_rw [surjective_mulVec_iff]
  exact isOpen_setOf_injective_mulVec A.transpose

end ComparisonTheorems.GeometricCanonicalBasis
