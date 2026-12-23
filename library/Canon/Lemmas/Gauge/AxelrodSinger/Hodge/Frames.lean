/-
The adjoint bundle of a flat connection as a flat metric bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Existence
import Canon.Lemmas.Gauge.PrincipalDivision
import Canon.Lemmas.Manifold.FlatFrames
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Orthonormal parallel frames of the adjoint bundle

An invariant inner product on the Lie algebra, an orthonormal basis and a parallel section near
every point give the adjoint bundle as a flat metric bundle: the frame near a point is the basis
in its section, and two frames differ by the matrix of the adjoint action of a locally constant
element of the group.

## Main definitions

* `Gauge.AxelrodSinger.AdjointFrames`: the sections and the basis.
* `Gauge.AxelrodSinger.AdjointFrames.flatFrames`: the flat frames.
* `Gauge.AxelrodSinger.AdjointFrames.coordinate`: the coordinates in the basis.

## Main results

* `Gauge.AxelrodSinger.nonempty_adjointFrames`: they exist.
* `Gauge.AxelrodSinger.AdjointFrames.coordinate_sec`: the change of coordinates.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}

variable (Θ B) in
/-- A parallel section near every point and an orthonormal basis of the invariant form. -/
structure AdjointFrames where
  /-- The basis. -/
  basis : Basis (Fin (finrank ℝ E)) ℝ E
  /-- The basis is orthonormal. -/
  orthonormal : ∀ i j, B (basis i) (basis j) = if i = j then 1 else 0
  /-- The form is invariant. -/
  invariant : IsInvariantUnderAdjointAction I G B
  /-- The domain of the section of a point. -/
  dom : M → Set M
  /-- The section of a point. -/
  sec : M → M → P.E
  /-- The sections are parallel. -/
  isParallel : ∀ x, IsParallelSection Θ (dom x) (sec x)
  /-- The domain contains the point. -/
  mem : ∀ x, x ∈ dom x

/-- The adjoint action of a product. -/
theorem adjointMap_mul_apply (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (a b : G) (v : E) :
    adjointMap I (a * b) v = adjointMap I a (adjointMap I b v) :=
  LieGroup.adjoint_mul_apply I a b v

namespace AdjointFrames

variable (F : AdjointFrames Θ B) {c x : M}

open scoped Classical in
/-- The element of the group between the section at `c` and that at the point, at the point. -/
def element (c x : M) : G :=
  if h : ∃ a : G, F.sec x x = op a • F.sec c x then h.choose else 1

/-- The element carries the one section to the other. -/
theorem sec_eq_smul (hx : x ∈ F.dom c) : F.sec x x = op (F.element c x) • F.sec c x := by
  have h : ∃ a : G, F.sec x x = op a • F.sec c x := by
    obtain ⟨a, ha⟩ := P.exists_smul_eq
      (((F.isParallel c).2.2 x hx).1.trans ((F.isParallel x).2.2 x (F.mem x)).1.symm)
    exact ⟨a, ha.symm⟩
  rw [element, dif_pos h]
  exact h.choose_spec

/-- Near a point the elements are products. -/
theorem eventually_element (hx : x ∈ F.dom c) :
    ∀ᶠ y in 𝓝 x, F.element c y = F.element c x * F.element x y := by
  obtain ⟨a, ha⟩ := (F.isParallel c).eventually_eq_smul (F.isParallel x) hx (F.mem x)
  have hax : a = F.element c x :=
    P.smul_left_injective (F.sec c x) (ha.self_of_nhds.2.2.symm.trans (F.sec_eq_smul hx))
  filter_upwards [ha] with y hy
  refine P.smul_left_injective (F.sec c y) ?_
  show op (F.element c y) • F.sec c y = op (F.element c x * F.element x y) • F.sec c y
  rw [← F.sec_eq_smul hy.1, op_mul, mul_smul, ← hax, ← hy.2.2, F.sec_eq_smul hy.2.1]

/-- The coordinate along a member of the basis. -/
def coordinate [FiniteDimensional ℝ E] (a : Fin (finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (F.basis.coord a)

/-- The form gives the coordinates. -/
theorem apply_basis_eq (a : Fin (finrank ℝ E)) (v : E) : B (F.basis a) v = F.basis.coord a v := by
  conv_lhs => rw [← F.basis.sum_repr v]
  simp only [map_sum, map_smul, F.orthonormal, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The matrix of the adjoint action of an element in the basis. -/
def matrix (a : G) : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  fun i j => F.basis.coord i (adjointMap I a (F.basis j))

/-- The matrix of a product. -/
theorem matrix_mul (a b : G) : F.matrix (a * b) = F.matrix a * F.matrix b := by
  ext i j
  show F.basis.coord i (adjointMap I (a * b) (F.basis j)) =
    ∑ l, F.basis.coord i (adjointMap I a (F.basis l)) *
      F.basis.coord l (adjointMap I b (F.basis j))
  rw [adjointMap_mul_apply]
  conv_lhs => rw [← F.basis.sum_repr (adjointMap I b (F.basis j))]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The matrix of the adjoint action is orthogonal. -/
theorem transpose_mul_matrix (a : G) : (F.matrix a)ᵀ * F.matrix a = 1 := by
  ext i j
  show ∑ l, F.basis.coord l (adjointMap I a (F.basis i)) *
    F.basis.coord l (adjointMap I a (F.basis j)) = (1 : Matrix _ _ ℝ) i j
  have h : B (adjointMap I a (F.basis i)) (adjointMap I a (F.basis j)) =
      B (F.basis i) (F.basis j) := F.invariant a (F.basis i) (F.basis j)
  rw [F.orthonormal] at h
  rw [Matrix.one_apply, ← h]
  conv_rhs =>
    rw [← F.basis.sum_repr (adjointMap I a (F.basis i)), map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul, LinearMap.smul_apply, F.apply_basis_eq, smul_eq_mul]
    rfl

/-- **The adjoint bundle as a flat metric bundle.** -/
def flatFrames : Manifold.FlatFrames (finrank ℝ E) M where
  nhds x := ⟨⟨F.dom x, (F.isParallel x).1⟩, F.mem x⟩
  change c x := F.matrix (F.element c x)
  transpose_mul c x _ := F.transpose_mul_matrix _
  eventually_change c x hx := (F.eventually_element hx).mono fun y hy => by
    rw [hy, matrix_mul]

/-- The components along the section at `c` of a value given along the section of the point. -/
theorem coordinate_sec [FiniteDimensional ℝ E] {η : P.E → E}
    (hη : ∀ (a : G) (p : P.E), η (op a • p) = adjointMap I a⁻¹ (η p)) (hx : x ∈ F.dom c)
    (i : Fin (finrank ℝ E)) :
    F.coordinate i (η (F.sec c x)) =
      ∑ j, F.flatFrames.change c x i j • F.coordinate j (η (F.sec x x)) := by
  have h : η (F.sec c x) = adjointMap I (F.element c x) (η (F.sec x x)) := by
    have h1 := hη (F.element c x)⁻¹ (F.sec x x)
    rwa [inv_inv, F.sec_eq_smul hx, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul,
      ← F.sec_eq_smul hx] at h1
  rw [h]
  show F.basis.coord i (adjointMap I (F.element c x) (η (F.sec x x))) =
    ∑ j, F.basis.coord i (adjointMap I (F.element c x) (F.basis j)) •
      F.basis.coord j (η (F.sec x x))
  conv_lhs => rw [← F.basis.sum_repr (η (F.sec x x))]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end AdjointFrames

section Existence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}

/-- **An invariant inner product has frames.** -/
theorem nonempty_adjointFrames
    (hB : LinearMap.BilinForm.IsSymm B ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      IsInvariantUnderAdjointAction I G B) :
    Nonempty (AdjointFrames Θ B) := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := B) ⟨hB.1.eq⟩
  have h0 : ∀ i, 0 < Real.sqrt (B (v i) (v i)) := fun i =>
    Real.sqrt_pos.2 (hB.2.1 _ (v.ne_zero i))
  have hq : ∀ x : M, ∃ p : P.E, P.proj p = x := fun x => P.surjective_proj x
  choose q hq using hq
  choose U s _ hxU hs _ using fun x : M =>
    exists_isParallelSection Θ (q x) isOpen_univ (mem_univ _)
  refine ⟨⟨v.unitsSMul fun i => Units.mk0 (Real.sqrt (B (v i) (v i)))⁻¹ (inv_ne_zero (h0 i).ne'),
    fun i j => ?_, hB.2.2, U, s, hs, fun x => by simpa only [hq x] using hxU x⟩⟩
  simp only [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hB.2.1 _ (v.ne_zero i)).le,
      inv_mul_cancel₀ (hB.2.1 _ (v.ne_zero i)).ne']
  · rw [show B (v i) (v j) = 0 from hv h, mul_zero, mul_zero]

end Existence

end Gauge.AxelrodSinger

end
