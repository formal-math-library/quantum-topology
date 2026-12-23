/-
Straight closed curves on the flat torus and the signed count of their common points.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Surface.TorusHomologyAction
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Straight closed curves on the torus

An integral matrix `M` maps the two circles of the torus `ℝ² / ℤ²` to the straight closed curves in
the directions of its columns.  If the determinant is not zero, these curves are transverse and
have `|det M|` common points, all with the sign of `det M`.  So the signed count is `det M`, which
is also the intersection number of the classes of the two curves.

## Main results

* `FurtherNotions.TorusCurves.card_common`: the number of common points.
* `FurtherNotions.TorusCurves.transverse_and_intersectionNumber`: the signed count is the value of the
  intersection form on the homology classes.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Module Manifold Manifold.FlatTorus

noncomputable section

namespace FurtherNotions.TorusCurves

/-- The closed curve `s ↦ s m` of the torus in the direction of an integral vector `m`. -/
def curve (m : Fin 2 → ℤ) (s : FlatTorus 1) : FlatTorus 2 := fun i => m i • s 0

/-- The linear map `x ↦ x m` of the line to the plane. -/
def lineMap (m : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (WithLp.toLp 2 fun i => (m i : ℝ))

/-- The coordinates of the linear map. -/
theorem lineMap_apply (m : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    lineMap m x i = m i * x 0 := by
  simp [lineMap, mul_comm]

/-- The linear map covers the curve. -/
theorem curve_proj (m : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 1)) :
    curve m (proj x) = proj (lineMap m x) := by
  funext i
  change m i • ((x 0 : ℝ) : AddCircle (1 : ℝ)) = ((lineMap m x i : ℝ) : AddCircle (1 : ℝ))
  rw [lineMap_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- The curve is smooth. -/
theorem contMDiff_curve (m : Fin 2 → ℤ) : ContMDiff (𝓡 1) (𝓡 2) ∞ (curve m) := by
  refine contMDiff_of_comp_proj ?_
  rw [show curve m ∘ proj = proj ∘ lineMap m from funext (curve_proj m)]
  exact (contMDiff_proj ∞).comp (lineMap m).contDiff.contMDiff

/-- The differential of the curve, in the coordinates of the two tori. -/
theorem mfderiv_curve (m : Fin 2 → ℤ) (s : FlatTorus 1) :
    mfderiv (𝓡 1) (𝓡 2) (curve m) s = lineMap m := by
  obtain ⟨x, rfl⟩ := proj_surjective s
  have hp : MDifferentiableAt (𝓡 1) (𝓡 1) (proj : EuclideanSpace ℝ (Fin 1) → FlatTorus 1) x :=
    (contMDiff_proj 1 x).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp x ((contMDiff_curve m).mdifferentiable (by simp) (proj x)) hp
  have h2 := mfderiv_comp x ((contMDiff_proj (d := 2) 1 (lineMap m x)).mdifferentiableAt
    one_ne_zero) (lineMap m).differentiableAt.mdifferentiableAt
  rw [show curve m ∘ proj = proj ∘ lineMap m from funext (curve_proj m), h2, mfderiv_proj,
    mfderiv_proj, mfderiv_eq_fderiv, (lineMap m).fderiv] at h1
  exact h1.symm

/-! ### Common points -/

section Points

variable (M : Matrix (Fin 2) (Fin 2) ℤ)

/-- The first coordinate of the real solution of `M (x, -y) = k`. -/
def solOne (k : Fin 2 → ℤ) : ℝ := (M 1 1 * k 0 - M 0 1 * k 1) / M.det

/-- The second coordinate of the real solution of `M (x, -y) = k`. -/
def solTwo (k : Fin 2 → ℤ) : ℝ := (M 1 0 * k 0 - M 0 0 * k 1) / M.det

/-- The common points of the curves in the directions of the columns of `M`, by integral vectors:
the classes of the real solutions of `M (x, -y) = k`. -/
def solution : (Fin 2 → ℤ) →+ FlatTorus 1 × FlatTorus 1 where
  toFun k := (fun _ => (solOne M k : AddCircle (1 : ℝ)), fun _ => (solTwo M k : AddCircle (1 : ℝ)))
  map_zero' := by
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
      simp [solOne, solTwo] <;> rfl
  map_add' k l := by
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
    · change (solOne M (k + l) : AddCircle (1 : ℝ)) = solOne M k + solOne M l
      rw [← AddCircle.coe_add]
      congr 1
      simp only [solOne, Pi.add_apply]
      push_cast
      ring
    · change (solTwo M (k + l) : AddCircle (1 : ℝ)) = solTwo M k + solTwo M l
      rw [← AddCircle.coe_add]
      congr 1
      simp only [solTwo, Pi.add_apply]
      push_cast
      ring

variable {M} (hM : M.det ≠ 0)

include hM

/-- The solution of the system of linear equations `M (x, -y) = k`. -/
theorem solve_iff (x y : ℝ) (k : Fin 2 → ℤ) :
    (∀ i, M i 0 * x - M i 1 * y = k i) ↔ x = solOne M k ∧ y = solTwo M k := by
  have h : (M.det : ℝ) ≠ 0 := Int.cast_ne_zero.2 hM
  have hd : (M.det : ℝ) = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [Matrix.det_fin_two]
    push_cast
    ring
  rw [Fin.forall_fin_two, solOne, solTwo, eq_div_iff h, eq_div_iff h]
  constructor
  · rintro ⟨h0, h1⟩
    rw [← h0, ← h1, hd]
    constructor <;> ring
  · rintro ⟨h0, h1⟩
    constructor <;> refine mul_right_cancel₀ h ?_
    · linear_combination (M 0 0 : ℝ) * h0 - M 0 1 * h1 + k 0 * hd.symm
    · linear_combination (M 1 0 : ℝ) * h0 - M 1 1 * h1 + k 1 * hd.symm

/-- The pairs of parameters with a common point are those given by integral vectors. -/
theorem mem_range_solution_iff (p : FlatTorus 1 × FlatTorus 1) :
    p ∈ (solution M).range ↔ curve (fun i => M i 0) p.1 = curve (fun i => M i 1) p.2 := by
  have key : ∀ x y : ℝ, (∀ i, M i 0 • (x : AddCircle (1 : ℝ)) = M i 1 • (y : AddCircle (1 : ℝ))) ↔
      ∃ k : Fin 2 → ℤ, ∀ i, M i 0 * x - M i 1 * y = k i := by
    intro x y
    rw [← Classical.skolem (p := fun i (k : ℤ) => (M i 0 * x - M i 1 * y : ℝ) = k)]
    refine forall_congr' fun i => ?_
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← sub_eq_zero, ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff]
    simp [zsmul_eq_mul, eq_comm]
  constructor
  · rintro ⟨k, rfl⟩
    exact funext ((key _ _).2 ⟨k, (solve_iff hM _ _ k).2 ⟨rfl, rfl⟩⟩)
  · obtain ⟨s, t⟩ := p
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (s 0)
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (t 0)
    intro h
    obtain ⟨k, hk⟩ := (key x y).1 fun i => by
      have h' := congrFun h i
      change M i 0 • s 0 = M i 1 • t 0 at h'
      rwa [← hx, ← hy] at h'
    obtain ⟨rfl, rfl⟩ := (solve_iff hM _ _ k).1 hk
    refine ⟨k, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩ <;> rw [Fin.eq_zero j]
    exacts [hx, hy]

/-- The integral vectors that give the common point at the origin are those of the lattice spanned
by the columns of `M`. -/
theorem mem_ker_solution_iff (k : Fin 2 → ℤ) :
    k ∈ (solution M).ker ↔ k ∈ LinearMap.range (Matrix.toLin' M) := by
  rw [AddMonoidHom.mem_ker, LinearMap.mem_range]
  have h1 : solution M k = 0 ↔ (solOne M k : AddCircle (1 : ℝ)) = 0 ∧
      (solTwo M k : AddCircle (1 : ℝ)) = 0 := by
    rw [Prod.ext_iff]
    exact and_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [h1, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨![a, -b], funext fun i => ?_⟩
    have h := (solve_iff hM a b k).2 ⟨ha, hb⟩ i
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h' : (M i 0 * a - M i 1 * b : ℤ) = k i := by exact_mod_cast h
    simp [← h', sub_eq_add_neg]
  · rintro ⟨v, rfl⟩
    have h := (solve_iff hM (v 0) (-v 1) (Matrix.toLin' M v)).1 fun i => by
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast
      ring
    exact ⟨⟨v 0, h.1⟩, -v 1, by rw [← h.2]; push_cast; rfl⟩

/-- **The number of common points** of the two curves is the absolute value of the determinant. -/
theorem card_common : Nat.card {p : FlatTorus 1 × FlatTorus 1 |
    curve (fun i => M i 0) p.1 = curve (fun i => M i 1) p.2} = M.det.natAbs := by
  have hinj : Function.Injective (Matrix.toLin' M) := Matrix.mulVec_injective_of_det_ne_zero hM
  have hker : (solution M).ker = (LinearMap.range (Matrix.toLin' M)).toAddSubgroup :=
    AddSubgroup.ext fun k => mem_ker_solution_iff hM k
  have hcard := Submodule.natAbs_det_equiv (LinearMap.range (Matrix.toLin' M))
    (LinearEquiv.ofInjective (Matrix.toLin' M) hinj)
  have hdet : LinearMap.det ((LinearMap.range (Matrix.toLin' M)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective (Matrix.toLin' M) hinj :
        (Fin 2 → ℤ) →+ LinearMap.range (Matrix.toLin' M)))) = M.det :=
    LinearMap.det_toLin' M
  rw [← hdet, hcard]
  have hset : {p : FlatTorus 1 × FlatTorus 1 |
      curve (fun i => M i 0) p.1 = curve (fun i => M i 1) p.2} = (solution M).range :=
    Set.ext fun p => (mem_range_solution_iff hM p).symm
  rw [hset]
  refine (Nat.card_congr
    (QuotientAddGroup.quotientKerEquivRange (solution M)).toEquiv).symm.trans ?_
  rw [hker]
  rfl

end Points

/-! ### Signs -/

section Sign

variable (M : Matrix (Fin 2) (Fin 2) ℤ)

/-- The dimensions of the two curves add up to that of the torus. -/
theorem finrank_add : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + finrank ℝ (EuclideanSpace ℝ (Fin 1)) =
    finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp

/-- The standard basis, indexed by the dimension. -/
def stdBasis (d : ℕ) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ
    (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The standard basis gives the orientation of the torus. -/
theorem stdBasis_orientation (d : ℕ) (q : FlatTorus d) :
    (stdBasis d).orientation = (FlatTorus.orientation d).toFun q :=
  Basis.orientation_reindex _ _

/-- Every common point has the sign of the determinant. -/
theorem intersectionSign_curve {s t : FlatTorus 1}
    (h : curve (fun i => M i 0) s = curve (fun i => M i 1) t) :
    intersectionSign (FlatTorus.orientation 1) (FlatTorus.orientation 1) (FlatTorus.orientation 2)
      (curve fun i => M i 0) (curve fun i => M i 1) s t = SignType.sign M.det := by
  rw [FurtherTheory.intersectionSign_eq_sign_det (FlatTorus.orientation 1) (FlatTorus.orientation 1)
    (FlatTorus.orientation 2) finrank_add h (stdBasis_orientation 1 s) (stdBasis_orientation 1 t)
    (stdBasis_orientation 2 _)]
  have hmat : (stdBasis 2).toMatrix (FurtherTheory.imageFamily (𝓡 1) (𝓡 1) (𝓡 2) finrank_add
      (curve fun i => M i 0) (curve fun i => M i 1) s t (stdBasis 1) (stdBasis 1)) =
      (M.map (Int.cast : ℤ → ℝ)).submatrix (finCongr finrank_euclideanSpace_fin)
        (finCongr finrank_euclideanSpace_fin) := by
    ext i j
    rw [Basis.toMatrix_apply, Matrix.submatrix_apply, Matrix.map_apply]
    have hi : ∀ v : EuclideanSpace ℝ (Fin 2), (stdBasis 2).repr v i =
        v (finCongr finrank_euclideanSpace_fin i) := fun v => by
      simp [stdBasis]
    rw [hi]
    obtain ⟨k, rfl⟩ : ∃ k, j = k.cast finrank_add := ⟨j.cast finrank_add.symm, by simp⟩
    have hone : ∀ l : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
        stdBasis 1 l = EuclideanSpace.single 0 1 := fun l => by
      simp [stdBasis, Fin.eq_zero]
    induction k using Fin.addCases with
    | left l =>
      have hl : finCongr finrank_euclideanSpace_fin ((Fin.castAdd _ l).cast finrank_add) =
          (0 : Fin 2) := Fin.ext (by
        have h1 := l.2.trans_eq finrank_euclideanSpace_fin
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_zero]
        omega)
      have happ : FurtherTheory.imageFamily (𝓡 1) (𝓡 1) (𝓡 2) finrank_add
          (curve fun i => M i 0) (curve fun i => M i 1) s t (stdBasis 1) (stdBasis 1)
          ((Fin.castAdd _ l).cast finrank_add) =
          lineMap (fun i => M i 0) (EuclideanSpace.single 0 1) := by
        refine (Fin.append_left _ _ l).trans ?_
        rw [hone, mfderiv_curve]
        rfl
      rw [happ, hl, lineMap_apply]
      simp
    | right l =>
      have hl : finCongr finrank_euclideanSpace_fin ((Fin.natAdd _ l).cast finrank_add) =
          (1 : Fin 2) := Fin.ext (by
        have h1 := l.2.trans_eq finrank_euclideanSpace_fin
        simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_one,
          finrank_euclideanSpace_fin]
        omega)
      have happ : FurtherTheory.imageFamily (𝓡 1) (𝓡 1) (𝓡 2) finrank_add
          (curve fun i => M i 0) (curve fun i => M i 1) s t (stdBasis 1) (stdBasis 1)
          ((Fin.natAdd _ l).cast finrank_add) =
          lineMap (fun i => M i 1) (EuclideanSpace.single 0 1) := by
        refine (Fin.append_right _ _ l).trans ?_
        rw [hone, mfderiv_curve]
        rfl
      rw [happ, hl, lineMap_apply]
      simp
  rw [hmat, Matrix.det_submatrix_equiv_self,
    show (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) M).symm]
  rcases lt_trichotomy M.det 0 with h0 | h0 | h0
  · rw [sign_neg h0, sign_neg (Int.cast_lt_zero.2 h0)]
  · rw [h0, Int.cast_zero, sign_zero, sign_zero]
  · rw [sign_pos h0, sign_pos (Int.cast_pos.2 h0)]

/-- **The signed count.**  The curves in the directions of the columns of `M` are transverse, and
the signs of their common points add up to the determinant. -/
theorem transverse_and_intersectionNumber_curve (hM : M.det ≠ 0) :
    Transverse (𝓡 1) (𝓡 1) (𝓡 2) (curve fun i => M i 0) (curve fun i => M i 1) ∧
      intersectionNumber (FlatTorus.orientation 1) (FlatTorus.orientation 1)
        (FlatTorus.orientation 2) (curve fun i => M i 0) (curve fun i => M i 1) = M.det := by
  have hsign : ∀ s t, curve (fun i => M i 0) s = curve (fun i => M i 1) t →
      intersectionSign (FlatTorus.orientation 1) (FlatTorus.orientation 1) (FlatTorus.orientation 2)
        (curve fun i => M i 0) (curve fun i => M i 1) s t = SignType.sign M.det := fun s t h =>
    intersectionSign_curve M h
  refine ⟨fun s t h => ?_, ?_⟩
  · refine ((intersectionSign_ne_zero_iff (oA := FlatTorus.orientation 1)
      (oB := FlatTorus.orientation 1) (oN := FlatTorus.orientation 2)).1 ?_).2.2
    rw [hsign s t h, ← Int.sign_eq_sign]
    exact mt Int.sign_eq_zero_iff_zero.1 hM
  · have hcard := card_common hM
    have hfin : {p : FlatTorus 1 × FlatTorus 1 |
        curve (fun i => M i 0) p.1 = curve (fun i => M i 1) p.2}.Finite :=
      Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by rw [hcard]; simpa using hM))
    have hsum : ∀ p ∈ hfin.toFinset, intersectionSign (FlatTorus.orientation 1)
        (FlatTorus.orientation 1) (FlatTorus.orientation 2) (curve fun i => M i 0)
        (curve fun i => M i 1) p.1 p.2 = SignType.sign M.det := fun p hp => by
      rw [Set.Finite.mem_toFinset] at hp
      exact hsign p.1 p.2 hp
    rw [intersectionNumber_eq_sum _ _ _ _ _ hfin.toFinset fun p hp =>
        intersectionSign_of_ne fun h => hp (hfin.mem_toFinset.2 h),
      Finset.sum_congr rfl hsum, Finset.sum_const, ← Nat.card_eq_card_finite_toFinset hfin, hcard,
      nsmul_eq_mul, ← Int.sign_eq_sign, mul_comm]
    exact Int.sign_mul_natAbs M.det

end Sign

/-! ### Homology classes -/

/-- The map of an integer matrix carries the pair of the two circles to a pair with the determinant
for its intersection number. -/
theorem homologyForm_map (M : Matrix (Fin 2) (Fin 2) ℤ) :
    homologyForm ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (matrixContinuousMap M))).hom circleOne)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (matrixContinuousMap M))).hom circleTwo) =
      M.det := by
  have hcomb : ∀ a b : ℤ, windingValues (a • circleOne + b • circleTwo) = (a, b) := fun a b => by
    rw [map_add, map_zsmul, map_zsmul, windingValues_circleOne, windingValues_circleTwo]
    simp
  have h1 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (matrixContinuousMap M))).hom circleOne =
      M 0 0 • circleOne + M 1 0 • circleTwo := windingValues_injective <| by
    rw [hcomb, ← dualMap_windingClassTwo, windingValues_map_dualMap, periodOne_windingClassTwo,
      periodTwo_windingClassTwo]
    simp
  have h2 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (matrixContinuousMap M))).hom circleTwo =
      M 0 1 • circleOne + M 1 1 • circleTwo := windingValues_injective <| by
    rw [hcomb, show circleTwo = dualMap (-windingClassOne ℤ) by
      rw [map_neg, dualMap_windingClassOne, neg_neg], windingValues_map_dualMap, map_neg, map_neg,
      periodOne_windingClassOne, periodTwo_windingClassOne]
    simp
  have hz : ∀ (a b : ℤ) x y, homologyForm (a • x) (b • y) = a * b * homologyForm x y :=
    fun a b x y => by
      rw [map_zsmul, ← LinearMap.flip_apply, map_zsmul, LinearMap.flip_apply, smul_eq_mul,
        smul_eq_mul]
      ring
  rw [h1, h2, Matrix.det_fin_two]
  simp only [map_add, LinearMap.add_apply, hz, homologyForm_self, homologyForm_circleOne_circleTwo,
    homologyForm_circleTwo_circleOne]
  ring

/-- **The signed count is the intersection number of the homology classes.**  The map of an integral
matrix with determinant other than zero carries the two circles of the torus to transverse closed
curves, and the signs of their common points add up to the value of the intersection form on the
classes of these curves. -/
theorem transverse_and_intersectionNumber {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    Transverse (𝓡 1) (𝓡 1) (𝓡 2) (fun s : FlatTorus 1 => matrixMap M ![s 0, 0])
        (fun t : FlatTorus 1 => matrixMap M ![0, t 0]) ∧
      intersectionNumber (FlatTorus.orientation 1) (FlatTorus.orientation 1)
          (FlatTorus.orientation 2) (fun s : FlatTorus 1 => matrixMap M ![s 0, 0])
          (fun t : FlatTorus 1 => matrixMap M ![0, t 0]) =
        homologyForm
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (matrixContinuousMap M))).hom circleOne)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (matrixContinuousMap M))).hom circleTwo) := by
  have h1 : (fun s : FlatTorus 1 => matrixMap M ![s 0, 0]) = curve fun i => M i 0 :=
    funext fun s => funext fun i => by simp [matrixMap, curve, Fin.sum_univ_two]
  have h2 : (fun t : FlatTorus 1 => matrixMap M ![0, t 0]) = curve fun i => M i 1 :=
    funext fun s => funext fun i => by simp [matrixMap, curve, Fin.sum_univ_two]
  rw [h1, h2, homologyForm_map]
  exact transverse_and_intersectionNumber_curve M hM

end FurtherNotions.TorusCurves
