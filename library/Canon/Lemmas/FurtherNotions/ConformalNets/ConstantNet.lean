/-
The constant net of the functions on a set.
-/
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.FurtherNotions.ConformalNets.PointFusion
import Canon.Lemmas.VonNeumann.DiagonalTensor
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation

/-!
# The constant net of the functions on a set

The bounded functions on a set `ι`, with the identity as the map of every embedding, form a net; it
is conformal when `ι` is countable. The trivial net is the one of a point, and the tensor product of
the nets of `ι` and `κ` is the one of `ι × κ`. For arbitrary nets, the functions on a set of pairs
of their points form a defect.

## Main definitions

* `FurtherNotions.ConformalNets.constantNet`: the net.
* `FurtherNotions.ConformalNets.productEquiv`: the tensor product of the functions on two sets.

## Main results

* `FurtherNotions.ConformalNets.isConformal_constantNet`: the net is conformal.
* `FurtherNotions.ConformalNets.isDefect_functionDefect`: functions on pairs of points form a defect.
-/

open VonNeumannAlgebra VonNeumannAlgebra.EllTwo GroupVonNeumann Filter Topology
open ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-! ### The trivial net -/

/-- The operator of a scalar. -/
def scalarOp (x : scalarAlgebra.Elements) : ℂ →L[ℂ] ℂ := x.1

/-- It is multiplication by its value at one. -/
theorem scalarOp_apply (x : scalarAlgebra.Elements) (z : ℂ) :
    scalarOp x z = scalarOp x 1 * z := by
  simpa [mul_comm] using (scalarOp x).map_smul z 1

/-- The number of a scalar operator. -/
def scalarValue : scalarAlgebra.Elements →⋆ₐ[ℂ] ℂ where
  toFun x := scalarOp x 1
  map_one' := rfl
  map_mul' x y := scalarOp_apply x (scalarOp y 1)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    show (algebraMap ℂ (ℂ →L[ℂ] ℂ) c) 1 = c
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    have h := ContinuousLinearMap.adjoint_inner_right (scalarOp x) 1 1
    exact (by simpa using h : ContinuousLinearMap.adjoint (scalarOp x) 1 = star (scalarOp x 1))

/-- The trivial net consists of the functions on a point. -/
theorem isCoordinates_scalarValue : IsCoordinates fun _ : Unit => scalarValue where
  normal _ x := by
    have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      (tendsto_comap (f := (toWOT : scalarAlgebra.Elements → scalarAlgebra.space →WOT[ℂ]
        scalarAlgebra.space)) (x := 𝓝 (toWOT x)))) (1 : ℂ) (1 : ℂ)
    have he : ∀ y, ⟪(1 : ℂ), scalarOp y 1⟫_ℂ = scalarValue y := fun y => by
      rw [RCLike.inner_apply, map_one (starRingEnd ℂ), mul_one]
      rfl
    exact ((tendsto_congr he).1 ((congrArg 𝓝 (he x)) ▸ h)).mono_left inf_le_left
  ext {x y} h := Subtype.ext (ContinuousLinearMap.ext fun z : ℂ =>
    (scalarOp_apply x z).trans ((congrArg (· * z) (h ())).trans (scalarOp_apply y z).symm))
  exists_eq c _ _ := ⟨c () • 1, fun _ => by rw [map_smul, map_one, smul_eq_mul, mul_one]⟩

/-- The point of the trivial net. -/
def trivialPoint : NetPoint Net.trivial where
  character _ := scalarValue
  normal _ := isCoordinates_scalarValue.normal ()
  natural _ _ := rfl

/-- It identifies the algebras of the trivial net with functions. -/
theorem isPointNet_trivialPoint : IsPointNet fun _ : Unit => trivialPoint :=
  ⟨fun _ => isCoordinates_scalarValue⟩

/-! ### Functions on a product -/

/-- A unitary that carries one algebra onto another gives an isomorphism of them. -/
def conjEquiv {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} (U : H ≃ₗᵢ[ℂ] K) (h : ∀ {T}, U.conjStarAlgEquiv T ∈ N ↔ T ∈ M) :
    M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    ((U.conjStarAlgEquiv.toStarAlgHom.comp M.toStarSubalgebra.subtype).codRestrict
      N.toStarSubalgebra fun x => h.2 x.2)
    ⟨fun x y hxy => Subtype.ext (U.conjStarAlgEquiv.injective (congrArg Subtype.val hxy)),
      fun y => by
        obtain ⟨x, hx⟩ := U.conjStarAlgEquiv.surjective y.1
        exact ⟨⟨x, h.1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩

section Product

variable {ι κ : Type}

/-- An element multiplies by its values. -/
theorem multiply_value [DecidableEq ι] (x : (SubsetNet.alg ι).Elements) :
    multiply SubsetNet.value x = SubsetNet.toOp x :=
  DiagonalOperators.ext_single fun k => by
    rw [SubsetNet.toOp_single]
    refine lp.ext (funext fun j => ?_)
    rw [multiply_apply]
    show _ = SubsetNet.value k x * (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) j
    by_cases hj : j = k
    · rw [hj]
    · rw [lp.single_apply_ne _ _ _ hj, mul_zero, mul_zero]

/-- A function of the first component, on the tensor product. -/
theorem conj_leftAmp [DecidableEq ι] (x : (SubsetNet.alg ι).Elements) :
    (splitting (Equiv.refl (ι × κ))).conjStarAlgEquiv (leftAmp (SubsetNet.toOp x)) =
      multiply (fun r : ι × κ => SubsetNet.value r.1) x :=
  ext_delta fun r => by
    rw [multiply_delta, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (delta r : GroupL2 (ι × κ)) = _ from (pairing_delta (Equiv.refl (ι × κ)) r.1 r.2).symm,
      ← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, leftAmp_tensorVector,
      ← multiply_value, multiply_delta, HilbertTensor.smul_tensorVector, map_smul]

/-- A function of the second component, on the tensor product. -/
theorem conj_rightAmp [DecidableEq κ] (y : (SubsetNet.alg κ).Elements) :
    (splitting (Equiv.refl (ι × κ))).conjStarAlgEquiv (rightAmp (SubsetNet.toOp y)) =
      multiply (fun r : ι × κ => SubsetNet.value r.2) y :=
  ext_delta fun r => by
    rw [multiply_delta, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (delta r : GroupL2 (ι × κ)) = _ from (pairing_delta (Equiv.refl (ι × κ)) r.1 r.2).symm,
      ← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, rightAmp_tensorVector,
      ← multiply_value, multiply_delta, HilbertTensor.tensorVector_smul, map_smul]

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The functions on a set are their own commutant. -/
theorem commutant_diagonal :
    (DiagonalOperators.diagonal ι).commutant = DiagonalOperators.diagonal ι :=
  SetLike.coe_injective ((coe_commutant _).trans DiagonalOperators.centralizer_diagonal)

/-- The tensor product of the functions on two sets consists of the functions on the product. -/
theorem conj_mem_diagonal_iff {T : HilbertTensor (GroupL2 ι) (GroupL2 κ) →L[ℂ] _} :
    (splitting (Equiv.refl (ι × κ))).conjStarAlgEquiv T ∈ DiagonalOperators.diagonal (ι × κ) ↔
      T ∈ spatialTensor (DiagonalOperators.diagonal ι) (DiagonalOperators.diagonal κ) := by
  let U := (splitting (Equiv.refl (ι × κ))).conjStarAlgEquiv
  have h : spatialTensor (DiagonalOperators.diagonal ι) (DiagonalOperators.diagonal κ) =
      (spatialTensor (DiagonalOperators.diagonal ι) (DiagonalOperators.diagonal κ)).commutant := by
    rw [commutant_spatialTensor, commutant_diagonal, commutant_diagonal]
  rw [h, mem_commutant_spatialTensor_iff]
  refine ⟨fun hT => ⟨fun x hx => U.injective ?_, fun y hy => U.injective ?_⟩, fun hT => ?_⟩
  · rw [map_mul, map_mul]
    exact (congrArg (· * U T) (conj_leftAmp ⟨x, hx⟩)).trans
      ((DiagonalOperators.mul_comm_of_mem_diagonal (evaluate (fun r : ι × κ => SubsetNet.value r.1)
        (fun _ => isCoordinates_value.normal _) ⟨x, hx⟩).2 hT).trans
          (congrArg (U T * ·) (conj_leftAmp ⟨x, hx⟩)).symm)
  · rw [map_mul, map_mul]
    exact (congrArg (· * U T) (conj_rightAmp ⟨y, hy⟩)).trans
      ((DiagonalOperators.mul_comm_of_mem_diagonal (evaluate (fun r : ι × κ => SubsetNet.value r.2)
        (fun _ => isCoordinates_value.normal _) ⟨y, hy⟩).2 hT).trans
          (congrArg (U T * ·) (conj_rightAmp ⟨y, hy⟩)).symm)
  · refine DiagonalOperators.mem_diagonal_iff_commute.2 fun r => ?_
    obtain ⟨x, y, hxy⟩ := exists_coordProj_eq isCoordinates_value isCoordinates_value
      (p := (Prod.fst : ι × κ → ι)) (q := Prod.snd) (fun _ _ => Prod.ext) r
    have hx := congrArg U (hT.1 _ x.2)
    have hy := congrArg U (hT.2 _ y.2)
    rw [map_mul, map_mul] at hx hy
    rw [hxy, ← conj_leftAmp, ← conj_rightAmp]
    exact (mul_assoc _ _ _).trans ((congrArg (U (leftAmp x.1) * ·) hy).trans
      ((mul_assoc _ _ _).symm.trans ((congrArg (· * U (rightAmp y.1)) hx).trans (mul_assoc _ _ _))))

variable (ι κ) in
/-- The tensor product of the functions on two sets, as the functions on the product. -/
def productEquiv :
    (spatialTensor (SubsetNet.alg ι).alg (SubsetNet.alg κ).alg).toStarSubalgebra ≃⋆ₐ[ℂ]
      (SubsetNet.alg (ι × κ)).alg.toStarSubalgebra :=
  conjEquiv (splitting (Equiv.refl (ι × κ))) conj_mem_diagonal_iff

/-- The values of a function of the first component. -/
theorem value_leftFactor (x : (SubsetNet.alg ι).Elements) (r : ι × κ) :
    SubsetNet.value r (productEquiv ι κ (leftFactor _ x)) = SubsetNet.value r.1 x :=
  (congrArg (SubsetNet.value r) (Subtype.ext (conj_leftAmp x))).trans
    (value_evaluate (fun r : ι × κ => SubsetNet.value r.1)
      (fun _ => isCoordinates_value.normal _) x r)

/-- The values of a function of the second component. -/
theorem value_rightFactor (y : (SubsetNet.alg κ).Elements) (r : ι × κ) :
    SubsetNet.value r (productEquiv ι κ (rightFactor _ y)) = SubsetNet.value r.2 y :=
  (congrArg (SubsetNet.value r) (Subtype.ext (conj_rightAmp y))).trans
    (value_evaluate (fun r : ι × κ => SubsetNet.value r.2)
      (fun _ => isCoordinates_value.normal _) y r)

end Product

/-! ### The constant net -/

section Constant

variable (ι : Type) [DecidableEq ι]

/-- The constant net of the bounded functions on a set. -/
def constantNet : Net where
  alg _ := SubsetNet.alg ι
  map _ := LinearMap.id
  map_one _ := rfl
  map_star _ _ := rfl
  map_mul _ _ _ _ := rfl
  map_mul_rev _ _ := isCoordinates_value.comm
  map_normal _ := (NormalStarAlgHom.id _).isNormal
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

variable {ι}

/-- A point of the set is one of the net. -/
def constantPoint (k : ι) : NetPoint (constantNet ι) where
  character _ := SubsetNet.value k
  normal _ := isCoordinates_value.normal k
  natural _ _ := rfl

/-- These identify its algebras with functions. -/
theorem isPointNet_constantPoint : IsPointNet (constantPoint : ι → NetPoint (constantNet ι)) :=
  ⟨fun _ => isCoordinates_value⟩

/-- The product of functions on the set. -/
def diagonalHom (ι : Type) [DecidableEq ι] :
    NormalStarAlgHom (spatialTensor (SubsetNet.alg ι).alg (SubsetNet.alg ι).alg)
      (SubsetNet.alg ι).alg :=
  (evaluate (fun k : ι => SubsetNet.value (k, k)) fun _ => isCoordinates_value.normal _).comp
    (.ofEquiv (productEquiv ι ι))

/-- **The constant net of functions on a countable set is a conformal net.** -/
theorem isConformal_constantNet [Countable ι] : (constantNet ι).IsConformal where
  separable _ := TopologicalSpace.isSeparable_univ_iff.1 <|
    ((Set.countable_range (delta : ι → GroupL2 ι)).isSeparable.span (R := ℂ)).closure.mono
      (dense_span_delta).closure_eq.ge
  continuous _ _ _ _ _ _ hε := Eventually.of_forall fun _ _ _ =>
    (norm_eq_zero.2 (sub_eq_zero.2 rfl)).le.trans hε.le
  locality _ _ _ := isCoordinates_value.comm
  strongAdditivity _ _ _ := SmallNets.isGeneratedBy_of_surjective (fun x => x) (fun y => ⟨y, rfl⟩)
    (Set.union_subset (Set.range_subset_iff.2 fun x => x.2) (Set.range_subset_iff.2 fun x => x.2))
    Set.subset_union_left
  split _ _ _ _ _ := ⟨diagonalHom ι, fun x => isCoordinates_value.ext fun k =>
    (value_evaluate (fun k : ι => SubsetNet.value (k, k)) (fun _ => isCoordinates_value.normal _)
      _ k).trans (value_leftFactor x (k, k)), fun y => isCoordinates_value.ext fun k =>
    (value_evaluate (fun k : ι => SubsetNet.value (k, k)) (fun _ => isCoordinates_value.normal _)
      _ k).trans (value_rightFactor y (k, k))⟩
  innerCovariance _ _ _ := ⟨1, one_mem _, fun x => by
    show x = 1 * x * star 1
    rw [star_one, one_mul, mul_one]⟩
  vacuumSectorLo _ _ _ _ := ⟨isCoordinates_value.standard, multiply SubsetNet.value,
    isNormalMap_multiply isCoordinates_value.normal, fun _ => rfl, fun _ => rfl⟩
  vacuumSectorHi _ _ _ _ := ⟨isCoordinates_value.standard, multiply SubsetNet.value,
    isNormalMap_multiply isCoordinates_value.normal, fun _ => rfl, fun _ => rfl⟩

end Constant

/-! ### Defects -/

section Defect

variable {A B : Net} {R : Type} [DecidableEq R]

/-- The action of a net by its values at points extends to the double of an interval. -/
theorem extendsToDouble_restrict (a : R → NetPoint A) {J D : Interval} (σ τ : Interval.Emb J D) :
    A.ExtendsToDouble (SubsetNet.alg R) (restrict a J) σ τ :=
  ⟨isCoordinates_value.standard, multiply fun r => (a r).character D,
    isNormalMap_multiply fun r => (a r).normal D,
    fun x => multiply_congr fun r => ((a r).natural σ x).trans (value_restrict a J x r).symm,
    fun x => multiply_congr fun r => ((a r).natural τ x).trans (value_restrict a J x r).symm⟩

/-- **Functions on a set of pairs of points of two nets form a defect.** -/
theorem isDefect_functionDefect (a : R → NetPoint A) (b : R → NetPoint B) :
    (functionDefect a b).IsDefect where
  locality_white _ _ _ _ _ := isCoordinates_value.comm _ _
  locality_black _ _ _ _ _ := isCoordinates_value.comm _ _
  locality_white_white _ _ _ _ _ := isCoordinates_value.comm _ _
  locality_black_black _ _ _ _ _ := isCoordinates_value.comm _ _
  locality_white_black _ _ _ _ := isCoordinates_value.comm _ _
  additivity _ _ _ := SmallNets.isGeneratedBy_of_surjective (fun x => x) (fun y => ⟨y, rfl⟩)
    (Set.union_subset (Set.range_subset_iff.2 fun x => x.2) (Set.range_subset_iff.2 fun x => x.2))
    Set.subset_union_left
  additivity_white _ _ _ := SmallNets.isGeneratedBy_of_surjective (fun x => x) (fun y => ⟨y, rfl⟩)
    (Set.union_subset (Set.range_subset_iff.2 fun x => x.2) (Set.range_subset_iff.2 fun x =>
      (restrict a _ x).2)) Set.subset_union_left
  additivity_black _ _ _ := SmallNets.isGeneratedBy_of_surjective (fun x => x) (fun y => ⟨y, rfl⟩)
    (Set.union_subset (Set.range_subset_iff.2 fun x => x.2) (Set.range_subset_iff.2 fun x =>
      (restrict b _ x).2)) Set.subset_union_left
  vacuumSectorLo _ _ _ _ _ := extendsToDouble_restrict a _ _
  vacuumSectorHi _ _ _ _ _ := extendsToDouble_restrict b _ _

end Defect

end FurtherNotions.ConformalNets
