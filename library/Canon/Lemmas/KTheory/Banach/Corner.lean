/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.Banach.CollapseCompression

/-!
# Corners of an algebra of compact operators at invariant subspaces

Let a compact group `E` act on a Hilbert space by a strongly continuous isometric representation
whose restriction to the kernel of `q : E → H` is scalar, so that `H` acts on the compact
operators by conjugation.  For a finite-dimensional invariant subspace the operators that live
on it form an invariant corner, equivariantly isomorphic to a matrix algebra with a projective
action.

## Main results

* `KTheory.IsCompactOperatorModel`: the algebra is that of the compact operators with this action.
* `KTheory.corner` and `KTheory.IsCompactOperatorModel.cornerAction`: the corner and its action.
* `KTheory.IsCompactOperatorModel.compressHom_bijective`: the corner is a matrix algebra.
-/

open InnerProductSpace Matrix

namespace KTheory

section Subspace

variable {E : Type*} [Group E] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {W : E →* (𝓗 →L[ℂ] 𝓗)}

namespace FiniteInvariant

/-- The projection onto an invariant subspace commutes with the operators. -/
theorem starProjection_mul (hiso : ∀ e v, ‖W e v‖ = ‖v‖) (V : FiniteInvariant W) (e : E) :
    V.1.starProjection * W e = W e * V.1.starProjection :=
  ContinuousLinearMap.ext fun x => V.starProjection_comm hiso e x

variable (V : FiniteInvariant W)

/-- The dimension of an invariant subspace. -/
noncomputable abbrev dim : ℕ := Module.finrank ℂ V.1

/-- The vectors of an orthonormal basis of an invariant subspace, in the whole space. -/
noncomputable def vec (i : Fin V.dim) : 𝓗 := (stdOrthonormalBasis ℂ V.1 i : 𝓗)

/-- The basis vectors lie in the subspace. -/
theorem vec_mem (i : Fin V.dim) : V.vec i ∈ V.1 :=
  (stdOrthonormalBasis ℂ V.1 i).2

/-- The inner products of the basis vectors. -/
theorem inner_vec (i j : Fin V.dim) :
    inner ℂ (V.vec i) (V.vec j) = if i = j then 1 else 0 := by
  simpa [vec] using orthonormal_iff_ite.1 (stdOrthonormalBasis ℂ V.1).orthonormal i j

/-- The projection in terms of the basis. -/
theorem starProjection_apply (x : 𝓗) :
    V.1.starProjection x = ∑ i, inner ℂ (V.vec i) x • V.vec i := by
  simp [(stdOrthonormalBasis ℂ V.1).starProjection_eq_sum_rankOne, vec]

/-- A vector of the subspace is the sum of its components. -/
theorem sum_inner_smul {x : 𝓗} (hx : x ∈ V.1) : ∑ i, inner ℂ (V.vec i) x • V.vec i = x := by
  rw [← V.starProjection_apply, Submodule.starProjection_eq_self_iff.2 hx]

/-- The matrix of the compression of an operator to an invariant subspace. -/
noncomputable def coeff (T : 𝓗 →L[ℂ] 𝓗) : Matrix (Fin V.dim) (Fin V.dim) ℂ :=
  Matrix.of fun i j => inner ℂ (V.vec i) (T (V.vec j))

/-- The entries of the matrix of a compression. -/
@[simp]
theorem coeff_apply (T : 𝓗 →L[ℂ] 𝓗) (i j : Fin V.dim) :
    V.coeff T i j = inner ℂ (V.vec i) (T (V.vec j)) := rfl

/-- The matrix of a product, when the right factor keeps the subspace. -/
theorem coeff_mul (T S : 𝓗 →L[ℂ] 𝓗) (hS : ∀ j, S (V.vec j) ∈ V.1) :
    V.coeff (T * S) = V.coeff T * V.coeff S := by
  ext i j
  rw [coeff_apply, mul_apply_eq_comp, ← V.sum_inner_smul (hS j), map_sum, inner_sum,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul, inner_smul_right, coeff_apply, coeff_apply, mul_comm]

/-- The matrix of the identity. -/
theorem coeff_one : V.coeff 1 = 1 := by
  ext i j
  simp [V.inner_vec, Matrix.one_apply]

/-- The matrices of the operators of the representation form a representation. -/
noncomputable def matrixRep : E →* Matrix (Fin V.dim) (Fin V.dim) ℂ where
  toFun e := V.coeff (W e)
  map_one' := by rw [map_one, V.coeff_one]
  map_mul' a b := by rw [map_mul, V.coeff_mul _ _ fun j => V.2.2 b _ (V.vec_mem j)]

/-- The values of the representation on an invariant subspace. -/
@[simp]
theorem matrixRep_apply (e : E) : V.matrixRep e = V.coeff (W e) := rfl

/-- The conjugation of the matrices by the representation on an invariant subspace. -/
noncomputable def conjMatrix :
    E →* (Matrix (Fin V.dim) (Fin V.dim) ℂ →ₐ[ℂ] Matrix (Fin V.dim) (Fin V.dim) ℂ) where
  toFun e :=
    AlgHom.ofLinearMap
      (LinearMap.mulLeft ℂ (V.matrixRep e) ∘ₗ LinearMap.mulRight ℂ (V.matrixRep e⁻¹))
      (by simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
            LinearMap.mulRight_apply, one_mul]
          rw [← map_mul, mul_inv_cancel, map_one])
      fun a b => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply]
        calc V.matrixRep e * (a * b * V.matrixRep e⁻¹)
            = V.matrixRep e * a * (V.matrixRep e⁻¹ * V.matrixRep e) * b * V.matrixRep e⁻¹ := by
              rw [← map_mul, inv_mul_cancel, map_one]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
  map_one' := AlgHom.ext fun X => by simp [-FiniteInvariant.matrixRep_apply]
  map_mul' a b := AlgHom.ext fun X => by
    change V.matrixRep (a * b) * (X * V.matrixRep (a * b)⁻¹) = V.matrixRep a *
      (V.matrixRep b * (X * V.matrixRep b⁻¹) * V.matrixRep a⁻¹)
    rw [map_mul, _root_.mul_inv_rev, map_mul]
    simp only [Matrix.mul_assoc]

/-- The values of the conjugation. -/
theorem conjMatrix_apply
    (e : E) (X : Matrix (Fin V.dim) (Fin V.dim) ℂ) :
    V.conjMatrix e X = V.matrixRep e * X * V.matrixRep e⁻¹ :=
  (Matrix.mul_assoc (V.matrixRep e) X (V.matrixRep e⁻¹)).symm

end FiniteInvariant

end Subspace

variable {H E : Type*} [Group H] [TopologicalSpace H] [Group E] [TopologicalSpace E]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- The map `ev` identifies `A` with the compact operators and the action of `H` with the
conjugation by the representation `W` of `E`, whose kernel over `H` acts by the scalars `χ`. -/
structure IsCompactOperatorModel (α : AlgAction H A) (q : E →* H) (χ : E → ℂ)
    (W : E →* (𝓗 →L[ℂ] 𝓗)) (ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) : Prop where
  /-- The projection of the extension is continuous. -/
  continuous_proj : Continuous q
  /-- The projection of the extension is onto. -/
  surjective_proj : Function.Surjective q
  /-- The representation is strongly continuous. -/
  continuous_rep : ∀ v, Continuous fun e => W e v
  /-- The representation is isometric. -/
  isometry_rep : ∀ e v, ‖W e v‖ = ‖v‖
  /-- The kernel acts by scalars. -/
  twisted_rep : ∀ k, q k = 1 → W k = χ k • 1
  /-- The identification is isometric. -/
  norm_map : ∀ a, ‖ev a‖ = ‖a‖
  /-- The values are compact. -/
  isCompactOperator : ∀ a, IsCompactOperator (ev a)
  /-- Every compact operator is a value. -/
  exists_eq : ∀ T : 𝓗 →L[ℂ] 𝓗, IsCompactOperator T → ∃ a, ev a = T
  /-- The action is the conjugation. -/
  conj : ∀ e a, ev (α.toFun (q e) a) = W e * ev a * W e⁻¹

variable (ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗))

/-- The elements whose operator is left unchanged on both sides by the projection onto an
invariant subspace. -/
noncomputable def corner {E : Type*} [Group E] {W : E →* (𝓗 →L[ℂ] 𝓗)} (V : FiniteInvariant W) :
    NonUnitalSubalgebra ℂ A where
  carrier := {a | V.1.starProjection * ev a = ev a ∧ ev a * V.1.starProjection = ev a}
  add_mem' {a b} ha hb := by
    constructor
    · rw [map_add, mul_add, ha.1, hb.1]
    · rw [map_add, add_mul, ha.2, hb.2]
  zero_mem' := by simp
  mul_mem' {a b} ha hb := by
    constructor
    · rw [map_mul, ← mul_assoc, ha.1]
    · rw [map_mul, mul_assoc, hb.2]
  smul_mem' c a ha := by
    constructor
    · rw [map_smul, mul_smul_comm, ha.1]
    · rw [map_smul, smul_mul_assoc, ha.2]

/-- The norm of a subalgebra is compatible with the scalars. -/
local instance {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (S : NonUnitalSubalgebra ℂ A) : NormedSpace ℂ S where
  norm_smul_le c a := norm_smul_le c (a : A)

variable {ev}

/-- The criterion for lying in a corner. -/
theorem mem_corner {E : Type*} [Group E] {W : E →* (𝓗 →L[ℂ] 𝓗)} {V : FiniteInvariant W} {a : A} :
    a ∈ corner ev V ↔
      V.1.starProjection * ev a = ev a ∧ ev a * V.1.starProjection = ev a := Iff.rfl

section Instances

-- Named instances keep the types that mention a corner small.
variable {E : Type*} [Group E] {W : E →* (𝓗 →L[ℂ] 𝓗)} (V : FiniteInvariant W)

/-- The normed ring of a corner. -/
noncomputable instance cornerNormedRing : NonUnitalNormedRing (corner ev V) :=
  NonUnitalSubalgebra.nonUnitalNormedRing _

/-- The scalars of a corner. -/
noncomputable instance cornerNormedSpace : NormedSpace ℂ (corner ev V) where
  norm_smul_le c a := norm_smul_le c (a : A)

/-- The scalars of a corner associate with its product. -/
instance cornerIsScalarTower [IsScalarTower ℂ A A] :
    IsScalarTower ℂ (corner ev V) (corner ev V) :=
  inferInstance

/-- The scalars of a corner commute with its product. -/
instance cornerSMulCommClass [SMulCommClass ℂ A A] :
    SMulCommClass ℂ (corner ev V) (corner ev V) :=
  inferInstance

end Instances

variable {α : AlgAction H A} {q : E →* H} {χ : E → ℂ} {W : E →* (𝓗 →L[ℂ] 𝓗)}

section Compress

omit [TopologicalSpace E]

variable (ev) in
/-- The matrix of an element of a corner. -/
noncomputable def compressHom (V : FiniteInvariant W) :
    corner ev V →ₙₐ[ℂ] Matrix (Fin V.dim) (Fin V.dim) ℂ where
  toFun a := V.coeff (ev a)
  map_smul' c a := by
    ext i j
    simp [inner_smul_right]
  map_zero' := by
    ext i j
    simp
  map_add' a b := by
    ext i j
    simp [inner_add_right]
  map_mul' a b := by
    rw [NonUnitalSubalgebra.coe_mul, map_mul]
    exact V.coeff_mul _ _ fun j => by
      rw [← b.2.1, mul_apply_eq_comp]
      exact Submodule.starProjection_apply_mem _ _

/-- The values of the matrix of an element of a corner. -/
theorem compressHom_apply (V : FiniteInvariant W) (a : corner ev V) :
    compressHom ev V a = V.coeff (ev a) := rfl

end Compress

namespace IsCompactOperatorModel

/-- The identification is continuous. -/
theorem continuous_ev (hM : IsCompactOperatorModel α q χ W ev) : Continuous ev :=
  (AddMonoidHomClass.isometry_of_norm ev hM.norm_map).continuous

/-- The identification is injective. -/
theorem injective_ev (hM : IsCompactOperatorModel α q χ W ev) : Function.Injective ev :=
  (AddMonoidHomClass.isometry_of_norm ev hM.norm_map).injective

/-- A corner is complete. -/
theorem completeSpace_corner [CompleteSpace A] (hM : IsCompactOperatorModel α q χ W ev)
    (V : FiniteInvariant W) : CompleteSpace (corner ev V) :=
  IsClosed.completeSpace_coe (s := (corner ev V : Set A))
    (hs := (isClosed_eq (continuous_const.mul hM.continuous_ev) hM.continuous_ev).inter
      (isClosed_eq (hM.continuous_ev.mul continuous_const) hM.continuous_ev))

variable (hM : IsCompactOperatorModel α q χ W ev) (V : FiniteInvariant W)

include hM in
/-- The corner of an invariant subspace is invariant. -/
theorem toFun_mem_corner (h : H) {a : A} (ha : a ∈ corner ev V) :
    α.toFun h a ∈ corner ev V := by
  obtain ⟨e, rfl⟩ := hM.surjective_proj h
  refine mem_corner.2 ⟨?_, ?_⟩
  · rw [hM.conj, ← mul_assoc, ← mul_assoc, V.starProjection_mul hM.isometry_rep,
      mul_assoc (W e), ha.1]
  · rw [hM.conj, mul_assoc, ← V.starProjection_mul hM.isometry_rep, ← mul_assoc,
      mul_assoc (W e), ha.2]

/-- The action on the corner of an invariant subspace. -/
noncomputable def cornerAction : AlgAction H (corner ev V) where
  toFun h := NonUnitalAlgHom.codRestrict
    ((α.toFun h).comp (NonUnitalSubalgebraClass.subtype _)) _
    fun a => hM.toFun_mem_corner V h a.2
  map_one a := Subtype.ext (α.map_one a)
  map_mul g h a := Subtype.ext (α.map_mul g h a)
  continuous := Continuous.subtype_mk
    (α.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- The values of the action on a corner. -/
@[simp]
theorem coe_cornerAction (h : H) (a : corner ev V) :
    ((hM.cornerAction V).toFun h a : A) = α.toFun h a := rfl

include hM in
/-- The representation on an invariant subspace is a twisted one. -/
theorem isTwistedExtension_matrixRep : IsTwistedExtension χ V.matrixRep q where
  continuous_proj := hM.continuous_proj
  continuous_rep := continuous_matrix fun i j =>
    (continuous_const (y := V.vec i)).inner (hM.continuous_rep (V.vec j))
  twisted_rep k hk := by
    ext i j
    simp [hM.twisted_rep k hk, V.inner_vec, Matrix.one_apply, inner_smul_right]

include hM in
/-- Elements over the same element of `H` conjugate the matrices alike. -/
theorem conjMatrix_eq_of_proj_eq {a b : E} (h : q a = q b) :
    V.conjMatrix a = V.conjMatrix b := by
  have hX := (hM.isTwistedExtension_matrixRep V).twisted_rep
  obtain ⟨k, hk, rfl⟩ : ∃ k, q k = 1 ∧ b = a * k :=
    ⟨a⁻¹ * b, by rw [map_mul, map_inv, h, inv_mul_cancel], by group⟩
  have hk' : q k⁻¹ = 1 := by rw [map_inv, hk, inv_one]
  rw [map_mul (V.conjMatrix)]
  refine AlgHom.ext fun X => ?_
  change V.conjMatrix a X = V.conjMatrix a (V.conjMatrix k X)
  rcases isEmpty_or_nonempty (Fin V.dim) with h0 | h0
  · congr 1
    ext i j
    exact isEmptyElim i
  · rw [V.conjMatrix_apply k, hX k hk, hX k⁻¹ hk', Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← hX.map_mul hk' hk, inv_mul_cancel, hX.map_one,
      one_smul]

/-- The action of `H` on the matrices over an invariant subspace. -/
noncomputable def matrixAction :
    H →* (Matrix (Fin V.dim) (Fin V.dim) ℂ →ₐ[ℂ] Matrix (Fin V.dim) (Fin V.dim) ℂ) where
  toFun h := V.conjMatrix (Function.surjInv hM.surjective_proj h)
  map_one' := by
    rw [hM.conjMatrix_eq_of_proj_eq V (b := 1)
      (by rw [Function.surjInv_eq hM.surjective_proj, map_one]), map_one]
  map_mul' g h := by
    rw [← map_mul]
    exact hM.conjMatrix_eq_of_proj_eq V (by simp [Function.surjInv_eq hM.surjective_proj])

/-- The action on the matrices is the conjugation by the representation. -/
theorem matrixAction_proj (e : E) (X : Matrix (Fin V.dim) (Fin V.dim) ℂ) :
    hM.matrixAction V (q e) X = V.matrixRep e * X * V.matrixRep e⁻¹ := by
  rw [← V.conjMatrix_apply]
  exact DFunLike.congr_fun
    (hM.conjMatrix_eq_of_proj_eq V (Function.surjInv_eq hM.surjective_proj (q e))) X

include hM in
/-- The corner of an invariant subspace is its matrix algebra. -/
theorem compressHom_bijective : Function.Bijective (compressHom ev V) := by
  have hexp : ∀ a ∈ corner ev V, ∀ x, ev a x =
      ∑ j, inner ℂ (V.vec j) x • ∑ i, V.coeff (ev a) i j • V.vec i := fun a ha x => by
    conv_lhs => rw [← ha.2, mul_apply_eq_comp, V.starProjection_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    refine (V.sum_inner_smul ?_).symm
    rw [← ha.1, mul_apply_eq_comp]
    exact Submodule.starProjection_apply_mem _ _
  refine ⟨fun a b hab => Subtype.ext (hM.injective_ev (ContinuousLinearMap.ext fun x => ?_)),
    fun M => ?_⟩
  · rw [hexp a a.2, hexp b b.2, show V.coeff (ev a) = V.coeff (ev b) from hab]
  · let T : 𝓗 →L[ℂ] 𝓗 := ∑ i, ∑ j, M i j • rankOne ℂ (V.vec i) (V.vec j)
    have hTc : IsCompactOperator T := by
      change T ∈ compactOperator (RingHom.id ℂ) 𝓗 𝓗
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ?_
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (T := ContinuousLinearMap.toSpanSingleton ℂ (V.vec i))).comp_clm (innerSL ℂ (V.vec j))
    obtain ⟨a, ha⟩ := hM.exists_eq T hTc
    have hP : ∀ i, V.1.starProjection (V.vec i) = V.vec i := fun i =>
      Submodule.starProjection_eq_self_iff.2 (V.vec_mem i)
    refine ⟨⟨a, mem_corner.2 ⟨?_, ?_⟩⟩, ?_⟩
    · exact ContinuousLinearMap.ext fun x => by
        simp [ha, T, hP, map_sum]
    · exact ContinuousLinearMap.ext fun x => by
        simp [ha, T, ← Submodule.inner_starProjection_left_eq_right, hP]
    · ext i j
      simp [compressHom_apply, ha, T, inner_sum, inner_smul_right, V.inner_vec]

/-- The isomorphism of the corner with the matrices is equivariant. -/
theorem compressHom_equivariant (h : H) (a : corner ev V) :
    compressHom ev V ((hM.cornerAction V).toFun h a) =
      hM.matrixAction V h (compressHom ev V a) := by
  obtain ⟨e, rfl⟩ := hM.surjective_proj h
  rw [matrixAction_proj]
  change V.coeff (ev (α.toFun (q e) a)) = V.coeff (W e) * V.coeff (ev a) * V.coeff (W e⁻¹)
  rw [hM.conj, V.coeff_mul (W e * ev a) _ fun j => V.2.2 _ _ (V.vec_mem j),
    V.coeff_mul (W e) _ fun j => ?_]
  rw [← a.2.1, mul_apply_eq_comp]
  exact Submodule.starProjection_apply_mem _ _

end IsCompactOperatorModel

end KTheory
