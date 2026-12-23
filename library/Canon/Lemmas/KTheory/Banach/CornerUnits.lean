/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperators

/-!
# Matrix units of an invariant corner and the maps they define

The corner of an algebra of compact operators at a finite-dimensional invariant subspace has
matrix units, which the contragredient of the representation of the extension intertwines.
Conversely matrix units with that symmetry in an algebra with an action define an equivariant
map of the matrix algebra with the conjugation action.

## Main results

* `KTheory.IsCompactOperatorModel.exists_corner_units`: the units.
* `KTheory.AlgAction.unitsHom`, `KTheory.AlgAction.isEquivariant_unitsHom`: the map of units.
* `KTheory.IsCompactOperatorModel.matrixAlgAction`: the conjugations as a continuous action.
* `KTheory.AlgAction.IsLimitCone.comap`: a limit cone after a change of group.
-/

open InnerProductSpace Matrix
open scoped Matrix.Norms.Operator

namespace KTheory

/-- The contragredient of a matrix representation. -/
def contragredient {E : Type*} [Group E] {δ : Type*} [Fintype δ] [DecidableEq δ]
    (W : E →* Matrix δ δ ℂ) : E →* Matrix δ δ ℂ where
  toFun e := (W e⁻¹)ᵀ
  map_one' := by simp
  map_mul' a b := by simp [Matrix.transpose_mul]

/-- The values of the contragredient. -/
@[simp]
theorem contragredient_apply {E : Type*} [Group E] {δ : Type*} [Fintype δ] [DecidableEq δ]
    (W : E →* Matrix δ δ ℂ) (e : E) : contragredient W e = (W e⁻¹)ᵀ := rfl

/-- The contragredient of a continuous representation is continuous. -/
theorem continuous_contragredient {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {δ : Type*} [Fintype δ] [DecidableEq δ] {W : E →* Matrix δ δ ℂ} (hW : Continuous W) :
    Continuous (contragredient W) :=
  continuous_matrix fun i j => (hW.comp continuous_inv).matrix_elem j i

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}
  {δ : Type*} [Fintype δ] [DecidableEq δ] (f : Matrix δ δ A)
  (hf : ∀ a b c d, f a b * f c d = if b = c then f a d else 0)

/-- The map of the matrix algebra defined by matrix units. -/
def unitsHom : Matrix δ δ ℂ →ₙₐ[ℂ] A where
  toFun X := ∑ a, ∑ b, X a b • f a b
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]
  map_zero' := by simp
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' X Y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hf, smul_ite, smul_zero,
      Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of the map of matrix units. -/
theorem unitsHom_apply [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (X : Matrix δ δ ℂ) :
    unitsHom f hf X = ∑ a, ∑ b, X a b • f a b := rfl

/-- The value of the map at the unit. -/
theorem unitsHom_one : unitsHom f hf 1 = ∑ a, f a a := by
  simp [unitsHom_apply, Matrix.one_apply, ite_smul]

variable {f} {E : Type*} [Group E] [TopologicalSpace E] {q : E →* G} (hq : Continuous q)
  {W : E →* Matrix δ δ ℂ}

/-- The symmetry of the units in terms of their translates. -/
theorem toFun_units_eq
    (h : Intertwines (α.comap q hq).unitAction (contragredient W) (contragredient W)
      (f.map fun x => (x : Unitization ℂ A))) (e : E) (a b : δ) :
    α.toFun (q e) (f a b) = ∑ i, ∑ j, (W e i a * W e⁻¹ b j) • f i j := by
  have h₁ : ∀ a b, ∑ i, W e⁻¹ i a • α.toFun (q e) (f i b) = ∑ j, W e⁻¹ b j • f a j := fun a b => by
    have h₂ := congrArg (fun x : Unitization ℂ A => x.snd) (congrFun (congrFun (h e) a) b)
    simpa [Matrix.mul_apply, snd_finsetSum, unitAction_apply, comap,
      Unitization.algebraMap_eq_inl] using h₂
  have hW : ∀ i, ∑ k, W e k a * W e⁻¹ i k = if i = a then 1 else 0 := fun i => by
    have := congrFun (congrFun (show W e⁻¹ * W e = 1 by
      rw [← map_mul, inv_mul_cancel, map_one]) i) a
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  calc α.toFun (q e) (f a b)
      = ∑ k, W e k a • ∑ i, W e⁻¹ i k • α.toFun (q e) (f i b) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp [← Finset.sum_smul, hW, ite_smul]
    _ = _ := by simp only [h₁, Finset.smul_sum, smul_smul]

/-- **Units with the symmetry define an equivariant map.** -/
theorem isEquivariant_unitsHom (hsurj : Function.Surjective q) {β : AlgAction G (Matrix δ δ ℂ)}
    (hβ : ∀ e X, β.toFun (q e) X = W e * X * W e⁻¹)
    (h : Intertwines (α.comap q hq).unitAction (contragredient W) (contragredient W)
      (f.map fun x => (x : Unitization ℂ A))) :
    β.IsEquivariant α (unitsHom f hf) := fun g X => by
  obtain ⟨e, rfl⟩ := hsurj g
  have swap : ∀ F : δ → δ → δ → δ → A,
      ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ j, ∑ b, ∑ a, F a b i j := fun F => by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  simp only [unitsHom_apply, map_sum, map_smul, toFun_units_eq hq h, hβ, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
  conv_rhs => rw [swap]
  simp only [mul_assoc, mul_left_comm (X _ _)]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A limit cone stays one for a group that maps continuously to the group. -/
theorem IsLimitCone.comap {ι : Type*} [Preorder ι] {Bs : ι → Type*}
    [∀ i, NonUnitalNormedRing (Bs i)] [∀ i, NormedSpace ℂ (Bs i)] {βs : ∀ i, AlgAction G (Bs i)}
    {t : ∀ {i j}, i ≤ j → Bs i →ₙₐ[ℂ] Bs j} {s : ∀ i, Bs i →ₙₐ[ℂ] A}
    (hL : IsLimitCone Bs α βs t s) :
    IsLimitCone Bs (α.comap q hq) (fun i => (βs i).comap q hq) t s where
  directed := hL.directed
  equivariant_map h e := hL.equivariant_map h (q e)
  equivariant_cone i e := hL.equivariant_cone i (q e)
  continuous_cone := hL.continuous_cone
  map_map := hL.map_map
  cone_map := hL.cone_map
  norm_map_le := hL.norm_map_le
  dense := hL.dense
  exists_norm_map_lt := hL.exists_norm_map_lt

end AlgAction

namespace IsCompactOperatorModel

variable {H E : Type*} [Group H] [TopologicalSpace H] [Group E] [TopologicalSpace E]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {W : E →* (𝓗 →L[ℂ] 𝓗)}
  {α : AlgAction H A} {q : E →* H} {χ : E → ℂ} (hM : IsCompactOperatorModel α q χ W ev)
  (V : FiniteInvariant W)

/-- **The corner of an invariant subspace has matrix units with the symmetry of the
contragredient representation, whose sum is the projection.** -/
theorem exists_corner_units :
    ∃ f : Matrix (Fin V.dim) (Fin V.dim) A,
      (∀ a b c d, f a b * f c d = if b = c then f a d else 0) ∧
      Intertwines (α.comap q hM.continuous_proj).unitAction (contragredient V.matrixRep)
        (contragredient V.matrixRep) (f.map fun x => (x : Unitization ℂ A)) ∧
      ev (∑ a, f a a) = V.1.starProjection := by
  have hc := hM.compressHom_bijective V
  choose u hu using fun a b => hc.2 (Matrix.single a b (1 : ℂ))
  refine ⟨Matrix.of fun a b => (u a b : A), fun a b c d => ?_, fun e => ?_, ?_⟩
  · have h : u a b * u c d = if b = c then u a d else 0 := hc.1 (by
      rw [map_mul, hu, hu, apply_ite (compressHom ev V), hu, map_zero]
      rcases eq_or_ne b c with rfl | hbc
      · simp
      · simp [hbc])
    simp only [Matrix.of_apply, ← NonUnitalSubalgebra.coe_mul, h]
    split_ifs <;> simp
  · have h : ∀ a b, ∑ i, V.matrixRep e⁻¹ i a • (hM.cornerAction V).toFun (q e) (u i b) =
        ∑ j, V.matrixRep e⁻¹ b j • u a j := fun a b => hc.1 (by
      have hVV : V.matrixRep e * V.matrixRep e⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      simp only [map_sum, map_smul, hM.compressHom_equivariant, hu, hM.matrixAction_proj]
      ext k l
      have hka : ∑ i, V.matrixRep e k i * V.matrixRep e⁻¹ i a = if k = a then 1 else 0 := by
        rw [← Matrix.mul_apply, hVV, Matrix.one_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
      calc ∑ i, V.matrixRep e⁻¹ i a * (V.matrixRep e k i * V.matrixRep e⁻¹ b l)
          = (∑ i, V.matrixRep e k i * V.matrixRep e⁻¹ i a) * V.matrixRep e⁻¹ b l := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hka]; simp [eq_comm]
      )
    ext1 a b
    refine Unitization.ext ?_ ?_
    · simp [Matrix.mul_apply, AlgAction.fst_finsetSum, AlgAction.unitAction_apply,
        Unitization.algebraMap_eq_inl]
    · have h' := congrArg (Subtype.val : corner ev V → A) (h a b)
      simpa [Matrix.mul_apply, AlgAction.snd_finsetSum, AlgAction.unitAction_apply, AlgAction.comap,
        Unitization.algebraMap_eq_inl] using h'
  · have hT : IsCompactOperator V.1.starProjection :=
      (isCompactOperator_of_locallyCompactSpace_rng (T := V.1.subtypeL)).comp_clm
        V.1.orthogonalProjectionOnto
    obtain ⟨p, hp⟩ := hM.exists_eq V.1.starProjection hT
    have hPP : V.1.starProjection * V.1.starProjection = V.1.starProjection :=
      (Submodule.isIdempotentElem_starProjection V.1).eq
    have hpm : p ∈ corner ev V := mem_corner.2 ⟨by rw [hp, hPP], by rw [hp, hPP]⟩
    have hsum : (∑ a, u a a) = ⟨p, hpm⟩ := hc.1 (by
      rw [map_sum, compressHom_apply]
      simp only [hu]
      rw [hp, Matrix.sum_single_one]
      ext i j
      simp [Submodule.starProjection_eq_self_iff.2 (V.vec_mem j), V.inner_vec, Matrix.one_apply])
    have := congrArg (fun x : corner ev V => ev (x : A)) hsum
    simpa [hp] using this

variable [IsTopologicalGroup E] [CompactSpace E] [T2Space H]

/-- The conjugations of the matrices at an invariant subspace as a continuous action. -/
noncomputable def matrixAlgAction : AlgAction H (Matrix (Fin V.dim) (Fin V.dim) ℂ) where
  toFun h := (hM.matrixAction V h : _ →ₙₐ[ℂ] _)
  map_one X := by
    show hM.matrixAction V 1 X = X
    rw [map_one]
    rfl
  map_mul g h X := by
    show hM.matrixAction V (g * h) X = hM.matrixAction V g (hM.matrixAction V h X)
    rw [map_mul]
    rfl
  continuous := by
    have hc : ∀ a b, Continuous fun h => hM.matrixAction V h (Matrix.single a b (1 : ℂ)) :=
      fun a b => by
      refine (hM.continuous_proj.isClosedMap.isQuotientMap hM.continuous_proj
        hM.surjective_proj).continuous_iff.2 ?_
      simp only [Function.comp_def, hM.matrixAction_proj]
      have hW : Continuous fun e => V.matrixRep e :=
        (hM.isTwistedExtension_matrixRep V).continuous_rep
      exact (hW.mul continuous_const).mul (hW.comp continuous_inv)
    have heq : ∀ p : H × Matrix (Fin V.dim) (Fin V.dim) ℂ, hM.matrixAction V p.1 p.2 =
        ∑ a, ∑ b, p.2 a b • hM.matrixAction V p.1 (Matrix.single a b 1) := fun p => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single p.2]
      simp [← map_smul, Matrix.smul_single]
    exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_snd.matrix_elem a b).smul ((hc a b).comp continuous_fst)).congr
      fun p => (heq p).symm

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of the action. -/
@[simp]
theorem matrixAlgAction_toFun (h : H) (X : Matrix (Fin V.dim) (Fin V.dim) ℂ) :
    (hM.matrixAlgAction V).toFun h X = hM.matrixAction V h X := rfl

end IsCompactOperatorModel

end KTheory
