/-
The index of an operator with a cylindrical end changes by the spectral flow of the operators on
the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndJump
import Canon.Lemmas.FurtherProofs.PropertyP.Index.JumpingFunction
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The index and the operator on the slices of an end

An end of a manifold is seen by its functions `f(t) v`, with `t > 0` and a function `v` on the
slices; they are given by a map `b` from pairs `v`, `f` to the functions on the manifold.  Let an
operator `D` be `d/dt + T` on the end.  A bounded operator `K` on the slices gives the operator `B`
on the end which is `K` on each slice.  If `D + B` is Fredholm whenever `T + K` has no kernel, then
its index changes with `K` by the spectral flow of `T + K`.

## Main definitions

* `FurtherProofs.PropertyP.IsEndOperator b b' j T i D`: on the end `D` is `d/dt + T`.
* `FurtherProofs.PropertyP.IsSliceOperator b b' K B`: on the end `B` is `K` on each slice.

## Main results

* `FurtherProofs.PropertyP.exists_isSliceOperator`: symmetric operators on the slices give
  operators on the end.
* `FurtherProofs.PropertyP.index_sub_index_eq_boundedFlow`: the index and the flow.
-/

open Filter Topology InnerProductSpace
open ContinuousLinearMap (IsFredholm adjoint)
open scoped RealInnerProductSpace TensorProduct

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed

variable {X 𝓗 𝓔 𝓕 𝓖 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔] [CompleteSpace 𝓔]
  [NormedAddCommGroup 𝓕] [InnerProductSpace ℝ 𝓕] [CompleteSpace 𝓕]
  [NormedAddCommGroup 𝓖] [InnerProductSpace ℝ 𝓖] [CompleteSpace 𝓖]

/-- The map `b` takes `v` and `f` to a function `f(t) v` with the expected inner products. -/
def IsProductMap (b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖) : Prop :=
  ∀ v w f g, ⟪b v f, b w g⟫ = ⟪v, w⟫ * ⟪f, g⟫

/-- On the end the operator `D` is `d/dt + T`, in the weak sense. -/
def IsEndOperator (b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕) (b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖)
    (j T : X →L[ℝ] 𝓗) (i : 𝓔 →L[ℝ] 𝓕) (D : 𝓔 →L[ℝ] 𝓖) : Prop :=
  ∀ a h u, ⟪b' (j a) (halfLineToLp h), D u⟫ =
    ⟪b (T a) (halfLineToLp h) - b (j a) (halfLineToLp (halfLineDeriv h)), i u⟫

/-- The operator `B` vanishes off the end and is the symmetric operator `K` on each slice. -/
structure IsSliceOperator (b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕) (b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖)
    (K : 𝓗 →L[ℝ] 𝓗) (B : 𝓕 →L[ℝ] 𝓖) : Prop where
  symm : K ∈ symmOps 𝓗
  inner_eq (v : 𝓗) (f : HalfLineL2) (u : 𝓕) : ⟪b' v f, B u⟫ = ⟪b (K v) f, u⟫
  eq_zero (z : 𝓖) (u : 𝓕) : (∀ v f, ⟪b' v f, z⟫ = 0) → ⟪z, B u⟫ = 0

variable {b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕} {b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖}
  {K L : 𝓗 →L[ℝ] 𝓗} {B C : 𝓕 →L[ℝ] 𝓖}

/-- The functions `f(t) v` for a unit vector `v`. -/
def IsProductMap.isometry (h : IsProductMap b) {v : 𝓗} (hv : ‖v‖ = 1) :
    HalfLineL2 →ₗᵢ[ℝ] 𝓕 where
  toLinearMap := b v
  norm_map' f := by
    rw [@norm_eq_sqrt_real_inner _ _ _ (b v f), h, real_inner_self_eq_norm_sq, hv,
      @norm_eq_sqrt_real_inner _ _ _ f]
    simp

namespace IsSliceOperator

omit [CompleteSpace 𝓗] [CompleteSpace 𝓕] [CompleteSpace 𝓖] in
/-- The operator on the end is determined by that on the slices. -/
theorem unique (h : IsSliceOperator b b' K B) (h' : IsSliceOperator b b' K C) : B = C := by
  refine ContinuousLinearMap.ext fun u => sub_eq_zero.1 ?_
  have h1 : ∀ v f, ⟪b' v f, B u - C u⟫ = 0 := fun v f => by
    rw [inner_sub_right, h.inner_eq, h'.inner_eq, sub_self]
  have h2 : ⟪B u - C u, B u - C u⟫ = 0 := by
    rw [inner_sub_right, h.eq_zero _ u h1, h'.eq_zero _ u h1, sub_self]
  exact inner_self_eq_zero.1 h2

omit [CompleteSpace 𝓗] [CompleteSpace 𝓕] [CompleteSpace 𝓖] in
protected theorem add (h : IsSliceOperator b b' K B) (h' : IsSliceOperator b b' L C) :
    IsSliceOperator b b' (K + L) (B + C) where
  symm := add_mem_symmOps h.symm h'.symm
  inner_eq v f u := by
    rw [_root_.add_apply, _root_.add_apply, inner_add_right, h.inner_eq, h'.inner_eq, map_add,
      LinearMap.add_apply, inner_add_left]
  eq_zero z u hz := by
    rw [_root_.add_apply, inner_add_right, h.eq_zero z u hz, h'.eq_zero z u hz, add_zero]

omit [CompleteSpace 𝓗] [CompleteSpace 𝓕] [CompleteSpace 𝓖] in
protected theorem smul (c : ℝ) (h : IsSliceOperator b b' K B) :
    IsSliceOperator b b' (c • K) (c • B) where
  symm := smul_mem_symmOps h.symm c
  inner_eq v f u := by
    rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_right, h.inner_eq, map_smul,
      LinearMap.smul_apply, real_inner_smul_left]
  eq_zero z u hz := by
    rw [_root_.smul_apply, real_inner_smul_right, h.eq_zero z u hz, mul_zero]

omit [CompleteSpace 𝓗] [CompleteSpace 𝓖] in
/-- The projection on a unit vector on each slice. -/
private theorem rankOne (hb : IsProductMap b) (hb' : IsProductMap b') {v : 𝓗} (hv : ‖v‖ = 1) :
    IsSliceOperator b b' (InnerProductSpace.rankOne ℝ v v)
      ((hb'.isometry hv).toContinuousLinearMap ∘L
        adjoint (hb.isometry hv).toContinuousLinearMap) where
  symm := rankOne_mem_symmOps v
  inner_eq w f u := by
    have h1 : ⟪b' w f, b' v (adjoint (hb.isometry hv).toContinuousLinearMap u)⟫ =
        ⟪w, v⟫ * ⟪b v f, u⟫ := by
      rw [hb', ContinuousLinearMap.adjoint_inner_right]
      rfl
    refine h1.trans ?_
    rw [rankOne_apply, map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_comm]
  eq_zero z u hz := by
    rw [real_inner_comm]
    exact hz v _

end IsSliceOperator

omit [CompleteSpace 𝓗] [CompleteSpace 𝓕] in
/-- The products give an isometry of the tensor product. -/
theorem IsProductMap.norm_lift (h : IsProductMap b) (x : 𝓗 ⊗[ℝ] HalfLineL2) :
    ‖TensorProduct.lift b x‖ = ‖x‖ :=
  ((TensorProduct.lift b).isometryOfInner fun x y => by
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [map_add, inner_add_left, inner_add_left, hx, hx']
    | tmul v f =>
      induction y with
      | zero => simp
      | add y y' hy hy' => rw [map_add, inner_add_right, inner_add_right, hy, hy']
      | tmul w g => rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, h,
          TensorProduct.inner_tmul]).norm_map x

omit [CompleteSpace 𝓗] in
/-- **Every symmetric operator on the slices gives an operator on the end.** -/
theorem exists_isSliceOperator (hb : IsProductMap b) (hb' : IsProductMap b') (hK : K ∈ symmOps 𝓗) :
    ∃ B : 𝓕 →L[ℝ] 𝓖, IsSliceOperator b b' K B := by
  set S := (TensorProduct.lift b').range.topologicalClosure
  have hS : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmem : ∀ x, TensorProduct.lift b' x ∈ S := fun x =>
    Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  let e : 𝓗 ⊗[ℝ] HalfLineL2 →ₗ[ℝ] S := (TensorProduct.lift b').codRestrict S hmem
  have he : DenseRange e := Subtype.dense_iff.2 fun z hz => by
    rw [← Set.range_comp]
    exact hz
  let f : 𝓗 ⊗[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕 :=
    TensorProduct.lift b ∘ₗ (TensorProduct.mapL K (.id ℝ HalfLineL2)).toLinearMap
  have hf : ∀ x, ‖f x‖ ≤ ‖TensorProduct.mapL K (.id ℝ HalfLineL2)‖ * ‖e x‖ := fun x => by
    have h1 : ‖e x‖ = ‖x‖ := hb'.norm_lift x
    rw [h1]
    exact (hb.norm_lift _).trans_le (ContinuousLinearMap.le_opNorm _ x)
  set Λ : 𝓖 →L[ℝ] 𝓕 := f.extendOfNorm e ∘L S.orthogonalProjectionOnto
  refine ⟨adjoint Λ, hK, fun v g u => ?_, fun z u hz => ?_⟩
  · rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : S.orthogonalProjectionOnto (b' v g) = e (v ⊗ₜ g) :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e (v ⊗ₜ g))
    have h2 : Λ (b' v g) = b (K v) g := by
      show f.extendOfNorm e (S.orthogonalProjectionOnto (b' v g)) = _
      rw [h1, LinearMap.extendOfNorm_eq he ⟨_, hf⟩]
      rfl
    rw [h2]
  · have h1 : z ∈ Sᗮ := by
      rw [Submodule.orthogonal_closure]
      rintro _ ⟨x, rfl⟩
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, inner_add_left, hx, hy, add_zero]
      | tmul v g => exact hz v g
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h2 : Λ z = 0 := by
      show f.extendOfNorm e (S.orthogonalProjectionOnto z) = 0
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.2 h1, map_zero]
    rw [h2, inner_zero_left]

variable {j T : X →L[ℝ] 𝓗} {D : 𝓔 →L[ℝ] 𝓖} {i : 𝓔 →L[ℝ] 𝓕}

open Classical in
variable (b b' D i) in
/-- The index as a function of the operator on the slices. -/
private def sliceIndex (K : 𝓗 →L[ℝ] 𝓗) : ℤ :=
  if h : ∃ B, IsSliceOperator b b' K B then (D + h.choose ∘L i).toLinearMap.index else 0

omit [CompleteSpace 𝓗] [CompleteSpace 𝓔] [CompleteSpace 𝓕] [CompleteSpace 𝓖] in
private theorem sliceIndex_eq (h : IsSliceOperator b b' K B) :
    sliceIndex b b' D i K = (D + B ∘L i).toLinearMap.index := by
  have h1 : ∃ B, IsSliceOperator b b' K B := ⟨B, h⟩
  rw [sliceIndex, dif_pos h1, h1.choose_spec.unique h]

variable (b b') in
/-- The operators on the slices which are carried to the end. -/
private def sliceTerms : Submodule ℝ (𝓗 →L[ℝ] 𝓗) where
  carrier := {K | ∃ B, IsSliceOperator b b' K B}
  add_mem' := fun ⟨B, hB⟩ ⟨C, hC⟩ => ⟨B + C, hB.add hC⟩
  zero_mem' := ⟨0, zero_mem_symmOps, fun v f u => by simp, fun z u _ => by simp⟩
  smul_mem' := fun c _ ⟨B, hB⟩ => ⟨c • B, hB.smul c⟩

/-- **The index and the spectral flow.**  Let `D` be `d/dt + T` on the end, and let `D + B` be
Fredholm if `B` is an operator `K` on each slice for which `T + K` has no kernel.  Then the index
changes with `K` by the spectral flow. -/
theorem index_sub_index_eq_boundedFlow (hT : CompactResolvent j T) (hb : IsProductMap b)
    (hb' : IsProductMap b') (hD : IsEndOperator b b' j T i D)
    (hfred : ∀ K B, IsSliceOperator b b' K B → Function.Injective (perturbed j T K) →
      IsFredholm (D + B ∘L i))
    (hK : IsSliceOperator b b' K B) (hL : IsSliceOperator b b' L C)
    (hinjK : Function.Injective (perturbed j T K))
    (hinjL : Function.Injective (perturbed j T L)) :
    (D + C ∘L i).toLinearMap.index - (D + B ∘L i).toLinearMap.index = boundedFlow j T K L := by
  rw [← sliceIndex_eq hK, ← sliceIndex_eq hL]
  refine IsJumping.sub_eq_boundedFlow (𝒦 := sliceTerms b b') ⟨hT, ?_,
    exists_isSliceOperator hb hb' fun _ _ => rfl, ?_, ?_, ?_⟩ ⟨B, hK⟩ ⟨C, hL⟩ hinjK hinjL
  · exact fun K ⟨B, hB⟩ => hB.symm
  · exact fun K a μ _ ha _ => ⟨_, IsSliceOperator.rankOne hb hb' ha⟩
  · rintro K L ⟨B, hB⟩ ⟨C, hC⟩ hinj
    have hc : Continuous fun s : ℝ => D + (B + s • C) ∘L i := by fun_prop
    have h0 := FloerAnalysis.eventually_isFredholm_index_eq (hfred K B hB hinj)
    have h1 := (hc.tendsto' 0 (D + B ∘L i) (by simp)).eventually h0
    filter_upwards [h1] with s hs
    rw [sliceIndex_eq (hB.add (hC.smul s)), sliceIndex_eq hB, hs.2]
  · rintro K a μ ⟨B, hB⟩ hinj ha hTa hμ
    have hP := IsSliceOperator.rankOne hb hb' ha
    have hKP := hB.add (hP.smul (-(2 * μ)))
    have h := isFredholm_index_sub_halfLine (hfred K B hB hinj) (hb'.isometry ha)
      (adjoint (hb.isometry ha).toContinuousLinearMap ∘L i) hμ (fun u h => ?_)
      (D' := D + (B + -(2 * μ) • (hb'.isometry ha).toContinuousLinearMap ∘L
        adjoint (hb.isometry ha).toContinuousLinearMap) ∘L i) fun u => ?_
    · rw [sub_eq_add_neg, ← neg_smul, sliceIndex_eq hKP, sliceIndex_eq hB, h.2]
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        _root_.add_apply, inner_add_right]
      have h1 : ⟪b' (j a) (halfLineToLp h), B (i u)⟫ = ⟪b (K (j a)) (halfLineToLp h), i u⟫ :=
        hB.inner_eq _ _ _
      have h2 : μ • j a = T a + K (j a) := hTa.symm
      show ⟪b' (j a) (halfLineToLp h), D u⟫ + ⟪b' (j a) (halfLineToLp h), B (i u)⟫ =
        ⟪b (j a) (halfLineToLp (μ • h - halfLineDeriv h)), i u⟫
      rw [hD, h1, ← inner_add_left, map_sub, map_sub, map_smul, map_smul, ← LinearMap.smul_apply,
        ← map_smul, h2, map_add, LinearMap.add_apply]
      congr 1
      abel
    · have h1 : ∀ x y z : 𝓖, x + (y + -(2 * μ) • z) = x + y - (2 * μ) • z := fun x y z => by module
      exact h1 _ _ _

end FurtherProofs.PropertyP
