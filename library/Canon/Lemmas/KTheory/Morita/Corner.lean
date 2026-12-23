/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.Bimodule
import Canon.Lemmas.KTheory.Morita.Multipliers
import Canon.Lemmas.KTheory.UnitaryLimit
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.CornerLimit
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# The corner between two stabilisations

Let one bundle of algebras be the tensor product of the bundle `σ` and of the bundle `τ` with the
compact operators of a Hilbert space.  A projection of rank one gives a projection for each of the
two tensor products.  The sections between these two projections form a bimodule for the sections of
`σ` and of `τ`.

## Main definitions

* `KTheory.CompactOperatorBundle.matrixUnit`: the sections of rank one over a point.
* `KTheory.CompactOperatorBundle.Pairing.linking`: this bimodule.
-/

open InnerProductSpace

noncomputable section

/-- Each element of a `C^*`-algebra is approximated by its multiples. -/
theorem CStarAlgebra.exists_norm_mul_sub_lt {A : Type*} [NonUnitalCStarAlgebra A] (c : A) {ε : ℝ}
    (hε : 0 < ε) : ∃ u : A, ‖c * u - c‖ < ε := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  obtain ⟨u, hu⟩ := (((CStarAlgebra.increasingApproximateUnit A).tendsto_mul_left c).eventually
    (Metric.ball_mem_nhds c hε)).exists
  exact ⟨u, by simpa [dist_eq_norm] using hu⟩

namespace KTheory.CompactOperatorBundle

section Point

variable {G Y V Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [Subsingleton Y] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [Nontrivial V] [TopologicalSpace Q] [MulAction G Q]
  (κ : CompactOperatorBundle G Y V Q) (q : Q)

/-- The section over a point whose value at the frame `q` has rank one. -/
def matrixUnit (v w : V) : κ.Sections :=
  (κ.exists_frameEval_eq q (isCompactOperator_rankOne_apply v w)).choose

/-- The value at the frame. -/
@[simp]
theorem matrixUnit_apply (v w : V) : κ.matrixUnit q v w q = rankOne ℂ v w :=
  (κ.exists_frameEval_eq q (isCompactOperator_rankOne_apply v w)).choose_spec

/-- The products of such sections. -/
theorem matrixUnit_mul (v w v' w' : V) :
    κ.matrixUnit q v w * κ.matrixUnit q v' w' = inner ℂ w v' • κ.matrixUnit q v w' :=
  κ.injective_frameEval q <| by
    simp only [frameEval_apply, Sections.mul_apply, Sections.smul_apply, matrixUnit_apply]
    exact rankOne_comp_rankOne v w v' w'

/-- The adjoint of such a section. -/
theorem star_matrixUnit (v w : V) : star (κ.matrixUnit q v w) = κ.matrixUnit q w v :=
  κ.injective_frameEval q <| by
    change star (κ.matrixUnit q v w q) = κ.matrixUnit q w v q
    rw [matrixUnit_apply, matrixUnit_apply, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

/-- The group moves the vectors of such a section. -/
theorem sectionsTranslate_matrixUnit {π : G →* unitary (V →L[ℂ] V)}
    (hq : ∀ g, g • q = κ.act q (π g)) (g : G) (v w : V) :
    κ.sectionsTranslate g (κ.matrixUnit q v w) =
      κ.matrixUnit q ((π g : V →L[ℂ] V) v) ((π g : V →L[ℂ] V) w) :=
  κ.injective_frameEval q <| by
    rw [frameEval_apply, frameEval_apply, sectionsTranslate_apply, hq,
      (κ.matrixUnit q v w).isSection.2.2.1, matrixUnit_apply, matrixUnit_apply, map_inv,
      ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    ext x
    simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Such a section depends continuously on the second vector. -/
theorem continuous_matrixUnit (v : V) : Continuous (κ.matrixUnit q v) := by
  have h : Isometry (κ.frameEval q) :=
    AddMonoidHomClass.isometry_of_norm (κ.frameEval q) fun f => κ.norm_frameEval q f
  exact h.isUniformInducing.isInducing.continuous_iff.2
    ((rankOne ℂ v).continuous.congr fun w => (κ.matrixUnit_apply q v w).symm)

end Point

namespace Pairing

variable {G X Y H₁ H₂ H V P₁ P₂ P Q : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {κ : CompactOperatorBundle G Y V Q} {ρ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X × Y) X} (μ : Pairing σ κ ρ f) (ν : Pairing τ κ ρ f)
  (hf : IsHomeomorph f.1) (q : Q) {v : V}

/-- The adjoint of a slice. -/
theorem star_sliceSection (c : ρ.Sections) :
    star (μ.sliceSection hf q v v c) = μ.sliceSection hf q v v (star c) :=
  Sections.ext fun p => by
    change star (μ.slice v v (c (μ.frame p q))) = μ.slice v v (star (c (μ.frame p q)))
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, μ.inner_slice, μ.inner_slice, inner_conj_symm,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Slices do not increase the norm. -/
theorem norm_sliceSection_le (hv : ‖v‖ = 1) (c : ρ.Sections) :
    ‖μ.sliceSection hf q v v c‖ ≤ ‖c‖ :=
  (Sections.norm_le (norm_nonneg c)).2 fun p => by
    have h : ‖μ.insertion v‖ ≤ 1 := hv ▸ LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (c.norm_apply_le _)

/-- The norm of a tensor product of sections. -/
theorem norm_tensorSection_le (a : σ.Sections) (b : κ.Sections) :
    ‖μ.tensorSection hf a b‖ ≤ ‖a‖ * ‖b‖ :=
  μ.norm_le_of_frame hf (by positivity) fun p q => by
    rw [tensorSection_frame]
    exact (norm_mul_le _ _).trans (mul_le_mul ((μ.norm_left_le _).trans (a.norm_apply_le p))
      ((μ.norm_right_le _).trans (b.norm_apply_le q)) (norm_nonneg _) (norm_nonneg _))

/-- The slice of a positive section is positive. -/
theorem sliceSection_mul_star_nonneg (c : ρ.Sections) :
    0 ≤ μ.sliceSection hf q v v (c * star c) := fun p => by
  change 0 ≤ μ.slice v v (c (μ.frame p q) * star (c (μ.frame p q)))
  have h : μ.slice v v (c (μ.frame p q) * star (c (μ.frame p q))) =
      (ContinuousLinearMap.adjoint (μ.insertion v) ∘L c (μ.frame p q)) ∘L
        ContinuousLinearMap.adjoint
          (ContinuousLinearMap.adjoint (μ.insertion v) ∘L c (μ.frame p q)) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rfl
  rw [h, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint _

/-- Multiplications from the left for one pairing and from the right for another commute. -/
theorem mulLeft_mulRight (b b' : κ.Sections) (c : ρ.Sections) :
    μ.mulLeft hf b (ν.mulRight hf b' c) = ν.mulRight hf b' (μ.mulLeft hf b c) :=
  Sections.ext fun r => by
    obtain ⟨M, hM⟩ := μ.exists_mulLeft_apply hf b r
    obtain ⟨N, hN⟩ := ν.exists_mulLeft_apply hf (star b') r
    have h : ∀ c, ν.mulRight hf b' c r = c r * star N := fun c => by
      change star (ν.mulLeft hf (star b') (star c) r) = _
      rw [hN, star_mul]
      exact congrArg (· * _) (star_star (c r))
    rw [hM, h, h, hM, mul_assoc]

variable [Subsingleton Y]

/-- A section between two projections of rank one is a slice. -/
theorem tensorSection_sliceSection (c : ρ.Sections) :
    μ.tensorSection hf (μ.sliceSection hf q v v c) (κ.matrixUnit q v v) =
      μ.mulLeft hf (κ.matrixUnit q v v) (μ.mulRight hf (κ.matrixUnit q v v) c) :=
  μ.eq_of_frame_eq hf.surjective q fun p => by
    rw [tensorSection_frame, mulLeft_frame, mulRight_frame, sliceSection_apply, matrixUnit_apply,
      ← mul_assoc, μ.right_rankOne_mul_mul]

/-- Slices of multiples. -/
theorem sliceSection_tensorSection_mul (hv : ‖v‖ = 1) (a : σ.Sections) (c : ρ.Sections) :
    μ.sliceSection hf q v v (μ.tensorSection hf a (κ.matrixUnit q v v) * c) =
      a * μ.sliceSection hf q v v c :=
  Sections.ext fun p => by
    have h := μ.slice_left v v (star (a p)) 1 (μ.right (rankOne ℂ v v) * c (μ.frame p q))
    have h' := μ.slice_right v v (rankOne ℂ v v) 1 (c (μ.frame p q))
    rw [map_one, mul_one] at h h'
    rw [sliceSection_apply, Sections.mul_apply, tensorSection_frame, matrixUnit_apply, mul_assoc]
    rw [star_star, mul_one, h', ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
      rankOne_apply, inner_self_eq_norm_sq_to_K, hv] at h
    simpa using h

/-- The slice of a tensor product. -/
theorem sliceSection_tensorSection (hv : ‖v‖ = 1) (a : σ.Sections) :
    μ.sliceSection hf q v v (μ.tensorSection hf a (κ.matrixUnit q v v)) = a :=
  Sections.ext fun p => by
    rw [sliceSection_apply, tensorSection_frame, matrixUnit_apply, μ.slice_left_mul_right,
      rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp

variable (v) in
/-- The **bimodule between two stabilisations**: the sections of the common stabilisation between
the projection of rank one for the first pairing and that for the second. -/
def linking : Submodule ℂ ρ.Sections where
  carrier := {c | μ.mulLeft hf (κ.matrixUnit q v v) c = c ∧
    ν.mulLeft hf (κ.matrixUnit q v v) (star c) = star c}
  add_mem' h h' := ⟨by rw [map_add, h.1, h'.1], by rw [star_add, map_add, h.2, h'.2]⟩
  zero_mem' := ⟨map_zero _, by rw [star_zero, map_zero]⟩
  smul_mem' z c h := ⟨by rw [map_smul, h.1], by rw [star_smul, map_smul, h.2]⟩

variable {μ ν hf q}

/-- The adjoints form the bimodule with the two sides exchanged. -/
theorem star_mem_linking {c : ρ.Sections} (h : c ∈ μ.linking ν hf q v) :
    star c ∈ ν.linking μ hf q v :=
  ⟨h.2, by rw [star_star, h.1]⟩

/-- The bimodule is closed. -/
theorem isClosed_linking : IsClosed (μ.linking ν hf q v : Set ρ.Sections) :=
  (isClosed_eq (μ.mulLeft hf _).continuous continuous_id).inter
    (isClosed_eq ((ν.mulLeft hf _).continuous.comp continuous_star) continuous_star)

variable (μ ν hf q) in
/-- The slices of sections, as a linear map. -/
def sliceMap (v : V) : ρ.Sections →ₗ[ℂ] σ.Sections where
  toFun := μ.sliceSection hf q v v
  map_add' c c' := Sections.ext fun p => by simp [slice]
  map_smul' z c := Sections.ext fun p => by simp [slice]

/-- A projection of rank one on the right does not change a slice. -/
theorem sliceSection_mulRight (hv : ‖v‖ = 1) (c : ρ.Sections) :
    μ.sliceSection hf q v v (μ.mulRight hf (κ.matrixUnit q v v) c) = μ.sliceSection hf q v v c :=
  Sections.ext fun p => by
    have h := μ.slice_right v v 1 (rankOne ℂ v v) (c (μ.frame p q))
    rw [map_one, one_mul, star_one, rankOne_apply, inner_self_eq_norm_sq_to_K, hv] at h
    rw [sliceSection_apply, mulRight_frame, matrixUnit_apply, sliceSection_apply]
    simpa using h

/-- Sections of the left corner give elements of the bimodule. -/
theorem mulRight_mem_linking (hv : ‖v‖ = 1) (w : V) {c : ρ.Sections}
    (hc : μ.mulLeft hf (κ.matrixUnit q v v) c = c) :
    ν.mulRight hf (κ.matrixUnit q w v) c ∈ μ.linking ν hf q v := by
  refine ⟨by rw [mulLeft_mulRight, hc], ?_⟩
  rw [star_mulRight, mulLeft_mulLeft, star_matrixUnit, matrixUnit_mul, inner_self_eq_norm_sq_to_K,
    hv]
  simp

/-- **The inner products of the bimodule are dense.** -/
theorem exists_norm_sum_slice_sub_lt [IsTopologicalGroup G] [CompactSpace G] (hv : ‖v‖ = 1)
    (a : σ.Sections) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (x y : Fin n → μ.linking ν hf q v),
      ‖∑ k, μ.sliceMap hf q v (x k * star (y k : ρ.Sections)) - a‖ < ε := by
  have hee : κ.matrixUnit q v v * κ.matrixUnit q v v = κ.matrixUnit q v v := by
    simp [matrixUnit_mul, inner_self_eq_norm_sq_to_K, hv]
  set c := μ.tensorSection hf a (κ.matrixUnit q v v) with hc
  have hec : μ.mulLeft hf (κ.matrixUnit q v v) c = c := by rw [hc, mulLeft_tensorSection, hee]
  obtain ⟨u, hu⟩ := CStarAlgebra.exists_norm_mul_sub_lt c (half_pos hε)
  obtain ⟨W, b, hb, hbu⟩ := ν.exists_mem_corner_norm_sub_lt hf
    (π := (1 : G →* unitary (V →L[ℂ] V))) (fun _ => continuous_const) q u
    (ε := ε / 2 / (‖c‖ + 1)) (by positivity)
  refine ⟨W.dim, fun k => ⟨_, mulRight_mem_linking hv (W.vec k) hec⟩, fun k =>
    ⟨ν.mulRight hf (κ.matrixUnit q (W.vec k) v) (μ.mulLeft hf (κ.matrixUnit q v v) (star b)),
      mulRight_mem_linking hv _ (by rw [mulLeft_mulLeft, hee])⟩, ?_⟩
  have hk : ∀ k, ν.mulRight hf (κ.matrixUnit q (W.vec k) v) c *
      star (ν.mulRight hf (κ.matrixUnit q (W.vec k) v)
        (μ.mulLeft hf (κ.matrixUnit q v v) (star b))) =
      μ.mulRight hf (κ.matrixUnit q v v)
        (c * ν.mulLeft hf (κ.matrixUnit q (W.vec k) (W.vec k)) b) := fun k => by
    rw [star_mulRight, star_mulLeft, star_star, star_matrixUnit, star_matrixUnit, mulRight_mul_eq,
      mulLeft_mulLeft, matrixUnit_mul, inner_self_eq_norm_sq_to_K, hv, mulLeft_mulRight,
      mulRight_mul]
    simp
  have hsum : ∑ k, ν.mulLeft hf (κ.matrixUnit q (W.vec k) (W.vec k)) b = b :=
    ν.eq_of_frame_eq hf.surjective q fun p => by
      rw [← frameEval_apply, map_sum]
      simp only [frameEval_apply, mulLeft_frame, matrixUnit_apply]
      rw [← Finset.sum_mul, ← map_sum]
      refine (congrArg (fun T => ν.right T * b (ν.frame p q)) ?_).trans (ν.mem_corner.1 hb p).1
      exact ContinuousLinearMap.ext fun x => by simp [W.starProjection_apply]
  have hs : ∑ k, μ.sliceMap hf q v (ν.mulRight hf (κ.matrixUnit q (W.vec k) v) c *
      star (ν.mulRight hf (κ.matrixUnit q (W.vec k) v)
        (μ.mulLeft hf (κ.matrixUnit q v v) (star b)))) = μ.sliceMap hf q v (c * b) := by
    conv_rhs => rw [← hsum, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hk]
      exact sliceSection_mulRight hv _
  have ha : μ.sliceMap hf q v c = a := μ.sliceSection_tensorSection hf q hv a
  rw [hs, ← ha, ← map_sub]
  refine (μ.norm_sliceSection_le hf q hv _).trans_lt ?_
  calc ‖c * b - c‖ = ‖c * (b - u) + (c * u - c)‖ := by rw [mul_sub, sub_add_sub_cancel]
    _ ≤ ‖c‖ * ‖b - u‖ + ‖c * u - c‖ := (norm_add_le _ _).trans
        (add_le_add_left (norm_mul_le _ _) _)
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt ?_ hu
    _ = ε := add_halves ε
  calc ‖c‖ * ‖b - u‖ ≤ (‖c‖ + 1) * (ε / 2 / (‖c‖ + 1)) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) hbu.le (norm_nonneg _) (by positivity)
    _ = ε / 2 := mul_div_cancel₀ _ (by positivity)

end Pairing

end KTheory.CompactOperatorBundle
