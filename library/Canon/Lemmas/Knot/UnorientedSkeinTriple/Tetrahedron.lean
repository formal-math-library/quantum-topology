/-
The tetrahedron, the third of a turn and isotopy inside the unit ball.
-/
import Canon.Knot.TetrahedronPairing
import Canon.Lemmas.Skein.OrientedBall
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The tetrahedron, the third of a turn and the three pairs of opposite edges

## Main results

* `Knot.norm_tetraVertex`, `Knot.inner_tetraVertex_of_ne`: the four vertices lie on the unit
  sphere, with pairwise inner products `-1/3`.
* `Knot.thirdTurn_tetraVertex_one` and its companions: the third of a turn fixes the vertex `0`
  and permutes the others cyclically.
* `Knot.preserves_thirdTurn`, `Skein.IsOrientedBall.comp_thirdTurn`: the third of a turn
  preserves the standard orientation of `ℝ³`.
* `Knot.thirdTurn_eq_rotation`: the third of a turn is the right-handed rotation by the angle
  `2π/3` about the axis that points from the vertex `0` to the centre.
* `Knot.IsBallIsotopic.image_linearIsometryEquiv`: isotopy inside the unit ball is compatible
  with the linear isometries of `ℝ³`.
* `Knot.IsBallIsotopic.false_of_thirdTurn` and its companions: the three pairs of opposite edges
  are pairwise not isotopic inside the unit ball.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### The tetrahedron -/

/-- The vertex `0` of the tetrahedron is `(1, 1, 1)/√3`. -/
theorem tetraVertex_zero : tetraVertex 0 = (√3)⁻¹ • (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) := rfl

/-- The vertex `1` of the tetrahedron is `(1, -1, -1)/√3`. -/
theorem tetraVertex_one : tetraVertex 1 = (√3)⁻¹ • (!₂[1, -1, -1] : EuclideanSpace ℝ (Fin 3)) := rfl

/-- The vertex `2` of the tetrahedron is `(-1, 1, -1)/√3`. -/
theorem tetraVertex_two : tetraVertex 2 = (√3)⁻¹ • (!₂[-1, 1, -1] : EuclideanSpace ℝ (Fin 3)) := rfl

/-- The vertex `3` of the tetrahedron is `(-1, -1, 1)/√3`. -/
theorem tetraVertex_three :
    tetraVertex 3 = (√3)⁻¹ • (!₂[-1, -1, 1] : EuclideanSpace ℝ (Fin 3)) := rfl

/-- The coordinates of the vertices of the tetrahedron have absolute value `1/√3`. -/
theorem tetraVertex_apply_sq (k : Fin 4) (i : Fin 3) :
    tetraVertex k i * tetraVertex k i = 1 / 3 := by
  have h3 : (√3)⁻¹ * (√3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases k <;> fin_cases i <;> simp [tetraVertex] <;> linarith

/-- The vertices of the tetrahedron lie on the unit sphere. -/
theorem norm_tetraVertex (k : Fin 4) : ‖tetraVertex k‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [tetraVertex_apply_sq k 0, tetraVertex_apply_sq k 1, tetraVertex_apply_sq k 2,
    pow_two (tetraVertex k 0), pow_two (tetraVertex k 1), pow_two (tetraVertex k 2)]

/-- The inner product of two different vertices of the tetrahedron is `-1/3`. -/
theorem inner_tetraVertex_of_ne {j k : Fin 4} (h : j ≠ k) :
    inner ℝ (tetraVertex j) (tetraVertex k) = -(1 / 3) := by
  have h3 : (√3)⁻¹ * (√3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | skip
  all_goals
    simp [tetraVertex, inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]
    linarith

/-- The third of a turn in coordinates. -/
theorem thirdTurn_apply (p : EuclideanSpace ℝ (Fin 3)) : thirdTurn p = !₂[p 1, p 2, p 0] := rfl

/-- The inverse of the third of a turn in coordinates. -/
theorem thirdTurn_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    thirdTurn.symm p = !₂[p 2, p 0, p 1] := rfl

/-- Three thirds of a turn are the identity. -/
theorem thirdTurn_thirdTurn_thirdTurn (p : EuclideanSpace ℝ (Fin 3)) :
    thirdTurn (thirdTurn (thirdTurn p)) = p := by
  ext k
  fin_cases k <;> simp [thirdTurn_apply]

/-- The third of a turn fixes the vertex `0`. -/
theorem thirdTurn_tetraVertex_zero : thirdTurn (tetraVertex 0) = tetraVertex 0 := by
  ext k
  fin_cases k <;> simp [thirdTurn_apply, tetraVertex]

/-- The third of a turn takes the vertex `1` to the vertex `3`. -/
theorem thirdTurn_tetraVertex_one : thirdTurn (tetraVertex 1) = tetraVertex 3 := by
  ext k
  fin_cases k <;> simp [thirdTurn_apply, tetraVertex]

/-- The third of a turn takes the vertex `2` to the vertex `1`. -/
theorem thirdTurn_tetraVertex_two : thirdTurn (tetraVertex 2) = tetraVertex 1 := by
  ext k
  fin_cases k <;> simp [thirdTurn_apply, tetraVertex]

/-- The third of a turn takes the vertex `3` to the vertex `2`. -/
theorem thirdTurn_tetraVertex_three : thirdTurn (tetraVertex 3) = tetraVertex 2 := by
  ext k
  fin_cases k <;> simp [thirdTurn_apply, tetraVertex]

/-- The closed unit ball lies in the standard cube. -/
theorem closedBall_subset_standardBall :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ Skein.standardBall := by
  intro p hp k
  have h1 : ‖p‖ ≤ 1 := by simpa using hp
  have h2 : ‖p k‖ ≤ ‖p‖ := PiLp.norm_apply_le p k
  rw [Real.norm_eq_abs] at h2
  linarith

/-- The third of a turn maps the closed unit ball onto itself. -/
theorem image_thirdTurn_closedBall :
    thirdTurn '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = closedBall 0 1 := by
  rw [LinearIsometryEquiv.image_closedBall, map_zero]

/-- The third of a turn maps the standard cube into itself. -/
theorem thirdTurn_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Skein.standardBall) :
    thirdTurn p ∈ Skein.standardBall := by
  intro k
  rw [thirdTurn_apply]
  fin_cases k
  · simpa using hp 1
  · simpa using hp 2
  · simpa using hp 0

/-- The third of a turn has determinant `1`. -/
theorem det_thirdTurn :
    LinearMap.det
      (thirdTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (thirdTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [thirdTurn_apply]
  rw [h]
  simp [Matrix.det_fin_three]

/-- The third of a turn preserves the standard orientation of `ℝ³`. -/
theorem preserves_thirdTurn :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) thirdTurn := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    thirdTurn.toContinuousLinearEquiv
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      thirdTurn.toContinuousLinearEquiv.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_iff_det_pos _ _ (by simp)]
    have : (thirdTurn.toContinuousLinearEquiv.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) =
        (thirdTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := rfl
    rw [this, det_thirdTurn]
    exact one_pos
  rw [hmap] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball turned by the third of a turn is an oriented coordinate ball. -/
theorem _root_.Skein.IsOrientedBall.comp_thirdTurn {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsOrientedBall o φ) : Skein.IsOrientedBall o (φ ∘ thirdTurn) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ thirdTurn :=
    (thirdTurn.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff
  refine ⟨h1.comp hm, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (thirdTurn x) :=
      h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        thirdTurn x := hm.mdifferentiableAt (by simp)
    exact (h2 (thirdTurn x)).comp (preserves_thirdTurn x) hd1 hd2
  · intro p hp q hq hpq
    exact thirdTurn.injective
      (h3 (thirdTurn_mem_standardBall hp) (thirdTurn_mem_standardBall hq) hpq)

/-! ### Isotopy inside the unit ball -/

/-- A set is isotopic to itself inside the unit ball. -/
theorem IsBallIsotopic.refl (S : Set (EuclideanSpace ℝ (Fin 3))) : IsBallIsotopic S S :=
  ⟨Homeomorph.refl _, fun _ _ => rfl, image_id S⟩

/-- A homeomorphism of `ℝ³` that fixes the points of norm at least `1` maps the closed unit ball
into itself. -/
theorem norm_le_one_of_forall_one_le_norm {h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ p, 1 ≤ ‖p‖ → h p = p) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) : ‖h p‖ ≤ 1 := by
  by_contra hlt
  have h1 : h (h p) = h p := hh _ (not_le.1 hlt).le
  have h2 : h p = p := h.injective h1
  rw [h2] at hlt
  exact hlt hp

/-- A set isotopic inside the unit ball to a subset of the closed unit ball lies in the closed
unit ball. -/
theorem IsBallIsotopic.subset_closedBall {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic S T) (hS : S ⊆ closedBall 0 1) : T ⊆ closedBall 0 1 := by
  obtain ⟨f, hf, rfl⟩ := h
  rintro _ ⟨p, hp, rfl⟩
  have := hS hp
  rw [mem_closedBall_zero_iff] at this ⊢
  exact norm_le_one_of_forall_one_le_norm hf this

/-- Isotopy inside the unit ball is carried along by the linear isometries of `ℝ³`. -/
theorem IsBallIsotopic.image_linearIsometryEquiv {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic S T) (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsBallIsotopic (A '' S) (A '' T) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨(A.toHomeomorph.symm.trans f).trans A.toHomeomorph, fun p hp => ?_, ?_⟩
  · show A (f (A.symm p)) = p
    rw [hf _ (by rwa [A.symm.norm_map]), A.apply_symm_apply]
  · show (fun p => A (f (A.symm p))) '' (A '' S) = A '' (f '' S)
    rw [image_image, image_image]
    simp

/-- A point of the unit sphere lies in every set that is isotopic inside the unit ball to a set
containing it. -/
theorem IsBallIsotopic.mem_of_norm_eq_one {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic S T) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hpS : p ∈ S) : p ∈ T := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨p, hpS, hf p hp.ge⟩

/-! ### The three pairs of opposite edges -/

/-- The two edges `v₀v₁` and `v₂v₃` lie in the closed unit ball. -/
theorem tetraEdgePair_subset_closedBall :
    tetraEdgePair ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hc : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := convex_closedBall 0 1
  have hv : ∀ k, tetraVertex k ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun k => by
    rw [mem_closedBall_zero_iff, norm_tetraVertex]
  rintro p (hp | hp)
  · exact hc.segment_subset (hv 0) (hv 1) hp
  · exact hc.segment_subset (hv 2) (hv 3) hp

/-- The four vertices lie on the two edges `v₀v₁` and `v₂v₃`. -/
theorem tetraVertex_mem_tetraEdgePair (k : Fin 4) : tetraVertex k ∈ tetraEdgePair := by
  fin_cases k
  · exact Or.inl (left_mem_segment ℝ _ _)
  · exact Or.inl (right_mem_segment ℝ _ _)
  · exact Or.inr (left_mem_segment ℝ _ _)
  · exact Or.inr (right_mem_segment ℝ _ _)

/-- A linear isometry of `ℝ³` takes segments to segments. -/
theorem image_segment_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (a b : EuclideanSpace ℝ (Fin 3)) :
    A '' segment ℝ a b = segment ℝ (A a) (A b) :=
  image_segment ℝ
    (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toAffineMap a b

/-- The third of a turn takes the edges `v₀v₁`, `v₂v₃` to the edges `v₀v₃`, `v₁v₂`. -/
theorem image_thirdTurn_tetraEdgePair :
    thirdTurn '' tetraEdgePair =
      segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2) := by
  have h' : ∀ a b : EuclideanSpace ℝ (Fin 3), thirdTurn '' segment ℝ a b =
      segment ℝ (thirdTurn a) (thirdTurn b) :=
    image_segment_linearIsometryEquiv thirdTurn
  rw [tetraEdgePair, image_union, h', h', thirdTurn_tetraVertex_zero, thirdTurn_tetraVertex_one,
    thirdTurn_tetraVertex_two, thirdTurn_tetraVertex_three]

/-- Two thirds of a turn take the edges `v₀v₁`, `v₂v₃` to the edges `v₀v₂`, `v₃v₁`. -/
theorem image_thirdTurn_image_thirdTurn_tetraEdgePair :
    thirdTurn '' (thirdTurn '' tetraEdgePair) =
      segment ℝ (tetraVertex 0) (tetraVertex 2) ∪ segment ℝ (tetraVertex 3) (tetraVertex 1) := by
  have h' : ∀ a b : EuclideanSpace ℝ (Fin 3), thirdTurn '' segment ℝ a b =
      segment ℝ (thirdTurn a) (thirdTurn b) :=
    image_segment_linearIsometryEquiv thirdTurn
  rw [image_thirdTurn_tetraEdgePair, image_union, h', h', thirdTurn_tetraVertex_zero,
    thirdTurn_tetraVertex_one, thirdTurn_tetraVertex_two, thirdTurn_tetraVertex_three]

/-- Three thirds of a turn take the edges `v₀v₁`, `v₂v₃` back to themselves. -/
theorem image_thirdTurn_symm_tetraEdgePair :
    thirdTurn.symm '' tetraEdgePair = thirdTurn '' (thirdTurn '' tetraEdgePair) := by
  rw [image_image]
  refine image_congr fun p _ => ?_
  rw [LinearIsometryEquiv.symm_apply_eq, thirdTurn_thirdTurn_thirdTurn]

/-- Every vertex is the image of a vertex under the third of a turn. -/
theorem exists_thirdTurn_tetraVertex (k : Fin 4) :
    ∃ j, thirdTurn (tetraVertex j) = tetraVertex k := by
  fin_cases k
  · exact ⟨0, thirdTurn_tetraVertex_zero⟩
  · exact ⟨2, thirdTurn_tetraVertex_two⟩
  · exact ⟨3, thirdTurn_tetraVertex_three⟩
  · exact ⟨1, thirdTurn_tetraVertex_one⟩

/-- The two edges `v₀v₃` and `v₁v₂` lie in the closed unit ball. -/
theorem image_thirdTurn_subset_closedBall :
    thirdTurn '' tetraEdgePair ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [← image_thirdTurn_closedBall]
  exact image_mono tetraEdgePair_subset_closedBall

/-- The two edges `v₀v₂` and `v₃v₁` lie in the closed unit ball. -/
theorem image_thirdTurn_image_thirdTurn_subset_closedBall :
    thirdTurn '' (thirdTurn '' tetraEdgePair) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [← image_thirdTurn_closedBall]
  exact image_mono image_thirdTurn_subset_closedBall

/-- The four vertices lie on the two edges `v₀v₃` and `v₁v₂`. -/
theorem tetraVertex_mem_image_thirdTurn (k : Fin 4) :
    tetraVertex k ∈ thirdTurn '' tetraEdgePair := by
  obtain ⟨j, hj⟩ := exists_thirdTurn_tetraVertex k
  exact ⟨_, tetraVertex_mem_tetraEdgePair j, hj⟩

/-- The four vertices lie on the two edges `v₀v₂` and `v₃v₁`. -/
theorem tetraVertex_mem_image_thirdTurn_image_thirdTurn (k : Fin 4) :
    tetraVertex k ∈ thirdTurn '' (thirdTurn '' tetraEdgePair) := by
  obtain ⟨j, hj⟩ := exists_thirdTurn_tetraVertex k
  exact ⟨_, tetraVertex_mem_image_thirdTurn j, hj⟩

/-- The four vertices of the tetrahedron are different. -/
theorem tetraVertex_injective : Function.Injective tetraVertex := by
  intro j k hjk
  by_contra hne
  have h1 := inner_tetraVertex_of_ne hne
  rw [hjk, real_inner_self_eq_norm_sq, norm_tetraVertex] at h1
  norm_num at h1

/-- A coordinate that is the same at the two ends of a segment is constant on the segment. -/
theorem apply_eq_of_mem_segment {a b p : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {c : ℝ}
    (ha : a i = c) (hb : b i = c) (hp : p ∈ segment ℝ a b) : p i = c := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb]
  rw [← add_mul, hst, one_mul]

/-- **Different pairings are not isotopic.**  Let `a`, `b` be points of the unit sphere and `i` a
coordinate in which they differ.  If a set `S` contains the segment from `a` to `b` and every
point of a set `S'` has the `i`-th coordinate of `a` or of `b`, then no image of `S` under a
homeomorphism fixing the points of norm at least `1` is such an image of `S'`: the arc from `a`
to `b` is connected, and `S'` falls into two closed pieces, one through `a` and one through
`b`. -/
theorem image_ne_image_of_apply {f f' : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ p, 1 ≤ ‖p‖ → f p = p)
    (hf' : ∀ p, 1 ≤ ‖p‖ → f' p = p) {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {S S' : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : segment ℝ a b ⊆ S) (i : Fin 3) (hS' : ∀ p ∈ S', p i = a i ∨ p i = b i)
    (hab : a i ≠ b i) : f '' S ≠ f' '' S' := by
  intro heq
  have hconn : IsPreconnected (f '' segment ℝ a b) :=
    (convex_segment a b).isPreconnected.image f f.continuous.continuousOn
  have hsub : f '' segment ℝ a b ⊆ f' '' {p | p i = a i} ∪ f' '' {p | p i = b i} := by
    rintro _ ⟨p, hp, rfl⟩
    have hmem : f p ∈ f' '' S' := heq ▸ mem_image_of_mem f (hS hp)
    obtain ⟨q, hq, hqp⟩ := hmem
    rcases hS' q hq with h | h
    · exact Or.inl ⟨q, h, hqp⟩
    · exact Or.inr ⟨q, h, hqp⟩
  have hcl : ∀ c : ℝ, IsClosed (f' '' {p : EuclideanSpace ℝ (Fin 3) | p i = c}) := fun c =>
    (f'.isClosed_image).2 (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨x, -, ⟨q, hq, rfl⟩, ⟨q', hq', hqq⟩⟩ := isPreconnected_closed_iff.1 hconn _ _ (hcl _)
    (hcl _) hsub ⟨a, ⟨a, left_mem_segment ℝ a b, hf a ha.ge⟩, ⟨a, rfl, hf' a ha.ge⟩⟩
    ⟨b, ⟨b, right_mem_segment ℝ a b, hf b hb.ge⟩, ⟨b, rfl, hf' b hb.ge⟩⟩
  obtain rfl := f'.injective hqq
  exact hab (hq.symm.trans hq')

/-- The image under the inverse third of a turn of the image under the third of a turn. -/
theorem image_thirdTurn_symm_image_thirdTurn (S : Set (EuclideanSpace ℝ (Fin 3))) :
    thirdTurn.symm '' (thirdTurn '' S) = S := by
  rw [image_image]
  simp

/-- The image under the third of a turn of the image under the inverse third of a turn. -/
theorem image_thirdTurn_image_thirdTurn_symm (S : Set (EuclideanSpace ℝ (Fin 3))) :
    thirdTurn '' (thirdTurn.symm '' S) = S := by
  rw [image_image]
  simp

/-- No set is isotopic inside the unit ball both to the edges `v₀v₁`, `v₂v₃` and to the edges
`v₀v₃`, `v₁v₂`. -/
theorem IsBallIsotopic.false_of_thirdTurn {T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic tetraEdgePair T)
    (h' : IsBallIsotopic (thirdTurn '' tetraEdgePair) T) : False := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', he⟩ := h'
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  refine image_ne_image_of_apply hf hf' (norm_tetraVertex 0) (norm_tetraVertex 1)
    (S := tetraEdgePair) (S' := thirdTurn '' tetraEdgePair) subset_union_left 2 ?_ ?_ he.symm
  · rw [image_thirdTurn_tetraEdgePair]
    rintro p (hp | hp)
    · exact Or.inl (apply_eq_of_mem_segment rfl (by simp [tetraVertex]) hp)
    · exact Or.inr (apply_eq_of_mem_segment rfl (by simp [tetraVertex]) hp)
  · simp only [tetraVertex, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply]
    simp
    linarith

/-- No set is isotopic inside the unit ball both to the edges `v₀v₃`, `v₁v₂` and to the edges
`v₀v₂`, `v₃v₁`. -/
theorem IsBallIsotopic.false_of_thirdTurn_thirdTurn {T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic (thirdTurn '' tetraEdgePair) T)
    (h' : IsBallIsotopic (thirdTurn '' (thirdTurn '' tetraEdgePair)) T) : False := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', he⟩ := h'
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  refine image_ne_image_of_apply hf hf' (norm_tetraVertex 0) (norm_tetraVertex 3)
    (S := thirdTurn '' tetraEdgePair) (S' := thirdTurn '' (thirdTurn '' tetraEdgePair)) ?_ 1 ?_ ?_
    he.symm
  · rw [image_thirdTurn_tetraEdgePair]
    exact subset_union_left
  · rw [image_thirdTurn_image_thirdTurn_tetraEdgePair]
    rintro p (hp | hp)
    · exact Or.inl (apply_eq_of_mem_segment rfl (by simp [tetraVertex]) hp)
    · exact Or.inr (apply_eq_of_mem_segment rfl (by simp [tetraVertex]) hp)
  · simp only [tetraVertex, Matrix.cons_val_zero, PiLp.smul_apply]
    simp
    linarith

/-- No set is isotopic inside the unit ball both to the edges `v₀v₂`, `v₃v₁` and to the edges
`v₀v₁`, `v₂v₃`. -/
theorem IsBallIsotopic.false_of_thirdTurn_thirdTurn_thirdTurn {T : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsBallIsotopic (thirdTurn '' (thirdTurn '' tetraEdgePair)) T)
    (h' : IsBallIsotopic tetraEdgePair T) : False := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨f', hf', he⟩ := h'
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  refine image_ne_image_of_apply hf hf' (norm_tetraVertex 0) (norm_tetraVertex 2)
    (S := thirdTurn '' (thirdTurn '' tetraEdgePair)) (S' := tetraEdgePair) ?_ 0 ?_ ?_ he.symm
  · rw [image_thirdTurn_image_thirdTurn_tetraEdgePair]
    exact subset_union_left
  · rintro p (hp | hp)
    · exact Or.inl (apply_eq_of_mem_segment rfl (by simp [tetraVertex]) hp)
    · exact Or.inr (apply_eq_of_mem_segment rfl (by simp [tetraVertex]) hp)
  · simp only [tetraVertex, Matrix.cons_val_zero, PiLp.smul_apply]
    simp
    linarith

/-! ### The third of a turn is right-handed -/

/-- **The third of a turn is right-handed for the axis from the vertex to the centre.**  It is
the rotation by the angle `θ = 2π/3` about the unit vector `u = -v₀`, which points from the
vertex `0` to the centre of the ball, by the right-hand rule: in the form of Rodrigues, it takes
`p` to `cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u`, with the cross product of `ℝ³`. -/
theorem thirdTurn_eq_rotation (p : EuclideanSpace ℝ (Fin 3)) :
    thirdTurn p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex 0)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex 0) p) • -tetraVertex 0 := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hne : √3 ≠ 0 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hc, hs, thirdTurn_apply]
  ext k
  fin_cases k
  · simp [tetraVertex, crossProduct, inner, Fin.sum_univ_three]
    field_simp
    linear_combination (p 0 + p 1 + p 2) * h3
  · simp [tetraVertex, crossProduct, inner, Fin.sum_univ_three]
    field_simp
    linear_combination (p 0 + p 1 + p 2) * h3
  · simp [tetraVertex, crossProduct, inner, Fin.sum_univ_three]
    field_simp
    linear_combination (p 0 + p 1 + p 2) * h3

end Knot
