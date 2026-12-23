/-
The twist of the proof of the disc embedding theorem is a boundary twist.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.TwistModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Published3.FourManifold.BoundaryTwist

/-!
# The twist in the coordinates of the Whitney model

The Whitney model with the coordinates `((t, u, v), r)` is the product of the plane of the disc,
with the complex coordinate `t - i r`, and its normal plane, with the coordinate `u + i v`.  In
these coordinates the map `DiscEmbedding.twistMap` is a boundary twist.

## Main definitions and results

* `Published3.Links.whitneyCoordinates`: the change of coordinates.
* `Published3.Links.isBoundaryTwist_twistMap`: the map is a boundary twist.
-/

open Function Real Published3.FourManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published3.Links

/-- The complex coordinates of the Whitney model. -/
def whitneyCoordinates : ((ℝ × ℝ × ℝ) × ℝ) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (⟨z.1.1, -z.2⟩, ⟨z.1.2.1, z.1.2.2⟩)
      map_add' := fun z w => Prod.ext (Complex.ext rfl (neg_add _ _)) rfl
      map_smul' := fun a z =>
        Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
      invFun := fun z => ((z.1.re, z.2.re, z.2.im), -z.1.im)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }

/-- The twist of the proof, in the coordinates of the Whitney model. -/
private def modelTwist (j : ℤ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  whitneyCoordinates.symm (DiscEmbedding.twistMap (-j) δ (whitneyCoordinates z))

variable {j : ℤ} {δ : ℝ}

private theorem isLocalDiffeomorphAt_modelTwist (hδ : 0 < δ) (t r : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ (modelTwist j δ)
      ((t, 0, 0), r) := by
  have hs : ContDiff ℝ ∞ (modelTwist j δ) := whitneyCoordinates.symm.contDiff.comp
    ((DiscEmbedding.contDiff_twistMap (-j) δ).comp whitneyCoordinates.contDiff)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => hs.contMDiff y) ?_
  have hi : Injective (fderiv ℝ (modelTwist j δ) ((t, 0, 0), r)) := by
    have h1 := ((DiscEmbedding.contDiff_twistMap (-j) δ).differentiable (by simp)
      (whitneyCoordinates ((t, 0, 0), r))).hasFDerivAt
    have h2 := whitneyCoordinates.symm.hasFDerivAt.comp ((t, 0, 0), r)
      (h1.comp ((t, 0, 0), r) whitneyCoordinates.hasFDerivAt)
    rw [show fderiv ℝ (modelTwist j δ) ((t, 0, 0), r) = _ from h2.fderiv]
    exact whitneyCoordinates.symm.injective.comp
      ((DiscEmbedding.injective_fderiv_twistMap hδ (-j) ⟨t, -r⟩).comp whitneyCoordinates.injective)
  rw [mfderiv_eq_fderiv]
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (modelTwist j δ) ((t, 0, 0), r)).toLinearMap)).1 hi⟩

private theorem modelTwist_eq_iff (hδ : 0 < δ) {z : (ℝ × ℝ × ℝ) × ℝ} (hz : -(δ / 3) < z.2)
    (t u : ℝ) : modelTwist j δ z = ((t, u, 0), 0) ↔ z = ((t, u, 0), 0) := by
  have hp : whitneyCoordinates ((t, u, 0), 0) ∈ HandleCalculus.Wall.sheet := ⟨neg_zero, rfl⟩
  constructor
  · intro h
    have h1 : DiscEmbedding.twistMap (-j) δ (whitneyCoordinates z) =
        whitneyCoordinates ((t, u, 0), 0) := (ContinuousLinearEquiv.symm_apply_eq _).1 h
    have h2 := (DiscEmbedding.twistMap_mem_sheet_iff (j := -j) hδ
      (show (whitneyCoordinates z).1.im ≤ δ / 3 from (neg_lt.1 hz).le)).1 (h1 ▸ hp)
    rw [DiscEmbedding.twistMap_of_mem_sheet hδ h2] at h1
    exact whitneyCoordinates.injective h1
  · rintro rfl
    rw [modelTwist, DiscEmbedding.twistMap_of_mem_sheet hδ hp, whitneyCoordinates.symm_apply_apply]

private theorem exists_angle_modelTwist (hδ : 0 < δ) : ∃ α : ℝ → ℝ, Continuous α ∧
    α (-(1 / 4)) = 0 ∧ α (1 / 4) = 2 * π * j ∧ ∀ t u v r, r ≤ -δ → modelTwist j δ ((t, u, v), r) =
      ((t, cos (α t) * u - sin (α t) * v, sin (α t) * u + cos (α t) * v), r) := by
  refine ⟨DiscEmbedding.twistAngle j, ?_, ?_, ?_, fun t u v r hr => ?_⟩
  · unfold DiscEmbedding.twistAngle
    have := Real.smoothTransition.continuous
    fun_prop
  · rw [DiscEmbedding.twistAngle, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  · rw [DiscEmbedding.twistAngle, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  · have h := DiscEmbedding.twistMap_eq_rotate (j := -j) hδ
      (z := whitneyCoordinates ((t, u, v), r)) (le_neg.1 hr)
    have hα : -DiscEmbedding.twistAngle (-j) t = DiscEmbedding.twistAngle j t := by
      simp only [DiscEmbedding.twistAngle]
      push_cast
      ring
    rw [modelTwist, h]
    change (((t, (((DiscEmbedding.twistPhase (-j) t : Circle) : ℂ) * ⟨u, v⟩).re,
      (((DiscEmbedding.twistPhase (-j) t : Circle) : ℂ) * ⟨u, v⟩).im), - -r) :
        (ℝ × ℝ × ℝ) × ℝ) = _
    simp only [DiscEmbedding.twistPhase, hα, Circle.coe_exp, neg_neg]
    simp [Complex.exp_re, Complex.exp_im]
    ring

/-- Near its edge the disc is turned round the surface through the angle of the twist. -/
private theorem twistMap_edge (k : ℤ) (hδ : 0 < δ) (t : ℝ) {y : ℝ} (hy : y < δ / 3) :
    (DiscEmbedding.twistMap k δ (⟨t, y⟩, ⟨0, 0⟩)).2.im =
      y * Real.sin (DiscEmbedding.twistAngle k t) ∧
    (DiscEmbedding.twistMap k δ (⟨t, y⟩, ⟨0, 0⟩)).1.im =
      y * Real.cos (DiscEmbedding.twistAngle k t) := by
  have hS : Real.smoothTransition (3 * y / δ - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hδ]
      linarith)
  -- unfold the definition of the twist, but not its angle
  first
  | unfold DiscEmbedding.twistMap
    refine ⟨?_, ?_⟩ <;>
      simp only [hS, mul_zero, zero_mul, one_mul, Real.cos_zero, Real.sin_zero] <;>
      ring
    done
  | -- evaluate the coordinates term by term, up to definitional unfolding
    have hadd (a b c d : ℝ) (h : a = c) (h' : b = d) : a + b = c + d := by rw [h, h']
    have hsub (a b c d : ℝ) (h : a = c) (h' : b = d) : a - b = c - d := by rw [h, h']
    have hmul (a b c d : ℝ) (h : a = c) (h' : b = d) : a * b = c * d := by rw [h, h']
    have hdiv (a b c d : ℝ) (h : a = c) (h' : b = d) : a / b = c / d := by rw [h, h']
    have hneg (a c : ℝ) (h : a = c) : -a = -c := by rw [h]
    have hcos (a c : ℝ) (h : a = c) : Real.cos a = Real.cos c := by rw [h]
    have hsin (a c : ℝ) (h : a = c) : Real.sin a = Real.sin c := by rw [h]
    have hθ : DiscEmbedding.twistAngle k t = DiscEmbedding.twistAngle k t := rfl
    have hy' : y = y := rfl
    have h0 : (0 : ℝ) = 0 := rfl
    have h1 : (1 : ℝ) = 1 := rfl
    have h2 : (2 : ℝ) = 2 := rfl
    have hπ : Real.pi = Real.pi := rfl
    unfold DiscEmbedding.twistMap
    refine ⟨?_, ?_⟩ <;>
    ( try dsimp only
      apply Eq.trans
      · repeat' first
          | with_reducible exact hS
          | with_reducible exact hθ
          | with_reducible exact hy'
          | with_reducible exact h0
          | with_reducible exact h1
          | with_reducible exact h2
          | with_reducible exact hπ
          | with_reducible apply hadd
          | with_reducible apply hsub
          | with_reducible apply hmul
          | with_reducible apply hdiv
          | with_reducible apply hneg
          | with_reducible apply hcos
          | with_reducible apply hsin
          | exact hy'
          | exact h0
          | exact hS
          | apply hadd
          | apply hmul
          | apply hneg
          | exact rfl
      · try simp only [mul_zero, zero_mul, zero_div, one_mul, Real.cos_zero, Real.sin_zero]
        try ring )

/-- Near the edge the disc is turned round the surface. -/
private theorem modelTwist_edge (hδ : 0 < δ) (t : ℝ) {r : ℝ} (hr : -(δ / 3) < r) :
    modelTwist j δ ((t, 0, 0), r) = ((t, 0, -(sin (DiscEmbedding.twistAngle (-j) t) * r)),
      cos (DiscEmbedding.twistAngle (-j) t) * r) := by
  obtain ⟨h1, h2⟩ := twistMap_edge (-j) hδ t (neg_lt.1 hr)
  have h0 : (DiscEmbedding.twistMap (-j) δ (⟨t, -r⟩, ⟨0, 0⟩)).1.re = t := rfl
  have h3 := DiscEmbedding.sq_add_normSq_twistMap (-j) δ (⟨t, -r⟩, ⟨0, 0⟩)
  simp only [Complex.normSq_apply, h1, h2] at h3
  have h4 : (DiscEmbedding.twistMap (-j) δ (⟨t, -r⟩, ⟨0, 0⟩)).2.re = 0 :=
    mul_self_eq_zero.1 (by
      linear_combination h3 - r ^ 2 * Real.sin_sq_add_cos_sq (DiscEmbedding.twistAngle (-j) t))
  have hz : whitneyCoordinates ((t, 0, 0), r) = (⟨t, -r⟩, ⟨0, 0⟩) := rfl
  have hw (x : ℂ × ℂ) :
      whitneyCoordinates.symm x = ((x.1.re, x.2.re, x.2.im), -x.1.im) := rfl
  rw [modelTwist, hz, hw, h0, h4, h1, h2,
    show -r * Real.sin (DiscEmbedding.twistAngle (-j) t) =
      -(Real.sin (DiscEmbedding.twistAngle (-j) t) * r) by ring,
    show -(-r * Real.cos (DiscEmbedding.twistAngle (-j) t)) =
      Real.cos (DiscEmbedding.twistAngle (-j) t) * r by ring]

private theorem exists_edge_angle_modelTwist (hδ : 0 < δ) : ∃ β ρ : ℝ → ℝ, Continuous β ∧
    β (-(1 / 4)) = 0 ∧ |β (1 / 4)| = |2 * π * j| ∧ ∀ t, 0 < ρ t ∧
      HasDerivAt (fun r => (modelTwist j δ ((t, 0, 0), r)).1.2.2) (-(ρ t * sin (β t))) 0 ∧
      HasDerivAt (fun r => (modelTwist j δ ((t, 0, 0), r)).2) (ρ t * cos (β t)) 0 := by
  refine ⟨DiscEmbedding.twistAngle (-j), fun _ => 1, ?_, ?_, ?_, fun t => ⟨one_pos, ?_⟩⟩
  · unfold DiscEmbedding.twistAngle
    have := Real.smoothTransition.continuous
    fun_prop
  · rw [DiscEmbedding.twistAngle, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  · rw [DiscEmbedding.twistAngle, Real.smoothTransition.one_of_one_le (by norm_num), mul_one,
      Int.cast_neg, mul_neg, abs_neg]
  · have h : ∀ᶠ r : ℝ in 𝓝 0, -(δ / 3) < r := lt_mem_nhds (by linarith)
    have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (sin (DiscEmbedding.twistAngle (-j) t))
    have h2 := (hasDerivAt_id (0 : ℝ)).const_mul (cos (DiscEmbedding.twistAngle (-j) t))
    refine ⟨(h1.neg.congr_of_eventuallyEq (h.mono fun r hr => ?_)).congr_deriv (by simp),
      (h2.congr_of_eventuallyEq (h.mono fun r hr => ?_)).congr_deriv (by simp)⟩ <;>
    simp [modelTwist_edge hδ t hr]

private theorem injOn_modelTwist :
    Set.InjOn (fun z : ℝ × ℝ => modelTwist j δ ((z.1, 0, 0), z.2)) {z | z.2 ≤ 0} := by
  intro z hz w hw h
  have h1 : DiscEmbedding.twistMap (-j) δ (whitneyCoordinates ((z.1, 0, 0), z.2)) =
      DiscEmbedding.twistMap (-j) δ (whitneyCoordinates ((w.1, 0, 0), w.2)) :=
    whitneyCoordinates.symm.injective h
  have h2 : z.1 = w.1 := congrArg (fun x : ℂ × ℂ => x.1.re) h1
  have h3 := DiscEmbedding.sq_add_normSq_twistMap (-j) δ (whitneyCoordinates ((z.1, 0, 0), z.2))
  rw [h1, DiscEmbedding.sq_add_normSq_twistMap] at h3
  have h4 : w.2 ^ 2 = z.2 ^ 2 := by simpa [whitneyCoordinates, Complex.normSq_apply] using h3
  have h5 := (sq_eq_sq_iff_abs_eq_abs _ _).1 h4
  rw [abs_of_nonpos hw, abs_of_nonpos hz] at h5
  exact Prod.ext h2 (neg_injective h5).symm

/-- The twist with `-j` turns of the proof is a boundary twist with `j` turns. -/
theorem isBoundaryTwist_twistMap (hδ : 0 < δ) : IsBoundaryTwist j (1 / 4) δ fun z =>
    whitneyCoordinates.symm (DiscEmbedding.twistMap (-j) δ (whitneyCoordinates z)) where
  isLocalDiffeomorphAt := isLocalDiffeomorphAt_modelTwist hδ
  injOn := injOn_modelTwist
  eq_self z hz := by
    rw [DiscEmbedding.twistMap_eq_self (show 1 / 4 ≤ |(whitneyCoordinates z).1.re| from hz),
      whitneyCoordinates.symm_apply_apply]
  eventually_eq_iff t := by
    have h : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 ((t, 0, 0), 0), -(δ / 3) < z.2 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (by simpa using hδ)
    filter_upwards [h] with z hz using modelTwist_eq_iff hδ hz
  exists_edge_angle := exists_edge_angle_modelTwist hδ
  exists_angle := exists_angle_modelTwist hδ

end Published3.Links
