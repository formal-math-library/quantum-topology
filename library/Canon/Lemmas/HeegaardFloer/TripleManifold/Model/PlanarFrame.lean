/-
Two fields of the large triangle off its corners, and the polar coordinates.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.PlanarChart
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Orientation
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.PlanarFields

/-!
# Frames of the large triangle

The four-manifold of a Heegaard triple contains the product of the surface and the large triangle
without its corners.  We need two independent fields there that turn around the corners and point to
them or away from them, and a map to the half strip by which vector fields of the handlebodies are
read over the triangle.

## Main definition and results

* `FloerAnalysis.TripleManifold.IsPlanarFrame T η ρ τ`: the fields and the map.
* `FloerAnalysis.TripleManifold.exists_isPlanarFrame`: they exist.
* `FloerAnalysis.TripleManifold.mfderiv_toPlane`: the differential of the map of an end.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The directions at the corners are not zero. -/
theorem cornerSign_ne_zero (i : Fin 3) : cornerSign i ≠ 0 := by
  fin_cases i
  exacts [one_ne_zero, neg_ne_zero.2 one_ne_zero, neg_ne_zero.2 one_ne_zero]

/-- The derivatives of the polar coordinates, in the directions at the corner, are a positive basis
of the plane. -/
theorem im_conj_deriv_polar_pos (i : Fin 3) (r t : ℝ) :
    0 < ((starRingEnd ℂ) (cornerSign i • deriv (fun r => polar i r (Real.tanh t)) r) *
      (cornerSign i • deriv (fun s => polar i r (Real.tanh s)) t)).im := by
  have h1 : deriv (fun s => polar i r (Real.tanh s)) t = _ :=
    ((hasDerivAt_polar_snd i r (Real.tanh t)).scomp t (hasDerivAt_tanh t)).deriv
  have h2 := im_conj_rayVelocity_mul i r (Real.tanh t)
  rw [(hasDerivAt_polar_fst i r (Real.tanh t)).deriv, h1]
  have h3 : (starRingEnd ℂ) (cornerSign i • rayVelocity (Real.tanh t) i) *
      cornerSign i • (1 - Real.tanh t ^ 2) • coordVelocity r i =
      ((cornerSign i) ^ 2 * (1 - Real.tanh t ^ 2)) •
        ((starRingEnd ℂ) (rayVelocity (Real.tanh t) i) * coordVelocity r i) := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h3, Complex.smul_im, h2]
  obtain ⟨h4, h5⟩ := tanh_mem_Ioo t
  exact smul_pos (mul_pos (sq_pos_iff.2 (cornerSign_ne_zero i)) (by nlinarith)) (by linarith)

/-- Two fields `T` and `η` of the large triangle that turn around its corners and point to them or
away from them, and a map `(ρ, τ)` to the half strip, given by the polar coordinates. -/
structure IsPlanarFrame (T η : ℂ → ℂ) (ρ : ℂ → unitInterval) (τ : ℂ → ℝ) : Prop where
  /-- The first field is continuous. -/
  continuousOn_fst : ContinuousOn T offCorners
  /-- The second field is continuous. -/
  continuousOn_snd : ContinuousOn η offCorners
  /-- The parameter of the ray is continuous. -/
  continuousOn_ray : ContinuousOn ρ offCorners
  /-- The time is continuous. -/
  continuousOn_time : ContinuousOn τ offCorners
  /-- The fields are a positive basis. -/
  pos : ∀ t ∈ offCorners, 0 < ((starRingEnd ℂ) (T t) * η t).im
  /-- After the time zero the parameter is an end of the interval. -/
  eq_zero_or : ∀ t ∈ offCorners, 0 < τ t → ρ t = 0 ∨ ρ t = 1
  /-- Near the corners the fields are the velocities of the polar coordinates. -/
  eq_deriv : ∀ (i : Fin 3) (r : unitInterval) (s : ℝ), Real.tanh s ≤ -3 / 4 →
    T (polar i r (Real.tanh s)) = cornerSign i • deriv (fun r => polar i r (Real.tanh s)) r ∧
      η (polar i r (Real.tanh s)) = cornerSign i • deriv (fun s => polar i r (Real.tanh s)) s
  /-- In the end of the first handlebody the map is given by the polar coordinates. -/
  eq_fst : ∀ (r : unitInterval), ∀ s ≤ 0,
    ρ (polar 0 r (Real.tanh s)) = r ∧ τ (polar 0 r (Real.tanh s)) = s
  /-- In the end of the second handlebody the time is reversed. -/
  eq_snd : ∀ (r : unitInterval) (s : ℝ), Real.tanh s ≤ -3 / 4 ∨ r = 1 ∧ s ≤ 0 →
    ρ (polar 1 r (Real.tanh s)) = 0 ∧ τ (polar 1 r (Real.tanh s)) = -s
  /-- In the end of the third handlebody too. -/
  eq_trd : ∀ (r : unitInterval) (s : ℝ), Real.tanh s ≤ -3 / 4 ∨ r = 0 ∧ s ≤ 0 →
    ρ (polar 2 r (Real.tanh s)) = 1 ∧ τ (polar 2 r (Real.tanh s)) = -s

/-- The fields and the map exist. -/
theorem exists_isPlanarFrame : ∃ T η ρ τ, IsPlanarFrame T η ρ τ := by
  obtain ⟨T, η, ρ, m, hT, hη, hρ, hm, hpos, hpol, hρm, h0, h1, h2⟩ := exists_planarFields
  have hoff (i : Fin 3) (r : unitInterval) (s : ℝ) : polar i r (Real.tanh s) ∈ offCorners :=
    toPlane_mem_offCorners i (r, (), s)
  refine ⟨T, η, fun t => projIcc 0 1 zero_le_one (ρ t), fun t => Real.artanh (m t), hT, hη,
    continuous_projIcc.comp_continuousOn hρ, fun t ht => ?_, hpos, fun t ht h => ?_,
    fun i r s => hpol i r r.2 s, fun r s hs => ?_, fun r s hs => ?_, fun r s hs => ?_⟩
  · exact (contDiffAt_artanh (hρm t ht).2.1).continuousAt.comp_continuousWithinAt (hm t ht)
  · have h3 : 0 < m t := not_le.1 fun h' => (Real.artanh_nonpos h').not_gt h
    refine ((hρm t ht).2.2 h3).imp (fun h => ?_) fun h => ?_ <;>
      exact Subtype.ext (by rw [projIcc_of_mem _ (hρm t ht).1]; exact h)
  · obtain ⟨h3, h4⟩ := h0 _ (hoff 0 r s) (by rw [coord_polar]; exact tanh_nonpos_iff.2 hs)
    rw [h3, h4, ray_polar 0 _ (tanh_mem_Ioo s).1, coord_polar, projIcc_val, Real.artanh_tanh]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h3, h4⟩ := h1 _ (hoff 1 r s) (by
      rw [coord_polar]
      refine hs.imp_right fun h => ⟨?_, tanh_nonpos_iff.2 h.2⟩
      exact (coord_polar_add_one 1 r (Real.tanh s)).trans (by simp [h.1]))
    rw [h3, h4, coord_polar, ← Real.tanh_neg, Real.artanh_tanh]
    exact ⟨projIcc_left _, rfl⟩
  · obtain ⟨h3, h4⟩ := h2 _ (hoff 2 r s) (by
      rw [coord_polar]
      refine hs.imp_right fun h => ⟨?_, tanh_nonpos_iff.2 h.2⟩
      exact (coord_polar_add_two 2 r (Real.tanh s)).trans (by simp [h.1]))
    rw [h3, h4, coord_polar, ← Real.tanh_neg, Real.artanh_tanh]
    exact ⟨projIcc_right _, rfl⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The differential of the map of an end to the product of the plane and the surface. -/
theorem mfderiv_toPlane (i : Fin 3) (q : unitInterval × S × ℝ) (x a : ℝ)
    (Z : TangentSpace 𝓘(ℝ, ℂ) q.2.1) :
    mfderiv ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (toPlane i) q
        (x • (1 : TangentSpace (𝓡∂ 1) q.1), Z, a) =
      (x • deriv (fun r => polar i r (Real.tanh q.2.2)) q.1 +
        a • deriv (fun s => polar i q.1 (Real.tanh s)) q.2.2, Z) := by
  have hv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) q.1
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) q.1) :=
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hr : HasMFDerivAt ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ)
      (fun q : unitInterval × S × ℝ => (q.1 : ℝ)) q _ := hv.comp q (hasMFDerivAt_fst q)
  have ht : HasMFDerivAt ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ)
      (fun q : unitInterval × S × ℝ => q.2.2) q _ :=
    (hasMFDerivAt_snd q.2).comp q (hasMFDerivAt_snd q)
  have hp : HasMFDerivAt ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℂ)
      (fun q : unitInterval × S × ℝ => q.2.1) q _ :=
    (hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q)
  have h2 : mfderiv ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (toPlane i) q = _ :=
      (((hasMFDerivAt_timePolar i (q.1, q.2.2)).comp q (hr.prodMk ht)).prodMk hp).mfderiv
  rw [h2]
  refine Prod.ext ?_ rfl
  show fderiv ℝ (timePolar i) (q.1, q.2.2) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
    (Subtype.val : unitInterval → ℝ) q.1 (x • (1 : TangentSpace (𝓡∂ 1) q.1)), a) = _
  rw [map_smul, mfderiv_subtypeVal_Icc_one]
  have hd := ((contDiff_timePolar i).differentiable (by simp) ((q.1 : ℝ), q.2.2)).hasFDerivAt
  have e1 : deriv (fun r => polar i r (Real.tanh q.2.2)) q.1 =
      fderiv ℝ (timePolar i) ((q.1 : ℝ), q.2.2) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun r => (r, q.2.2)) (q.1 : ℝ) hd
      ((hasDerivAt_id' (q.1 : ℝ)).prodMk (hasDerivAt_const (q.1 : ℝ) q.2.2))).deriv
  have e2 : deriv (fun s => polar i q.1 (Real.tanh s)) q.2.2 =
      fderiv ℝ (timePolar i) ((q.1 : ℝ), q.2.2) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s => ((q.1 : ℝ), s)) q.2.2 hd
      ((hasDerivAt_const q.2.2 (q.1 : ℝ)).prodMk (hasDerivAt_id' q.2.2))).deriv
  rw [e1, e2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (show x * 1 = x * 1 + a * 0 by ring) (show a = x * 0 + a * 1 by ring)

end FloerAnalysis.TripleManifold
