/-
Tubes in the thickened annulus around the torus knots that wind once along the core.
-/
import Canon.Lemmas.Homfly.Satellite.TubeExistence

/-!
# Tubes around the torus knots `T(1, n)`

* `Homfly.Annulus.torusLink n f`: the curve `T(1, n)` with a field that is nowhere tangent to it.
* `Homfly.Annulus.exists_embedding_follow`: a tube in the thickened annulus around it that follows
  such a field.
* `Homfly.Annulus.exists_embedding_meridional`: a tube that follows the meridional tangent of the
  torus or its opposite.
-/

noncomputable section

namespace Homfly.Annulus

open Set Function Filter
open Braid.ClosedBraid (cyl)
open scoped ContDiff Topology Manifold

/-- The shadow in the annulus is continuous. -/
theorem continuous_shadow_map : Continuous shadow := by
  rw [show shadow = fun q : EuclideanSpace ℝ (Fin 3) => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I by
    funext q; apply Complex.ext <;> simp [shadow]]
  fun_prop

/-- The curve `T(1, n)` on the torus. -/
def torusCurve (n : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (3 / 2 + Real.sin (n * t) / 4, Real.cos (n * t) / 4) t

/-- The torus curves are smooth. -/
theorem contDiff_torusCurve (n : ℤ) : ContDiff ℝ ∞ (torusCurve n) :=
  Braid.ClosedBraid.contDiff_cyl (by fun_prop) contDiff_id

/-- The torus curves have period `2π`. -/
theorem periodic_torusCurve (n : ℤ) : Periodic (torusCurve n) (2 * Real.pi) := fun t => by
  simp [torusCurve, cyl, mul_add, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]

/-- The torus does not meet the axis. -/
theorem three_halves_add_pos (φ : ℝ) : 0 < 3 / 2 + Real.sin φ / 4 := by
  linarith [Real.neg_one_le_sin φ]

/-- A torus curve takes equal values only at parameters differing by multiples of `2π`. -/
theorem torusCurve_injective (n : ℤ) {s t : ℝ} (h : torusCurve n s = torusCurve n t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  (Braid.ClosedBraid.cyl_eq_cyl (three_halves_add_pos _) (three_halves_add_pos _) h).2

/-- The horizontal part of the velocity at the angle `t` across the radius there. -/
theorem deriv_torusCurve_cross (n : ℤ) (t : ℝ) :
    Real.cos t * deriv (torusCurve n) t 1 - Real.sin t * deriv (torusCurve n) t 0 =
      3 / 2 + Real.sin (n * t) / 4 := by
  have hr : HasDerivAt (fun s => 3 / 2 + Real.sin ((n : ℝ) * s) / 4)
      (Real.cos (n * t) * ((n : ℝ) * 1) / 4) t := by
    simpa using (((hasDerivAt_id t).const_mul (n : ℝ)).sin.div_const 4).const_add (3 / 2)
  have hh : HasDerivAt (fun s => Real.cos ((n : ℝ) * s) / 4)
      (-Real.sin (n * t) * ((n : ℝ) * 1) / 4) t := by
    simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).cos.div_const 4
  have h : HasDerivAt (torusCurve n)
      !₂[Real.cos (n * t) * ((n : ℝ) * 1) / 4 * Real.cos t +
          (3 / 2 + Real.sin (n * t) / 4) * -Real.sin t,
        Real.cos (n * t) * ((n : ℝ) * 1) / 4 * Real.sin t +
          (3 / 2 + Real.sin (n * t) / 4) * Real.cos t,
        -Real.sin (n * t) * ((n : ℝ) * 1) / 4] t := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [torusCurve, cyl]
    exacts [by simpa using hr.fun_mul (Real.hasDerivAt_cos t),
      by simpa using hr.fun_mul (Real.hasDerivAt_sin t), by simpa using hh]
  rw [h.deriv]
  simp
  linear_combination (3 / 2 + Real.sin (n * t) / 4) * Real.sin_sq_add_cos_sq t

/-- The torus curves are regular. -/
theorem deriv_torusCurve_ne_zero (n : ℤ) (t : ℝ) : deriv (torusCurve n) t ≠ 0 := fun h => by
  have := deriv_torusCurve_cross n t
  simp [h] at this
  linarith [three_halves_add_pos (n * t)]

/-- A field without a part across the radius in the horizontal plane, nowhere zero, is nowhere
tangent to `T(1, n)`. -/
theorem ne_smul_deriv_torusCurve (n : ℤ) {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hv : v ≠ 0)
    (h : Real.cos t * v 1 - Real.sin t * v 0 = 0) (c : ℝ) : v ≠ c • deriv (torusCurve n) t := by
  intro e
  have hc : c * (3 / 2 + Real.sin (n * t) / 4) = 0 := by
    rw [← deriv_torusCurve_cross n t, ← h, e]
    simp
    ring
  rcases mul_eq_zero.1 hc with h0 | h0
  · exact hv (by rw [e, h0, zero_smul])
  · linarith [three_halves_add_pos (n * t)]

/-- The curve `T(1, n)` with a field. -/
def torusLink (n : ℤ) (f : ℝ → EuclideanSpace ℝ (Fin 3)) (hf : ContDiff ℝ ∞ f)
    (hfp : Periodic f (2 * Real.pi)) (hft : ∀ t (c : ℝ), f t ≠ c • deriv (torusCurve n) t) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toFun _ := torusCurve n
  contMDiff' _ := (contDiff_torusCurve n).contMDiff
  periodic' _ := periodic_torusCurve n
  injective' := fun i j s t h => ⟨Subsingleton.elim i j, torusCurve_injective n h⟩
  mfderiv_ne_zero' _ t h := deriv_torusCurve_ne_zero n t (by
    rw [mfderiv_eq_fderiv] at h
    rw [← fderiv_apply_one_eq_deriv, h]
    rfl)
  framing _ := f
  contDiff_framing' _ := hf
  periodic_framing' _ := hfp
  not_tangent' _ := hft

/-- Along `T(1, n)` with a field there is an embedding of the thickened annulus into itself that
follows them on the core. -/
theorem exists_embedding_follow (n : ℤ) (f : ℝ → EuclideanSpace ℝ (Fin 3)) (hf : ContDiff ℝ ∞ f)
    (hfp : Periodic f (2 * Real.pi)) (hft : ∀ t (c : ℝ), f t ≠ c • deriv (torusCurve n) t) :
    ∃ E, IsEmbeddingFamily (fun _ => region) region (fun _ : Fin 1 => E) ∧
      ∀ t, E (cyl (3 / 2, 0) t) = torusCurve n t ∧
        ∃ e b : ℝ, 0 < e ∧
          fderiv ℝ E (cyl (3 / 2, 0) t) vertical = e • f t + b • deriv (torusCurve n) t := by
  obtain ⟨G, W, hWo, hWd, hinj, hcore⟩ := exists_coreCharts (torusLink n f hf hfp hft)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := W 0 ∩ G 0 ⁻¹' thickening region
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hWd 0 p hp).1.continuousAt.continuousWithinAt)
      (hWo 0).1 (isOpen_interior.preimage continuous_shadow_map)
  have hCU : range (fun θ => cyl (3 / 2, 0) θ) ⊆ U := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht, h⟩ := Periodic.exists_mem_Ico₀ (f := cyl ((3 / 2 : ℝ), (0 : ℝ)))
        (fun t => by simp [cyl]) Real.two_pi_pos θ
      exact (hWo 0).2 ⟨t, Ico_subset_Icc_self ht, h.symm⟩
    · show G 0 _ ∈ thickening region
      rw [(hcore 0 θ).1]
      show torusCurve n θ ∈ thickening region
      rw [mem_thickening_region_axisDist, torusCurve,
        axisDist_cyl (three_halves_add_pos _).le]
      constructor <;> linarith [Real.neg_one_le_sin ((n : ℝ) * θ), Real.sin_le_one ((n : ℝ) * θ)]
  obtain ⟨δ, hδ, hδU⟩ := isCompact_core.exists_thickening_subset_open hU hCU
  have hεU : ∀ p ∈ thickening region, coreSqueeze (min (δ / 3) 1) p ∈ U := fun p hp =>
    ((Metric.thickening_mono (by linarith [min_le_left (δ / 3) 1]) _).trans hδU)
      (coreSqueeze_mem_thickening (lt_min (by linarith) one_pos) hp)
  have hT := isTubularFamily_comp_coreSqueeze (L := torusLink n f hf hfp hft) (G := G)
    (W := fun _ => U) (ε := min (δ / 3) 1) (lt_min (by linarith) one_pos) (min_le_right _ _)
    (fun _ p hp => hεU p hp)
    (fun i p hp => Subsingleton.elim (0 : Fin 1) i ▸ hWd 0 p hp.1)
    (fun i j p hp q hq e => hinj i j p (Subsingleton.elim (0 : Fin 1) i ▸ hp.1) q
      (Subsingleton.elim (0 : Fin 1) j ▸ hq.1) e)
    hcore
  refine ⟨G 0 ∘ coreSqueeze (min (δ / 3) 1), ⟨fun i => hT.1.contDiffOn 0,
    fun i => hT.1.preservesAt 0, fun i j p hp q hq e => ⟨Subsingleton.elim i j,
      (hT.1.eq_imp 0 0 p hp q hq e).2⟩, fun i p hp => (hεU p hp).2⟩, fun t => ?_⟩
  exact hT.2 0 t

/-- The meridional tangent of the torus along `T(1, n)`. -/
def torusTangent (n : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (n * t) / 4 * Real.cos t, Real.cos (n * t) / 4 * Real.sin t, -Real.sin (n * t) / 4]

/-- It is the derivative in the angle about the core. -/
theorem deriv_cyl_torus (θ φ : ℝ) :
    deriv (fun x => cyl (3 / 2 + Real.sin x / 4, Real.cos x / 4) θ) φ =
      !₂[Real.cos φ / 4 * Real.cos θ, Real.cos φ / 4 * Real.sin θ, -Real.sin φ / 4] := by
  refine (hasDerivAt_of_coord fun i => ?_).deriv
  fin_cases i <;> simp [cyl]
  exacts [(((Real.hasDerivAt_sin φ).div_const 4).const_add (3 / 2)).mul_const _,
    (((Real.hasDerivAt_sin φ).div_const 4).const_add (3 / 2)).mul_const _,
    (Real.hasDerivAt_cos φ).div_const 4]

/-- For every sign of the field there is an embedding along `T(1, n)` that follows a meridional
tangent of the torus. -/
theorem exists_embedding_meridional (n : ℤ) {c : ℝ} (hc : c ≠ 0) :
    ∃ E, IsEmbeddingFamily (fun _ => region) region (fun _ : Fin 1 => E) ∧
      ∀ t, E (cyl (3 / 2, 0) t) = torusCurve n t ∧
        ∃ e b : ℝ, 0 < e ∧ fderiv ℝ E (cyl (3 / 2, 0) t) vertical =
          e • c • torusTangent n t + b • deriv (torusCurve n) t := by
  obtain ⟨E, hE, hcore⟩ := exists_embedding_follow n
    (fun t => c • !₂[Real.cos (n * t) / 4 * Real.cos t, Real.cos (n * t) / 4 * Real.sin t,
      -Real.sin (n * t) / 4])
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun t => by simp [mul_add, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi])
    (fun t c' => ne_smul_deriv_torusCurve n (smul_ne_zero hc fun h => by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp at h0 h1 h2
      rcases h0 with hc | hc
      · exact absurd h2 (fun hs => by nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)])
      · rcases h1 with hs | hs
        · exact absurd h2 (fun h' => by nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)])
        · nlinarith [Real.sin_sq_add_cos_sq t]) (by simp; ring) c')
  refine ⟨E, hE, fun t => ?_⟩
  obtain ⟨h1, e, b, he, h2⟩ := hcore t
  exact ⟨h1, e, b, he, h2⟩

end Homfly.Annulus

end
