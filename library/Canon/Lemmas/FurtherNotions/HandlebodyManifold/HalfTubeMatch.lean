/-
Two half tubes round the same band agree near their cores up to reflections and isotopies.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubeBand
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Uniqueness of a half tube

Two half tubes with the same band need not have the same core, so they are compared along the inner
circle of the band.  After a reflection the change of coordinates between them is near this circle
the end of an isotopy with support near the band.  Isotopies inside the two half tubes carry the
cores to the inner circle and back.

## Main definitions

* `FurtherNotions.RelativeHandlebody.HalfTube.reflect`: the reflections of the model half tube.

## Main results

* `FurtherNotions.RelativeHandlebody.HalfTube.exists_diffeomorph`: two half tubes with the same band
  agree near their cores after a reflection and a diffeomorphism with support near the band.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.HalfTube

/-! ### Reflections -/

/-- The reflections of the model half tube that keep its band. -/
def reflect (κ e τ : ℤˣ) (p : Circle × EuclideanHalfSpace 3) : Circle × EuclideanHalfSpace 3 :=
  (p.1 ^ (κ : ℤ), ⟨!₂[p.2.1 0, ((e : ℤ) : ℝ) * p.2.1 1, ((τ : ℤ) : ℝ) * p.2.1 2], p.2.2⟩)

/-- The square of a sign is `1`. -/
theorem cast_units_mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self e

/-- The reflections are their own inverses. -/
theorem reflect_reflect (κ e τ : ℤˣ) (p : Circle × EuclideanHalfSpace 3) :
    reflect κ e τ (reflect κ e τ p) = p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (p.1 ^ (κ : ℤ)) ^ (κ : ℤ) = p.1
    rw [← zpow_mul, Int.units_coe_mul_self, zpow_one]
  · ext i
    fin_cases i
    · rfl
    · show ((e : ℤ) : ℝ) * (((e : ℤ) : ℝ) * p.2.1 1) = p.2.1 1
      rw [← mul_assoc, cast_units_mul_self, one_mul]
    · show ((τ : ℤ) : ℝ) * (((τ : ℤ) : ℝ) * p.2.1 2) = p.2.1 2
      rw [← mul_assoc, cast_units_mul_self, one_mul]

/-- Every reflection is the reflection of the last coordinate, followed by one that keeps this
coordinate. -/
theorem reflect_reflect_one (κ e τ : ℤˣ) (p : Circle × EuclideanHalfSpace 3) :
    reflect κ e 1 (reflect 1 1 τ p) = reflect κ e τ p := by
  refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [reflect]

/-- The reflections of the model half tube are smooth. -/
theorem contMDiff_reflect (κ e τ : ℤˣ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 3)) ((𝓡 1).prod (𝓡∂ 3)) ∞ (reflect κ e τ) := by
  refine ContMDiff.prodMk ?_ ?_
  · rcases Int.units_eq_one_or κ with rfl | rfl
    · simpa using contMDiff_fst
    · simpa using contMDiff_fst.inv
  · have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[v 0, ((e : ℤ) : ℝ) * v 1, ((τ : ℤ) : ℝ) * v 2] : EuclideanSpace ℝ (Fin 3)) := by
      rw [contDiff_piLp]
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      · exact contDiff_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      · exact contDiff_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have h2 : ∀ p : Circle × EuclideanHalfSpace 3, 0 ≤ (!₂[p.2.1 0, ((e : ℤ) : ℝ) * p.2.1 1,
        ((τ : ℤ) : ℝ) * p.2.1 2] : EuclideanSpace ℝ (Fin 3)) 0 := fun p => by exact p.2.2
    exact (Manifold.HalfSpace.contMDiff_symm_comp
      (h1.contMDiff.comp ((𝓡∂ 3).contMDiff.comp contMDiff_snd)) h2).congr
      fun p => Subtype.ext (Manifold.HalfSpace.val_symm (h2 p)).symm

/-- The reflections as diffeomorphisms. -/
def reflectDiffeomorph (κ e τ : ℤˣ) : (Circle × EuclideanHalfSpace 3) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 3),
    (𝓡 1).prod (𝓡∂ 3)⟯ (Circle × EuclideanHalfSpace 3) where
  toFun := reflect κ e τ
  invFun := reflect κ e τ
  left_inv := reflect_reflect κ e τ
  right_inv := reflect_reflect κ e τ
  contMDiff_toFun := contMDiff_reflect κ e τ
  contMDiff_invFun := contMDiff_reflect κ e τ

/-- The points of the band in the model half tube. -/
theorem point_bandParam (p : ℝ × ℝ) :
    point (bandParam p) = (Circle.exp (2 * Real.pi * p.1), ⟨!₂[0, p.2, 0], le_rfl⟩) := by
  have h : coord (Circle.exp (2 * Real.pi * p.1), ⟨!₂[0, p.2, 0], le_rfl⟩) = bandParam p := by
    refine Prod.ext ?_ rfl
    show Real.exp p.2 • ((Circle.exp (2 * Real.pi * p.1) : Circle) : ℂ) = Real.exp p.2 * turn p.1
    rw [Complex.real_smul, Circle.coe_exp, turn]
    push_cast
    rfl
  rw [← h, point_coord]

/-- The reflections act on the parameters of the band by signs. -/
theorem reflect_point_bandParam (κ e τ : ℤˣ) (p : ℝ × ℝ) :
    reflect κ e τ (point (bandParam p)) =
      point (bandParam (((κ : ℤ) : ℝ) * p.1, ((e : ℤ) : ℝ) * p.2)) := by
  rw [point_bandParam, point_bandParam]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Circle.exp (2 * Real.pi * p.1) ^ (κ : ℤ) = Circle.exp (2 * Real.pi * (((κ : ℤ) : ℝ) * p.1))
    rcases Int.units_eq_one_or κ with rfl | rfl
    · simp
    · simp [Circle.exp_neg]
  · ext i
    fin_cases i
    · rfl
    · rfl
    · exact mul_zero _

/-- The reflection of the last coordinate of the model half tube changes the sign of `t`. -/
theorem reflect_point (τ : ℤˣ) {x : ℂ × ℝ × ℝ} (hx : 0 ≤ x.2.2) :
    reflect 1 1 τ (point x) = point (x.1, ((τ : ℤ) : ℝ) * x.2.1, x.2.2) := by
  refine Prod.ext (zpow_one _) (Subtype.ext ?_)
  rw [point_snd (x := (x.1, ((τ : ℤ) : ℝ) * x.2.1, x.2.2)) hx]
  show !₂[(point x).2.1 0, (((1 : ℤˣ) : ℤ) : ℝ) * (point x).2.1 1,
    ((τ : ℤ) : ℝ) * (point x).2.1 2] = _
  rw [point_snd hx]
  simp

/-- The reflections keep the band. -/
theorem reflect_image_band (κ e τ : ℤˣ) : reflect κ e τ '' (point '' band) = point '' band := by
  have h : reflect κ e τ '' (point '' band) ⊆ point '' band := by
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    rw [reflect_point_bandParam]
    refine mem_image_of_mem _ (mem_band_iff.2 ⟨_, _, ?_, rfl⟩)
    have h1 : |((e : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp
    rw [abs_mul, h1, one_mul]
    exact abs_le.2 hp.2
  exact h.antisymm fun x hx =>
    ⟨reflect κ e τ x, h (mem_image_of_mem _ hx), reflect_reflect κ e τ x⟩

/-! ### The inner circle of the band -/

/-- Two lifts of maps of the circle that agree on the circle have the same degree. -/
theorem eq_one_of_lifts {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hφ1 : ∀ t, φ (t + 1) = φ t + 1)
    (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (h : ∀ t, ∃ k : ℤ, φ t = κ * ψ t + k) : κ = 1 := by
  refine hκ.resolve_right fun hκ => ?_
  subst hκ
  have h0 := hφ1 0
  have h1 := hψ1 0
  rw [zero_add] at h0 h1
  obtain ⟨c, -, hc : φ c + ψ c = φ 0 + ψ 0 + 1 / 2⟩ := intermediate_value_Icc zero_le_one
    (hφ.add hψ).continuousOn (show φ 0 + ψ 0 + 1 / 2 ∈ Icc (φ 0 + ψ 0) (φ 1 + ψ 1) by
      constructor <;> linarith)
  obtain ⟨k, hk⟩ := h 0
  obtain ⟨l, hl⟩ := h c
  have h2 : (2 * l : ℝ) = 2 * k + 1 := by linarith
  have h3 : 2 * l = 2 * k + 1 := by exact_mod_cast h2
  omega

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {q q' : Circle × EuclideanHalfSpace 3 → B}

/-- After a reflection two half tubes with the same band run along its inner circle in the same
way. -/
theorem exists_reflect_edge (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q)
    (hinj : Injective q) (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q')
    (hinj' : Injective q') (hband : q '' (point '' band) = q' '' (point '' band)) :
    ∃ (κ e : ℤˣ) (φ : ℝ → ℝ), Continuous φ ∧ (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ t, q (point (bandParam (t, -1))) = q' (reflect κ e 1 (point (bandParam (φ t, -1)))) := by
  obtain ⟨G, hG, hGi, hGb, hGq, -, hGd⟩ := exists_coordinateChange_band hq hinj hq' hinj' hband
  obtain ⟨κ, e, φ, hκ, he, hφ, hφ1, -, h⟩ := exists_edge hG hGi hGb fun x hx => (hGd x hx).1.1
  have hunit : ∀ {a : ℝ}, a = 1 ∨ a = -1 → ∃ b : ℤˣ, ((b : ℤ) : ℝ) = a := by
    rintro a (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  obtain ⟨κ, rfl⟩ := hunit hκ
  obtain ⟨e, rfl⟩ := hunit he
  refine ⟨κ, e, φ, hφ, hφ1, fun t => ?_⟩
  have hm : bandParam (t, -1) ∈ band := mem_band_iff.2 ⟨t, -1, by simp, rfl⟩
  rw [← (eventually_nhdsSet_iff_forall.1 hGq _ hm).self_of_nhds le_rfl, (h t).1,
    reflect_point_bandParam, mul_neg_one]

/-- The change of coordinates between two half tubes that run along the inner circle of their band
in the same way is near this circle, up to a reflection, the end of an isotopy. -/
theorem exists_edge_germ (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q)
    (hinj : Injective q) (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q')
    (hinj' : Injective q') (hband : q '' (point '' band) = q' '' (point '' band))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1)
    (hedge : ∀ t, q (point (bandParam (t, -1))) = q' (point (bandParam (ψ t, -1)))) :
    ∃ (τ : ℤˣ) (G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ),
      (∀ O, IsOpen O → sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)} ⊆ O →
        ∃ Θ, Manifold.IsSupportedFamily O Θ ∧
          (∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) ∧
          ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)}), Θ 1 x = G x) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)}), 0 ≤ x.2.2 →
        q' (reflect 1 1 τ (point (G x))) = q (point x) := by
  obtain ⟨G, hG, hGi, hGb, hGq, hGs, hGd⟩ := exists_coordinateChange_band hq hinj hq' hinj' hband
  obtain ⟨κ, e, φ, hκ, he, hφ, hφ1, hφ2, h⟩ := exists_edge hG hGi hGb fun x hx => (hGd x hx).1.1
  have hm : ∀ t, bandParam (t, -1) ∈ band := fun t => mem_band_iff.2 ⟨t, -1, by simp, rfl⟩
  -- the change of coordinates keeps the inner circle and its direction
  have h1 : ∀ t, bandParam (ψ t, -1) = bandParam (κ * φ t, -e) := by
    intro t
    have h2 := (eventually_nhdsSet_iff_forall.1 hGq _ (hm t)).self_of_nhds le_rfl
    rw [(h t).1, hedge] at h2
    have h3 := congrArg coord (hinj' h2)
    rw [coord_point (bandParam_fst_ne_zero _) le_rfl,
      coord_point (bandParam_fst_ne_zero _) le_rfl] at h3
    exact h3.symm
  obtain rfl : e = 1 := (neg_injective (bandParam_eq_iff.1 (h1 0)).1).symm
  obtain rfl : κ = 1 := eq_one_of_lifts hψ hψ1 hφ hφ1 hκ fun t => (bandParam_eq_iff.1 (h1 t)).2
  simp only [one_mul] at h
  have hbp : ∀ t : ℝ, bandParam (t, -1) = (Real.exp (-1) * turn t, 0, 0) := fun t => rfl
  -- the differential along the circle and across it in the band
  have hd1 : ∀ t, ∃ a : ℝ, 0 < a ∧ fderiv ℝ G (bandParam (t, -1))
      (Real.exp (-1) * turn t * Complex.I, 0, 0) =
        (Real.exp (-1) * turn (φ t) * (a * Complex.I), 0, 0) := by
    intro t
    obtain ⟨-, a, -, -, ha, -, h2, -⟩ := h t
    refine ⟨a, ha, ?_⟩
    have h3 : ∀ t, fderiv ℝ bandParam (t, -1) (1, 0) =
        (2 * Real.pi) • ((Real.exp (-1) * turn t * Complex.I, 0, 0) : ℂ × ℝ × ℝ) := by
      intro t
      rw [fderiv_bandParam]
      refine Prod.ext ?_ (by simp)
      simp
      ring
    rw [h3, h3, map_smul, smul_comm] at h2
    rw [smul_right_injective _ Real.two_pi_pos.ne' h2]
    refine Prod.ext ?_ (by simp)
    simp
    ring
  have hd2 : ∀ t, ∃ c δ : ℝ, 0 < δ ∧ fderiv ℝ G (bandParam (t, -1)) (bandParam (t, -1)) =
      (Real.exp (-1) * turn (φ t) * (δ + c * Complex.I), 0, 0) := by
    intro t
    obtain ⟨-, -, c, δ, -, hδ, -, h2⟩ := h t
    refine ⟨2 * Real.pi * c, δ, hδ, ?_⟩
    have h3 : ∀ t, fderiv ℝ bandParam (t, -1) (0, 1) = bandParam (t, -1) := fun t => by
      rw [fderiv_bandParam]
      simp [bandParam]
    rw [h3, h3, fderiv_bandParam] at h2
    refine h2.trans (Prod.ext ?_ (by simp [bandParam]))
    simp [bandParam]
    ring
  -- the sign of the derivative normal to the band
  have hne : ∀ t, (fderiv ℝ G (bandParam (t, -1)) (0, 1, 0)).2.1 ≠ 0 := by
    intro t h0
    obtain ⟨hb, hz, hp⟩ := hGd _ (hm t)
    obtain ⟨v, hv⟩ := hb.2 (0, 1, 0)
    obtain ⟨a, -, h2⟩ := hd1 t
    obtain ⟨c, δ, -, h3⟩ := hd2 t
    rw [eq_add_smul (bandParam_fst_ne_zero (t, -1)) v, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, map_smul] at hv
    have e1 : fderiv ℝ G (bandParam (t, -1)) ((bandParam (t, -1)).1, 0, 0) = _ := h3
    have e2 : fderiv ℝ G (bandParam (t, -1)) ((bandParam (t, -1)).1 * Complex.I, 0, 0) = _ := h2
    rw [e1, e2] at hv
    have h4 : v.2.2 = 0 := by
      simpa [hz (0, 1, 0) rfl, hp.ne'] using congrArg (fun w : ℂ × ℝ × ℝ => w.2.2) hv
    simpa [h0, h4] using congrArg (fun w : ℂ × ℝ × ℝ => w.2.1) hv
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, ∀ t,
      0 < ((τ : ℤ) : ℝ) * (fderiv ℝ G (bandParam (t, -1)) (0, 1, 0)).2.1 := by
    have hc : Continuous fun t => (fderiv ℝ G (bandParam (t, -1)) (0, 1, 0)).2.1 :=
      (((hG.continuous_fderiv (by simp)).comp (contDiff_bandParam.continuous.comp
        (by fun_prop : Continuous fun t : ℝ => (t, (-1 : ℝ))))).clm_apply continuous_const).snd.fst
    have ho := (isPreconnected_range hc).ordConnected
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0
    · refine ⟨-1, fun t => ?_⟩
      have h2 : (fderiv ℝ G (bandParam (t, -1)) (0, 1, 0)).2.1 < 0 := by
        by_contra h2
        obtain ⟨s, hs⟩ := ho.out (mem_range_self 0) (mem_range_self t) ⟨h0.le, not_lt.1 h2⟩
        exact hne s hs
      simpa using h2
    · refine ⟨1, fun t => ?_⟩
      have h2 : 0 < (fderiv ℝ G (bandParam (t, -1)) (0, 1, 0)).2.1 := by
        by_contra h2
        obtain ⟨s, hs⟩ := ho.out (mem_range_self t) (mem_range_self 0) ⟨not_lt.1 h2, h0.le⟩
        exact hne s hs
      simpa using h2
  -- after the reflection it is positive
  let R : ℂ × ℝ × ℝ →L[ℝ] ℂ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)).prod
    ((((τ : ℤ) : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))))
  have hR : ∀ x, R x = (x.1, ((τ : ℤ) : ℝ) * x.2.1, x.2.2) := fun x => rfl
  have hRG : ∀ x v, fderiv ℝ (R ∘ G) x v = R (fderiv ℝ G x v) := fun x v =>
    congrArg (fun L => L v)
      (R.hasFDerivAt.comp x (hG.differentiable (by simp) x).hasFDerivAt).fderiv
  have hsub : sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)} ⊆ band := sphere_subset_band (by simp)
  refine ⟨τ, R ∘ G, fun O hO hKO => ?_, ?_⟩
  · refine exists_supportedFamily_sphere (R.contDiff.comp hG) hφ hφ1 hφ2 (Real.exp_pos _)
      (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
      (hGs.filter_mono (nhdsSet_mono hsub)) hO hKO
    · rw [← hbp, comp_apply, (h t).1, hbp, hR, mul_zero]
    · obtain ⟨a, ha, h2⟩ := hd1 t
      refine ⟨a, ha, ?_⟩
      rw [hRG, ← hbp, h2, hR, mul_zero]
    · obtain ⟨c, δ, hδ, h2⟩ := hd2 t
      refine ⟨c, δ, hδ, ?_⟩
      rw [hRG, ← hbp, h2, hR, mul_zero]
    · rw [hRG, ← hbp]
      exact ⟨hτ t, (hGd _ (hm t)).2.1 _ rfl⟩
    · rw [hRG, ← hbp]
      exact (hGd _ (hm t)).2.2
  · filter_upwards [hGq.filter_mono (nhdsSet_mono hsub), hGs.filter_mono (nhdsSet_mono hsub)]
      with x h2 h3 h4
    have h5 : 0 ≤ (G x).2.2 := by rwa [← sign_nonneg_iff, h3, sign_nonneg_iff]
    rw [← h2 h4, comp_apply, reflect_point τ (x := R (G x)) h5, hR]
    simp only [← mul_assoc, cast_units_mul_self, one_mul]

/-! ### The diffeomorphism -/

/-- A neighbourhood of the band in the coordinates of a half tube, inside a given open set. -/
theorem exists_isOpen_band (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q) {U : Set B}
    (hU : IsOpen U) (hband : q '' (point '' band) ⊆ U) :
    ∃ O : Set (ℂ × ℝ × ℝ), IsOpen O ∧ band ⊆ O ∧ (∀ x ∈ O, x.1 ≠ 0) ∧ q '' (coord ⁻¹' O) ⊆ U := by
  obtain ⟨O, hO, hbO, h⟩ : ∃ O, IsOpen O ∧ band ⊆ O ∧
      ∀ x ∈ O, x.1 ≠ 0 ∧ (0 ≤ x.2.2 → q (point x) ∈ U) := by
    refine eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 fun x hx => ?_)
    obtain ⟨h1, h2⟩ := fst_ne_zero_of_mem_band hx
    have h4 := ((hq.contMDiff.comp_contMDiffOn contMDiffOn_point).continuousOn x
      ⟨h1, by rw [h2]; exact le_rfl⟩).eventually_mem
      (hU.mem_nhds (hband (mem_image_of_mem q (mem_image_of_mem point hx))))
    filter_upwards [eventually_nhdsWithin_iff.1 h4, continuousAt_fst.eventually_ne h1] with y h5 h6
    exact ⟨h6, fun h7 => h5 ⟨h6, h7⟩⟩
  refine ⟨O, hO, hbO, fun x hx => (h x hx).1, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 := (h _ hp).2 (coord_nonneg p)
  rwa [point_coord] at h1

/-- A neighbourhood of the core of the model half tube contains the points near the core. -/
theorem exists_pos_of_mem_nhdsSet {S : Set (Circle × EuclideanHalfSpace 3)}
    (hS : S ∈ 𝓝ˢ (univ ×ˢ {(⟨0, le_rfl⟩ : EuclideanHalfSpace 3)})) :
    ∃ ε > 0, ∀ u w, ‖w.1‖ < ε → (u, w) ∈ S := by
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ, nhdsSet_singleton,
    mem_prod_iff] at hS
  obtain ⟨s, hs, t, ht, hst⟩ := hS
  obtain ⟨V, hV, hVt⟩ := (mem_nhds_subtype _ _ _).1 ht
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ε, hε, fun u w hw => hst ⟨?_, hVt (hεV (mem_ball_zero_iff.2 hw))⟩⟩
  rw [mem_top.1 hs]
  exact mem_univ u

variable [T2Space B] [IsManifold (𝓡∂ 4) ∞ B] [IsManifold (𝓡∂ 4) 1 B]

/-- A half tube is carried to another one, near their cores, when the change of coordinates near
the inner circles of their bands is the end of an isotopy. -/
theorem exists_diffeomorph_of_edge_germ
    (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q) (hinj : Injective q)
    (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q') (hinj' : Injective q')
    {U : Set B} (hU : IsOpen U) (hband : q '' (point '' band) ⊆ U)
    (hband' : q' '' (point '' band) ⊆ U) {G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}
    (hG : ∀ O, IsOpen O → sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)} ⊆ O →
      ∃ Θ, Manifold.IsSupportedFamily O Θ ∧
        (∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) ∧
        ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)}), Θ 1 x = G x)
    (hGq : ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)}),
      0 ≤ x.2.2 → q' (point (G x)) = q (point x)) :
    ∃ Ψ : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B, (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧
      (∀ x ∉ U, Ψ x = x) ∧ ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ × ℝ)}), 0 ≤ x.2.2 →
        Ψ (q (point x)) = q' (point x) := by
  obtain ⟨O, hO, hbO, hO0, hOU⟩ := exists_isOpen_band hq hU hband
  obtain ⟨O', hO', hbO', hO0', hOU'⟩ := exists_isOpen_band hq' hU hband'
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, sphere (0 : ℂ) (Real.exp (s * (-1))) ×ˢ {(0 : ℝ × ℝ)} ⊆ band :=
    fun s hs => sphere_subset_band (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  -- the core of the first half tube goes to the inner circle, there to the second half tube, and
  -- back to the core
  obtain ⟨Θ₁, hΘ₁, hside₁, h₁⟩ := exists_supportedFamily_scale hO fun s h => (hs s h).trans hbO
  obtain ⟨Θ₂, hΘ₂, hside₂, h₂⟩ := hG O' hO' ((sphere_subset_band (by simp)).trans hbO')
  obtain ⟨Θ₃, hΘ₃, hside₃, h₃⟩ := exists_supportedFamily_scale hO' fun s h => (hs s h).trans hbO'
  obtain ⟨Ψ₁, ho₁, hid₁, hΨ₁⟩ := exists_diffeomorph_of_supportedFamily hq hinj hO0 hOU hΘ₁ hside₁
  obtain ⟨Ψ₂, ho₂, hid₂, hΨ₂⟩ :=
    exists_diffeomorph_of_supportedFamily hq' hinj' hO0' hOU' hΘ₂ hside₂
  obtain ⟨Ψ₃, ho₃, hid₃, hΨ₃⟩ :=
    exists_diffeomorph_of_supportedFamily hq' hinj' hO0' hOU' hΘ₃ hside₃
  refine ⟨(Ψ₁.trans Ψ₂.symm).trans Ψ₃.symm, fun o => ?_, fun x hx => ?_, ?_⟩
  · exact ((ho₁ o).diffeomorph_trans (ho₂ o).diffeomorph_symm).diffeomorph_trans
      (ho₃ o).diffeomorph_symm
  · have h2 : Ψ₂.symm x = x := by rw [← hid₂ x hx, Ψ₂.symm_apply_apply, hid₂ x hx]
    have h3 : Ψ₃.symm x = x := by rw [← hid₃ x hx, Ψ₃.symm_apply_apply, hid₃ x hx]
    show Ψ₃.symm (Ψ₂.symm (Ψ₁ x)) = x
    rw [hid₁ x hx, h2, h3]
  · have hc : Continuous fun x : ℂ × ℝ × ℝ => (Real.exp (-1) • x.1, x.2) := by fun_prop
    have hm : MapsTo (fun x : ℂ × ℝ × ℝ => (Real.exp (-1) • x.1, x.2))
        (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ × ℝ)}) (sphere (0 : ℂ) (Real.exp (-1)) ×ˢ {(0 : ℝ × ℝ)}) := by
      intro x hx
      refine ⟨?_, hx.2⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hx.1, mul_one,
        Real.norm_eq_abs, Real.abs_exp]
    have ht := hc.tendsto_nhdsSet hm
    have hne : ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ × ℝ)}), x.1 ≠ 0 :=
      (isOpen_ne_fun continuous_fst continuous_const).mem_nhdsSet.2 fun x hx =>
        ne_zero_of_mem_unit_sphere ⟨x.1, hx.1⟩
    filter_upwards [h₁, h₃, hne, ht.eventually h₂, ht.eventually hGq] with x k1 k3 k0 k2 kG k5
    have e2 := hΨ₂ (Real.exp (-1) • x.1, x.2) (smul_ne_zero (Real.exp_ne_zero _) k0) k5
    rw [k2, kG k5] at e2
    have e3 := hΨ₃ x k0 k5
    rw [k3] at e3
    show Ψ₃.symm (Ψ₂.symm (Ψ₁ _)) = _
    rw [hΨ₁ x k0 k5, k1, ← e2, Ψ₂.symm_apply_apply, ← e3, Ψ₃.symm_apply_apply]

/-- **Two half tubes with the same band** agree near their cores after a reflection and a
diffeomorphism with support near the band. -/
theorem exists_diffeomorph (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q)
    (hinj : Injective q) (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q')
    (hinj' : Injective q') (hband : q '' (point '' band) = q' '' (point '' band))
    {U : Set B} (hU : IsOpen U) (hbU : q '' (point '' band) ⊆ U) :
    ∃ (κ e τ : ℤˣ) (Ψ : B ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ B),
      (∀ o : Manifold.Orientation (𝓡∂ 4) B, o.Preserves o Ψ) ∧ (∀ x ∉ U, Ψ x = x) ∧
      ∃ ε > 0, ∀ u w, ‖w.1‖ < ε → Ψ (q (u, w)) = q' (reflect κ e τ (u, w)) := by
  have hr : ∀ κ e τ : ℤˣ, ∀ {q' : Circle × EuclideanHalfSpace 3 → B},
      IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q' → Injective q' →
      IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ (q' ∘ reflect κ e τ) ∧
      Injective (q' ∘ reflect κ e τ) ∧
      (q' ∘ reflect κ e τ) '' (point '' band) = q' '' (point '' band) := by
    intro κ e τ q' hq' hinj'
    refine ⟨fun p => ?_, hinj'.comp (reflectDiffeomorph κ e τ).injective, ?_⟩
    · exact ((reflectDiffeomorph κ e τ).isLocalDiffeomorph p).comp _ _ (hq' _)
    · rw [image_comp, reflect_image_band]
  obtain ⟨κ, e, φ, hφ, hφ1, hedge⟩ := exists_reflect_edge hq hinj hq' hinj' hband
  obtain ⟨h1, h2, h3⟩ := hr κ e 1 hq' hinj'
  obtain ⟨τ, G, hG, hGq⟩ := exists_edge_germ hq hinj h1 h2 (hband.trans h3.symm) hφ hφ1 hedge
  obtain ⟨h4, h5, h6⟩ := hr 1 1 τ h1 h2
  obtain ⟨Ψ, ho, hid, hΨ⟩ := exists_diffeomorph_of_edge_germ hq hinj h4 h5 hU hbU
    (by rwa [h6, h3, ← hband]) hG hGq
  refine ⟨κ, e, τ, Ψ, ho, hid, exists_pos_of_mem_nhdsSet
    (S := {p | Ψ (q p) = q' (reflect κ e τ p)}) ?_⟩
  have hm : MapsTo coord (univ ×ˢ {(⟨0, le_rfl⟩ : EuclideanHalfSpace 3)})
      (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ × ℝ)}) := by
    rintro ⟨u, w⟩ ⟨-, rfl⟩
    refine ⟨?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_coord_fst]
    exact Real.exp_zero
  filter_upwards [(contMDiff_coord.continuous.tendsto_nhdsSet hm).eventually hΨ] with p hp
  have h7 := hp (coord_nonneg p)
  rw [point_coord, comp_apply, comp_apply, reflect_reflect_one] at h7
  exact h7

end FurtherNotions.RelativeHandlebody.HalfTube
