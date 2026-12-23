/-
The height of an arc over the pillowcase does not matter.
-/
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Lemmas.Knot.PillowLink.Curve
import Canon.Lemmas.TwoBridgeCover.Glue
import Canon.Lemmas.TwoBridgeCover.RayChange
import Mathlib.Topology.TietzeExtension

/-!
# Changes of height over the pillowcase

Two families of arcs above the equator of the 3-sphere, and two below it, that lie over the same
arcs of the pillowcase and meet the equator at the same times differ by a homeomorphism of the
sphere that preserves its orientation.

## Main definitions and results

* `Knot.PillowLink.unitLift`: the point of the sphere over `(x, y)` in the direction of height `h`.
* `Knot.PillowLink.exists_change_of_height`
-/

open Real Set Metric Function Knot.TwoBridgeCover

noncomputable section

namespace Knot.PillowLink

/-- Let an arc system of the sphere be marked by two depths with values in `(0, 1]` which are `1` at
the same times.  A homeomorphism of the ball that fixes the boundary carries the points of the one
depth to those of the other. -/
theorem exists_rayChange_of_injective {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {d : T → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hd : Continuous d) (hi : Injective d)
    {r r' : T → ℝ} (hr : Continuous r) (hr' : Continuous r') (h0 : ∀ t, r t ∈ Ioc (0 : ℝ) 1)
    (h0' : ∀ t, r' t ∈ Ioc (0 : ℝ) 1) (h1 : ∀ t, r t = 1 ↔ r' t = 1) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ q, φ (toBall q) = toBall q) ∧ ∀ t x, x.1 = r t • (d t).1 → (φ x).1 = r' t • (d t).1 := by
  have he := hd.isClosedEmbedding hi
  -- away from the arcs the depth is less than one
  set w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun q => (1 + infDist q (range d))⁻¹
  have hw : Continuous w := (continuous_const.add (continuous_infDist_pt _)).inv₀ fun q => by
    have := infDist_nonneg (x := q) (s := range d)
    exact (show 0 < 1 + infDist q (range d) by linarith).ne'
  have hw0 : ∀ q, 0 < w q := fun q => inv_pos.2 (by
    have := infDist_nonneg (x := q) (s := range d)
    linarith)
  have hw1 : ∀ q, w q ≤ 1 := fun q => inv_le_one_of_one_le₀ (by
    have := infDist_nonneg (x := q) (s := range d)
    linarith)
  have hwd : ∀ t, w (d t) = 1 := fun t => by simp [w, infDist_zero_of_mem (mem_range_self t)]
  have hwr : ∀ q, w q = 1 → ∃ t, d t = q := fun q hq => by
    have h : infDist q (range d) = 0 := by simpa [w] using hq
    exact (he.isClosed_range.mem_iff_infDist_zero (range_nonempty d)).2 h
  have key : ∀ {r : T → ℝ}, Continuous r → (∀ t, r t ∈ Ioc (0 : ℝ) 1) →
      ∃ ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ, Continuous ρ ∧ (∀ q, 0 < ρ q) ∧
        (∀ q, ρ q ≤ 1) ∧ (∀ t, ρ (d t) = r t) ∧ ∀ q, ρ q = 1 → ∃ t, d t = q := by
    intro r hr h0
    obtain ⟨f, hf, hfd⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding ⟨r, hr⟩
      h0 ⟨1, by simp⟩ he
    refine ⟨fun q => f q * w q, f.continuous.mul hw, fun q => mul_pos (hf q).1 (hw0 q),
      fun q => mul_le_one₀ (hf q).2 (hw0 q).le (hw1 q), fun t => ?_, fun q hq => hwr q ?_⟩
    · have : f (d t) = r t := congrFun hfd t
      simp only [hwd, mul_one, this]
    · have h2 := hw1 q
      have h3 := mul_le_mul_of_nonneg_right (hf q).2 (hw0 q).le
      linarith
  obtain ⟨ρ, hρ, hρ0, hρ1, hρd, hρr⟩ := key hr h0
  obtain ⟨ρ', hρ', hρ0', hρ1', hρd', hρr'⟩ := key hr' h0'
  obtain ⟨φ, hφ, hφρ⟩ := exists_rayChange hρ hρ' hρ0 hρ0' hρ1 hρ1' fun q =>
    ⟨fun h => by
      obtain ⟨t, rfl⟩ := hρr q h
      rw [hρd'] at *
      rwa [← h1, ← hρd], fun h => by
      obtain ⟨t, rfl⟩ := hρr' q h
      rw [hρd] at *
      rwa [h1, ← hρd']⟩
  exact ⟨φ, hφ, fun t x hx => by rw [← hρd']; exact hφρ _ _ (by rw [hρd, hx])⟩

/-! ### Points over the pillowcase -/

/-- The length of a point over the pillowcase. -/
theorem norm_lift_sq (x y h : ℝ) :
    ‖lift x y h‖ ^ 2 = 1 + (cos (π * x) * cos (π * y)) ^ 2 + h ^ 2 := by
  have sx := sin_sq_add_cos_sq (π * x)
  have sy := sin_sq_add_cos_sq (π * y)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_eq_abs, sq_abs]
  linear_combination sx * sin (π * y) ^ 2 + sy * (1 - cos (π * x) ^ 2)

/-- The point of the sphere in the direction of a point over the pillowcase. -/
def unitLift (x y h : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖lift x y h‖⁻¹ • lift x y h, by
    have := lift_ne_zero x y h
    simp [norm_smul, this]⟩

/-- The height of a point of the sphere over the pillowcase. -/
theorem unitLift_apply_two (x y h : ℝ) : (unitLift x y h).1 2 = ‖lift x y h‖⁻¹ * h := rfl

/-- Points of the sphere that agree are positive multiples of each other. -/
theorem lift_eq_of_unitLift_eq {x y h x' y' h' : ℝ} (e : unitLift x y h = unitLift x' y' h') :
    lift x y h = lift x' y' h' := by
  have h0 : 0 < ‖lift x y h‖ := norm_pos_iff.2 (lift_ne_zero _ _ _)
  have h0' : 0 < ‖lift x' y' h'‖ := norm_pos_iff.2 (lift_ne_zero _ _ _)
  have e1 : ‖lift x y h‖⁻¹ • lift x y h = ‖lift x' y' h'‖⁻¹ • lift x' y' h' :=
    congrArg Subtype.val e
  have e2 := congrArg (‖lift x y h‖ • ·) e1
  simp only [smul_smul, mul_inv_cancel₀ h0.ne', one_smul] at e2
  rwa [eq_one_of_lift_eq_smul (mul_pos h0 (inv_pos.2 h0')) e2, one_smul] at e2

variable {T : Type*} [TopologicalSpace T]

/-- The point over the pillowcase depends continuously on its coordinates. -/
theorem continuous_lift {x y h : T → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hh : Continuous h) : Continuous fun t => lift (x t) (y t) (h t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The depth of a point over the pillowcase, on the ray of its projection to the ball. -/
theorem coe_ballProj_unitLift (x y h : ℝ) :
    (ballProj (unitLift x y h)).1 =
      (‖lift x y 0‖ * ‖lift x y h‖⁻¹) • (ballProj (unitLift x y 0)).1 := by
  have h0 : ‖lift x y 0‖ ≠ 0 := norm_ne_zero_iff.2 (lift_ne_zero _ _ _)
  have key : ∀ a : ℝ, ‖lift x y h‖⁻¹ * a =
      ‖lift x y 0‖ * ‖lift x y h‖⁻¹ * (‖lift x y 0‖⁻¹ * a) := fun a => by field_simp
  ext i
  fin_cases i <;> exact key _

/-- Arcs over the same arcs of the pillowcase which meet the equator at the same times are carried
to each other by a homeomorphism of the ball that fixes the boundary. -/
theorem exists_ball_change_of_height [CompactSpace T] [Nonempty T] {x y h h' : T → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hh : Continuous h) (hh' : Continuous h')
    (hinj : ∀ s t, lift (x s) (y s) 0 = lift (x t) (y t) 0 → s = t)
    (hz : ∀ t, h t = 0 ↔ h' t = 0) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ q, φ (toBall q) = toBall q) ∧ ∀ t,
        φ (ballProj (unitLift (x t) (y t) (h t))) = ballProj (unitLift (x t) (y t) (h' t)) := by
  have hpos : ∀ x y h, 0 < ‖lift x y h‖ := fun x y h => norm_pos_iff.2 (lift_ne_zero _ _ _)
  have hunit : ∀ t, ‖(ballProj (unitLift (x t) (y t) 0)).1‖ = 1 := fun t => by
    have h2 := sum_sq_eq_one (unitLift (x t) (y t) 0)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    simp only [ballProj, vec_apply_zero, vec_apply_one, vec_apply_two]
    rw [unitLift_apply_two] at h2
    linarith
  have hu : Continuous fun t => unitLift (x t) (y t) 0 := by
    have hl := continuous_lift hx hy (continuous_const (y := (0 : ℝ)))
    exact ((hl.norm.inv₀ fun t => (hpos _ _ _).ne').smul hl).subtype_mk _
  set d : T → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t =>
    ⟨_, mem_sphere_zero_iff_norm.2 (hunit t)⟩ with hd
  have hdc : Continuous d :=
    (continuous_subtype_val.comp (continuous_ballProj.comp hu)).subtype_mk _
  have hdi : Injective d := fun s t e => by
    refine hinj s t (lift_eq_of_unitLift_eq ?_)
    have e1 : ballProj (unitLift (x s) (y s) 0) = ballProj (unitLift (x t) (y t) 0) :=
      Subtype.ext (show (d s).1 = (d t).1 by rw [e])
    have h0 : ∀ t, 0 ≤ (1 : ℝ) * (unitLift (x t) (y t) 0).1 2 := fun t => by
      rw [unitLift_apply_two]
      simp
    rw [← hemisphere_ballProj (one_pow 2) (h0 s), e1, hemisphere_ballProj (one_pow 2) (h0 t)]
  have hr : ∀ {h : T → ℝ}, Continuous h →
      Continuous fun t => ‖lift (x t) (y t) 0‖ * ‖lift (x t) (y t) (h t)‖⁻¹ := fun {h} hh =>
    (continuous_lift hx hy continuous_const).norm.mul
      ((continuous_lift hx hy hh).norm.inv₀ fun t => (hpos _ _ _).ne')
  have hr1 : ∀ x y h : ℝ, ‖lift x y 0‖ * ‖lift x y h‖⁻¹ ∈ Ioc (0 : ℝ) 1 ∧
      (‖lift x y 0‖ * ‖lift x y h‖⁻¹ = 1 ↔ h = 0) := fun x y h => by
    have e0 := norm_lift_sq x y 0
    have e1 := norm_lift_sq x y h
    refine ⟨⟨mul_pos (hpos _ _ _) (inv_pos.2 (hpos _ _ _)), ?_⟩, ?_⟩
    · rw [mul_inv_le_iff₀ (hpos _ _ _), one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      nlinarith [sq_nonneg h]
    · rw [mul_inv_eq_one₀ (hpos _ _ _).ne', ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), e0, e1]
      constructor
      · intro e
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      · rintro rfl
        rfl
  obtain ⟨φ, hφ, hφd⟩ := exists_rayChange_of_injective hdc hdi (hr hh) (hr hh')
    (fun t => (hr1 _ _ _).1) (fun t => (hr1 _ _ _).1)
    fun t => ((hr1 _ _ _).2.trans (hz t)).trans (hr1 _ _ _).2.symm
  exact ⟨φ, hφ, fun t => Subtype.ext ((hφd t _ (coe_ballProj_unitLift _ _ _)).trans
    (coe_ballProj_unitLift _ _ _).symm)⟩

/-- Two pairs of arc systems, the first above and the second below the equator, which lie over the
same arcs of the pillowcase and meet the equator at the same times, are carried to each other by an
orientation-preserving homeomorphism of the sphere. -/
theorem exists_change_of_height [CompactSpace T] [Nonempty T] {x y h h' : Fin 2 → T → ℝ}
    (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i)) (hh : ∀ i, Continuous (h i))
    (hh' : ∀ i, Continuous (h' i))
    (hinj : ∀ i s t, lift (x i s) (y i s) 0 = lift (x i t) (y i t) 0 → s = t)
    (hz : ∀ i t, h i t = 0 ↔ h' i t = 0) (h0 : ∀ t, 0 ≤ h 0 t ∧ 0 ≤ h' 0 t)
    (h1 : ∀ t, h 1 t ≤ 0 ∧ h' 1 t ≤ 0) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesSphereOrientation g ∧
        ∀ i t, g (unitLift (x i t) (y i t) (h i t)) = unitLift (x i t) (y i t) (h' i t) := by
  have hpos : ∀ x y h, 0 < ‖lift x y h‖⁻¹ := fun x y h =>
    inv_pos.2 (norm_pos_iff.2 (lift_ne_zero _ _ _))
  obtain ⟨φ, hφ, hφd⟩ := exists_ball_change_of_height (hx 0) (hy 0) (hh 0) (hh' 0) (hinj 0) (hz 0)
  obtain ⟨ψ, hψ, hψd⟩ := exists_ball_change_of_height (hx 1) (hy 1) (hh 1) (hh' 1) (hinj 1) (hz 1)
  obtain ⟨g, hg, hup, hlo⟩ := exists_isotopicB_refl_glue φ ψ (A := Homeomorph.refl _) hφ hψ
    (Homeomorph.IsotopicB.refl _)
  refine ⟨g, isOrientationPreserving_of_isotopicB_refl hg isOpen_univ fun _ => rfl, fun i t => ?_⟩
  fin_cases i
  · have hs : ∀ {k : ℝ}, 0 ≤ k → 0 ≤ 1 * (unitLift (x 0 t) (y 0 t) k).1 2 := fun {k} hk => by
      rw [one_mul, unitLift_apply_two]
      exact mul_nonneg (hpos _ _ _).le hk
    have e := hup (ballProj (unitLift (x 0 t) (y 0 t) (h 0 t)))
    rwa [hφd, upper, upper, hemisphere_ballProj _ (hs (h0 t).1),
      hemisphere_ballProj _ (hs (h0 t).2)] at e
  · have hs : ∀ {k : ℝ}, k ≤ 0 → 0 ≤ -1 * (unitLift (x 1 t) (y 1 t) k).1 2 := fun {k} hk => by
      rw [unitLift_apply_two, neg_one_mul, ← mul_neg]
      exact mul_nonneg (hpos _ _ _).le (neg_nonneg.2 hk)
    have e := hlo (ballProj (unitLift (x 1 t) (y 1 t) (h 1 t)))
    rwa [hψd, lower, lower, hemisphere_ballProj _ (hs (h1 t).1),
      hemisphere_ballProj _ (hs (h1 t).2)] at e

end Knot.PillowLink
