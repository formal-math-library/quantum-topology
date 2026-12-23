import Canon.Lemmas.Khovanov.SpringerFibre.LineSphere

/-!
# The lines of `ℂ²` form the boundary of a cube

Central projection from the centre identifies the boundary of the cube `[0,1]³` with the unit
sphere, hence with the sphere of lines of `ℂ²`.
-/

noncomputable section

open Metric Set

namespace Khovanov.SpringerFibre

/-- The boundary of the cube `[0,1]³`. -/
abbrev CubeBoundary : Set (Fin 3 → ℝ) :=
  {v | (∀ k, v k ∈ Icc (0 : ℝ) 1) ∧ ∃ k, v k = 0 ∨ v k = 1}

/-- The boundary of the cube is the sphere of radius `1/2` around its centre for the sup norm. -/
theorem mem_cubeBoundary_iff {v : Fin 3 → ℝ} :
    v ∈ CubeBoundary ↔ ‖v - fun _ => (1 / 2 : ℝ)‖ = 1 / 2 := by
  have h1 : ∀ k, v k ∈ Icc (0 : ℝ) 1 ↔ ‖v k - 1 / 2‖ ≤ 1 / 2 := fun k => by
    rw [Real.norm_eq_abs, abs_le, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h2 : ∀ k, (v k = 0 ∨ v k = 1) ↔ ‖v k - 1 / 2‖ = 1 / 2 := fun k => by
    rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  constructor
  · rintro ⟨hb, k, hk⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (h1 i).1 (hb i)) ?_
    exact ((h2 k).1 hk).ge.trans (norm_le_pi_norm (v - fun _ => (1 / 2 : ℝ)) k)
  · intro h
    refine ⟨fun k => (h1 k).2 ((norm_le_pi_norm (v - fun _ => (1 / 2 : ℝ)) k).trans_eq h), ?_⟩
    by_contra hne
    push Not at hne
    have : ‖v - fun _ => (1 / 2 : ℝ)‖ < 1 / 2 := by
      refine (pi_norm_lt_iff (by norm_num)).2 fun k => ?_
      refine lt_of_le_of_ne (((norm_le_pi_norm (v - fun _ => (1 / 2 : ℝ)) k).trans_eq h)) fun e =>
          ?_
      exact (not_or.2 (hne k)) ((h2 k).2 e)
    exact this.ne h

/-- The boundary of the cube is compact. -/
theorem isCompact_cubeBoundary : IsCompact CubeBoundary := by
  have : CubeBoundary = sphere (fun _ => (1 / 2 : ℝ)) (1 / 2) := by
    ext v
    rw [mem_cubeBoundary_iff, mem_sphere_iff_norm]
  rw [this]
  exact isCompact_sphere _ _

instance : CompactSpace CubeBoundary := isCompact_iff_compactSpace.1 isCompact_cubeBoundary

/-- No boundary point of the cube is its centre. -/
theorem cubeBoundary_ne (v : CubeBoundary) :
    WithLp.toLp 2 ((v : Fin 3 → ℝ) - fun _ => (1 / 2 : ℝ)) ≠ 0 := by
  intro h
  have h' := mem_cubeBoundary_iff.1 v.2
  rw [(WithLp.toLp_injective 2).eq_iff' (WithLp.toLp_zero 2) |>.1 h, norm_zero] at h'
  norm_num at h'

/-- Central projection of the cube boundary on the unit sphere. -/
def cubeToSphere (v : CubeBoundary) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖WithLp.toLp 2 ((v : Fin 3 → ℝ) - fun _ => (1 / 2 : ℝ))‖⁻¹ •
      WithLp.toLp 2 ((v : Fin 3 → ℝ) - fun _ => (1 / 2 : ℝ)),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (cubeBoundary_ne v))⟩

/-- Central projection is continuous. -/
theorem continuous_cubeToSphere : Continuous cubeToSphere := by
  have hc : Continuous fun v : CubeBoundary =>
      WithLp.toLp 2 ((v : Fin 3 → ℝ) - fun _ => (1 / 2 : ℝ)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.sub continuous_const)
  exact ((hc.norm.inv₀ fun v => norm_ne_zero_iff.2 (cubeBoundary_ne v)).smul hc).subtype_mk _

/-- Central projection is a bijection onto the sphere. -/
theorem cubeToSphere_bijective : Function.Bijective cubeToSphere := by
  constructor
  · intro v w e
    have e' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) e
    simp only [cubeToSphere, WithLp.ofLp_smul] at e'
    set s := ‖WithLp.toLp 2 ((v : Fin 3 → ℝ) - fun _ => (1 / 2 : ℝ))‖⁻¹
    set t := ‖WithLp.toLp 2 ((w : Fin 3 → ℝ) - fun _ => (1 / 2 : ℝ))‖⁻¹
    have hs : 0 ≤ s := inv_nonneg.2 (norm_nonneg _)
    have ht : 0 ≤ t := inv_nonneg.2 (norm_nonneg _)
    have hst : s = t := by
      have h := congrArg (fun x : Fin 3 → ℝ => ‖x‖) e'
      simp only [norm_smul, mem_cubeBoundary_iff.1 v.2, mem_cubeBoundary_iff.1 w.2,
        Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at h
      linarith
    rw [hst] at e'
    have h0 : t ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (cubeBoundary_ne w))
    exact Subtype.ext (sub_left_injective (smul_right_injective _ h0 e'))
  · intro u
    have hu := mem_sphere_zero_iff_norm.1 u.2
    set x : Fin 3 → ℝ := WithLp.ofLp (u : EuclideanSpace ℝ (Fin 3)) with hx
    have hx0 : x ≠ 0 := fun h => by
      have : (u : EuclideanSpace ℝ (Fin 3)) = 0 := WithLp.ofLp_injective 2 (by rw [← hx, h]; rfl)
      rw [this, norm_zero] at hu
      exact zero_ne_one hu
    have hr : 0 < (2 * ‖x‖)⁻¹ := inv_pos.2 (mul_pos two_pos (norm_pos_iff.2 hx0))
    refine ⟨⟨(fun _ => (1 / 2 : ℝ)) + (2 * ‖x‖)⁻¹ • x, mem_cubeBoundary_iff.2 ?_⟩, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      field_simp [norm_ne_zero_iff.2 hx0]
    · refine Subtype.ext ?_
      simp only [cubeToSphere, add_sub_cancel_left, WithLp.toLp_smul, hx, WithLp.toLp_ofLp,
        norm_smul, hu, Real.norm_of_nonneg (hx ▸ hr).le, mul_one, smul_smul]
      rw [inv_mul_cancel₀ (hx ▸ hr).ne', one_smul]

/-- The boundary of the cube is the sphere of lines. -/
def cubeBoundaryHomeomorphLine : CubeBoundary ≃ₜ Line :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ cubeToSphere_bijective)
    continuous_cubeToSphere).trans lineHomeomorphSphere.symm

end Khovanov.SpringerFibre
