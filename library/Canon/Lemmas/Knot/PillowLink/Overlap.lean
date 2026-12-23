/-
Closed curves between Schubert's normal form and the pillowcase.
-/
import Canon.Lemmas.Knot.PillowLink.Cover

/-!
# The overlap of the parts of the complement of Schubert's normal form

The lower part of the complement of Schubert's normal form meets the rest in the space between the
two copies of the pillowcase, less the wall over the two arcs beneath it.  Every closed curve of
this overlap is homotopic to a power of the curve half way between the two arcs.

## Main definitions and results

* `Knot.PillowLink.core Γ`: the curve half way between the arcs.
* `Knot.PillowLink.exists_homotopic_core`
-/

open Real Set Metric Function Knot.TwoBridgeCover Homeomorph.SphereCone
open scoped unitInterval

noncomputable section

namespace Knot.PillowLink

variable {Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- The direction of a continuous nonzero function is continuous. -/
theorem continuous_dir {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : T → E} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    Continuous fun t => dir (f t) (h0 t) :=
  ((hf.norm.inv₀ fun t => norm_ne_zero_iff.2 (h0 t)).smul hf).subtype_mk _

/-- The point beneath a point of the equator. -/
theorem shadow_equator (ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    shadow (equator ω) = √2 • ω.1 := congrArg (√2 • ·) (eq_vec ω.1).symm

/-- The points of the equator on the wall. -/
theorem equator_mem_wall_iff {ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} : equator ω ∈ wall Γ ↔
    (Γ.symm ω).1 2 = 0 ∧ (Γ.symm ω).1 0 ^ 2 ≤ (Γ.symm ω).1 1 ^ 2 := by
  simp only [wall, mem_ofPred_eq, shadow_equator, cone_smul _ (sqrt_pos.2 zero_lt_two),
    cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 ω.2), PiLp.smul_apply, smul_eq_mul, mul_pow,
    sq_sqrt zero_le_two]
  simp

/-- On the equator only the corners are not between the two pillowcases. -/
theorem one_lt_gauge_of_notMem_wall (hΓ : MapsTo Γ.symm corners corners)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : equator ω ∉ wall Γ) :
    1 < gauge (shadow (equator ω)) := by
  by_contra! hg
  obtain ⟨g0, g1, g2⟩ := (gauge_le_one_iff _).1 hg
  obtain ⟨h0, h1, h2⟩ := shadow_sq (equator ω)
  have hs := norm_sq_eq ω.1
  rw [mem_sphere_zero_iff_norm.1 ω.2] at hs
  rw [h0, show (equator ω).1 0 = ω.1 0 from rfl] at g0
  rw [h1, show (equator ω).1 1 = ω.1 1 from rfl] at g1
  rw [h0, h1, h2, show (equator ω).1 0 = ω.1 0 from rfl, show (equator ω).1 1 = ω.1 1 from rfl,
    show (equator ω).1 3 = ω.1 2 from rfl] at g2
  have hc : ω ∈ corners := ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith), by nlinarith, by
    nlinarith⟩
  obtain ⟨c2, c0, c1⟩ := hΓ hc
  exact h (equator_mem_wall_iff.2 ⟨c2, by rw [c0, c1]⟩)

/-- The curve around the middle of the pillowcase, on the equator, carried over by `Γ`. -/
def core (Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  equator (Γ (pillow (w, Circle.exp (π * 2⁻¹))))

/-- The equator depends continuously on the direction. -/
theorem continuous_equator : Continuous equator := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have h : ∀ i : Fin 3, Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 i :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val
  fin_cases i
  exacts [h 0, h 1, continuous_const, h 2]

/-- The middle curve of the pillowcase is a great circle. -/
theorem coe_pillow_core (w : Circle) : (pillow (w, Circle.exp (π * 2⁻¹))).1 =
    vec (w : ℂ).re 0 (w : ℂ).im := by
  have e : pillowVec w (Circle.exp (π * 2⁻¹)) = vec (w : ℂ).re 0 (w : ℂ).im := by
    have h1 : cos (π * 2⁻¹) = 0 := by rw [← div_eq_mul_inv, cos_pi_div_two]
    have h2 : sin (π * 2⁻¹) = 1 := by rw [← div_eq_mul_inv, sin_pi_div_two]
    simp only [pillowVec, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      h1, h2, mul_one]
  have hn : ‖pillowVec w (Circle.exp (π * 2⁻¹))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e, norm_sq_eq]
    have := circle_re_sq_add_im_sq w
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
    linarith
  rw [coe_pillow]
  change ‖pillowVec w (Circle.exp (π * 2⁻¹))‖⁻¹ • pillowVec w (Circle.exp (π * 2⁻¹)) = _
  rw [hn, inv_one, one_smul, e]

/-- The middle curve lies in the overlap. -/
theorem core_mem (hΓ : MapsTo Γ.symm corners corners) (w : Circle) :
    core Γ w ∉ wall Γ ∧ 1 < gauge (shadow (core Γ w)) := by
  have h : core Γ w ∉ wall Γ := fun h => by
    obtain ⟨h2, h0⟩ := equator_mem_wall_iff.1 h
    rw [Γ.symm_apply_apply, coe_pillow_core] at h2 h0
    have := circle_re_sq_add_im_sq w
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two] at h2 h0
    rw [h2] at this
    linarith
  exact ⟨h, one_lt_gauge_of_notMem_wall hΓ h⟩

/-- **Closed curves in the overlap** are homotopic to powers of the middle curve. -/
theorem exists_homotopic_core (hΓ : MapsTo Γ.symm corners corners)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : {z | z ∉ wall Γ ∧ 1 < gauge (shadow z)} ⊆ U) (c : C(Circle, U))
    (hc : ∀ w, (c w).1 = core Γ w) (γ : C(Circle, U))
    (hγ : ∀ w, (γ w).1 ∉ wall Γ ∧ 1 < gauge (shadow (γ w).1)) :
    ∃ β : C(Circle, Circle), γ.Homotopic (c.comp β) := by
  have hz : ∀ i : Fin 4, Continuous fun w => (γ w).1.1 i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous))
  -- down to the equator
  have hv0 : ∀ w, vec ((γ w).1.1 0) ((γ w).1.1 1) ((γ w).1.1 3) ≠ 0 := fun w h => by
    have h1 := (hγ w).2
    rw [shadow, h, smul_zero] at h1
    simp [TwoBridgeCover.gauge, gaugeSq] at h1
    linarith
  let x : I × Circle → EuclideanSpace ℝ (Fin 4) := fun p =>
    !₂[(γ p.2).1.1 0, (γ p.2).1.1 1, (1 - p.1) * (γ p.2).1.1 2, (γ p.2).1.1 3]
  have hxc : Continuous x := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [(hz 0).comp continuous_snd, (hz 1).comp continuous_snd,
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((hz 2).comp continuous_snd), (hz 3).comp continuous_snd]
  have hx0 : ∀ p, x p ≠ 0 := fun p h => hv0 p.2 (by
    have e : ∀ i, x p i = 0 := fun i => by rw [h]; rfl
    ext i
    fin_cases i
    exacts [e 0, e 1, e 3])
  have hxs : ∀ p, shadow (dir (x p) (hx0 p)) = ‖x p‖⁻¹ • shadow (γ p.2).1 := fun p => by
    ext i
    fin_cases i <;> simp [shadow, dir, x] <;> ring
  have hx1 : ∀ p, ‖x p‖ ≤ 1 := fun p => by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sq_vec_four, one_pow,
      ← sum_sq_eq_one (γ p.2).1]
    have h1 : ((1 - p.1) * (γ p.2).1.1 2) ^ 2 ≤ (γ p.2).1.1 2 ^ 2 := by
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      nlinarith [p.1.2.1, p.1.2.2]
    change (γ p.2).1.1 0 ^ 2 + (γ p.2).1.1 1 ^ 2 + ((1 - p.1) * (γ p.2).1.1 2) ^ 2 +
      (γ p.2).1.1 3 ^ 2 ≤ _
    linarith
  have hxU : ∀ p, dir (x p) (hx0 p) ∉ wall Γ ∧ 1 < gauge (shadow (dir (x p) (hx0 p))) := fun p => by
    have hn := norm_pos_iff.2 (hx0 p)
    refine ⟨fun h => (hγ p.2).1 ((mem_wall_iff_of_smul (inv_pos.2 hn) (hxs p)).1 h), ?_⟩
    rw [hxs, gauge_smul (inv_pos.2 hn).le]
    exact (hγ p.2).2.trans_le (le_mul_of_one_le_left (TwoBridgeCover.gauge_nonneg _)
      (one_le_inv_iff₀.2 ⟨hn, hx1 p⟩))
  have hF1 : Continuous fun p => (⟨dir (x p) (hx0 p), hU (hxU p)⟩ : U) :=
    (continuous_dir hxc hx0).subtype_mk _
  have hxγ : ∀ w, dir (x (0, w)) (hx0 _) = (γ w).1 := fun w => by
    have e : x (0, w) = (γ w).1.1 := by
      ext i
      fin_cases i <;> simp [x]
    refine Subtype.ext ?_
    simp only [dir, e, mem_sphere_zero_iff_norm.1 (γ w).1.2, inv_one, one_smul]
  -- around the wall
  let v : Circle → EuclideanSpace ℝ (Fin 3) := fun w =>
    vec ((γ w).1.1 0) ((γ w).1.1 1) ((γ w).1.1 3)
  have hvc : Continuous v := continuous_vec (hz 0) (hz 1) (hz 3)
  have hxv : ∀ w, dir (x (1, w)) (hx0 _) = equator (dir (v w) (hv0 w)) := fun w => by
    have e : ‖x (1, w)‖ = ‖v w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec_four, norm_sq_eq]
      simp [x, v]
    refine Subtype.ext ?_
    ext i
    fin_cases i
    exacts [congrArg (·⁻¹ * (γ w).1.1 0) e, congrArg (·⁻¹ * (γ w).1.1 1) e,
      by simp [dir, equator, x], congrArg (·⁻¹ * (γ w).1.1 3) e]
  let η : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => Γ.symm (dir (v w) (hv0 w))
  have hηc : Continuous η := Γ.symm.continuous.comp (continuous_dir hvc hv0)
  have hη : ∀ w, ¬((η w).1 2 = 0 ∧ (η w).1 0 ^ 2 ≤ (η w).1 1 ^ 2) := fun w h =>
    (hxU (1, w)).1 (hxv w ▸ equator_mem_wall_iff.2 h)
  have hηi : ∀ i : Fin 3, Continuous fun w => (η w).1 i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_subtype_val.comp hηc)
  let y : I × Circle → EuclideanSpace ℝ (Fin 3) := fun p =>
    vec ((η p.2).1 0) ((1 - p.1) * (η p.2).1 1) ((η p.2).1 2)
  have hyc : Continuous y := continuous_vec ((hηi 0).comp continuous_snd)
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((hηi 1).comp continuous_snd)) ((hηi 2).comp continuous_snd)
  have hy : ∀ p, ¬(y p 2 = 0 ∧ y p 0 ^ 2 ≤ y p 1 ^ 2) := fun p h => by
    refine hη p.2 ⟨h.1, h.2.trans ?_⟩
    change ((1 - p.1) * (η p.2).1 1) ^ 2 ≤ _
    rw [mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    nlinarith [p.1.2.1, p.1.2.2]
  have hy0 : ∀ p, y p ≠ 0 := fun p h => hy p (by rw [h]; simp)
  have hyw : ∀ p, equator (Γ (dir (y p) (hy0 p))) ∉ wall Γ := fun p h => by
    obtain ⟨h2, h1⟩ := equator_mem_wall_iff.1 h
    have hn := inv_pos.2 (norm_pos_iff.2 (hy0 p))
    rw [Γ.symm_apply_apply] at h2 h1
    simp only [dir, PiLp.smul_apply, smul_eq_mul, mul_pow] at h2 h1
    exact hy p ⟨(mul_eq_zero.1 h2).resolve_left hn.ne', le_of_mul_le_mul_left h1 (by positivity)⟩
  have hF2 : Continuous fun p => (⟨equator (Γ (dir (y p) (hy0 p))),
      hU ⟨hyw p, one_lt_gauge_of_notMem_wall hΓ (hyw p)⟩⟩ : U) :=
    (continuous_equator.comp (Γ.continuous.comp (continuous_dir hyc hy0))).subtype_mk _
  have hβ : ∀ w, (dir (y (1, w)) (hy0 _)).1 1 = 0 := fun w => by simp [dir, y]
  have hβn : ∀ w, (⟨(dir (y (1, w)) (hy0 _)).1 0, (dir (y (1, w)) (hy0 _)).1 2⟩ : ℂ) ∈
      Submonoid.unitSphere ℂ := fun w => by
    have h := norm_sq_eq (dir (y (1, w)) (hy0 _)).1
    rw [mem_sphere_zero_iff_norm.1 (dir (y (1, w)) (hy0 _)).2, hβ] at h
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  have hyi : ∀ i : Fin 3, Continuous fun w : Circle => (dir (y (1, w)) (hy0 _)).1 i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_subtype_val.comp
      ((continuous_dir hyc hy0).comp (Continuous.prodMk_right 1)))
  let β : C(Circle, Circle) := ⟨fun w => ⟨_, hβn w⟩, by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp ((hyi 0).prodMk (hyi 2))⟩
  refine ⟨β, .trans (g := ⟨_, hF1.comp (Continuous.prodMk_right 1)⟩)
    ⟨⟨⟨_, hF1⟩, fun w => Subtype.ext (hxγ w), fun w => rfl⟩⟩
    ⟨⟨⟨_, hF2⟩, fun w => Subtype.ext ?_, fun w => Subtype.ext ?_⟩⟩⟩
  · have e : dir (y (0, w)) (hy0 _) = η w := by
      have e : y (0, w) = (η w).1 := by
        ext i
        fin_cases i <;> simp [y]
      refine Subtype.ext ?_
      simp only [dir, e, mem_sphere_zero_iff_norm.1 (η w).2, inv_one, one_smul]
    exact (congrArg (fun ω => equator (Γ ω)) e).trans ((congrArg equator
      (Γ.apply_symm_apply _)).trans (hxv w).symm)
  · refine (congrArg (fun ω => equator (Γ ω)) (Subtype.ext ?_)).trans (hc (β w)).symm
    rw [coe_pillow_core]
    ext i
    fin_cases i
    exacts [rfl, hβ w, rfl]

end Knot.PillowLink
