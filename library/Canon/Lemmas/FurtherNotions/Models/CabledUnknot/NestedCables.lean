/-
The cables of the great circle on nested round spheres.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.Twist.Handle.RimFraming
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.CuttingBall
import Canon.Models.StatementNotions.Shapes.LayerDiagrams

/-!
# Cables on nested spheres

The ball across nested round spheres cuts them along the parallels of the great circle: its sphere
crosses them along a cable.

## Main results

* `FurtherNotions.crosses_cable`: the sphere of the ball crosses the nested spheres along a cable.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Set
open Lasagna Lasagna.TubeNeck
open Knot.SphereTube (tube tubeFun)

noncomputable section

namespace FurtherNotions

variable {r δ κ : ℝ}

/-- The points of a disc are those on its sphere. -/
theorem nestPoint_mem_roundSphere_iff (hr : 0 < r) (hδ : δ ≠ 0) (hκ : κ ≠ 0) {q : ℂ × ℂ} {p : ℝ} :
    nestPoint r δ κ q ∈ roundSphere (nestRadius r δ p) ↔ q.2 = p := by
  have hn : nestPoint r δ κ q 3 = 0 → ‖nestPoint r δ κ q‖ = nestRadius r δ q.2.re := fun h => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (nestRadius_pos hr _ _).le, ← nestPoint_sq r δ κ q,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, h]
  constructor
  · rintro ⟨h, h3⟩
    rw [hn h3] at h
    refine Complex.ext ?_ ((mul_eq_zero.1 h3).resolve_left hκ)
    exact mul_left_cancel₀ hδ (Real.exp_injective (mul_left_cancel₀ hr.ne' h))
  · intro h
    have h3 : nestPoint r δ κ q 3 = 0 := by simp [nestPoint, h]
    exact ⟨(hn h3).trans (by rw [h, Complex.ofReal_re]), h3⟩

/-- Vectors of the sphere of a ball along a curve. -/
theorem tangentMap_sphereMap_of_curve (b : Ball (Manifold.Orientation.euclidean 4))
    {γ : ℝ → sphere (0 : Space) 1} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) {u : Space}
    (h : HasDerivAt (fun s => b.toFun (γ s)) u t) (c : ℝ) :
    tangentMap (𝓡 3) (𝓡 4) b.sphereMap ⟨γ t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)⟩ =
      ⟨b.toFun (γ t), c • u⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h1 := ((b.mdifferentiableAt_sphereMap (γ t)).hasMFDerivAt.comp t hγ.hasMFDerivAt).mfderiv
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (b.sphereMap ∘ γ) t (1 : ℝ) = u := by
    rw [mfderiv_eq_fderiv]
    exact h.hasFDerivAt.fderiv ▸ one_smul ℝ u
  show mfderiv (𝓡 3) (𝓡 4) b.sphereMap (γ t) (c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = c • u
  rw [map_smul, ← h2, h1]
  rfl

/-- The tube in the coordinates of the discs. -/
theorem coe_tube {w : ℂ} (hw : ‖w‖ ≤ 1) (t : ℝ) (i : Fin 1) :
    (tube 0 i (t, w) : Space) = discMap (Complex.exp (t * Complex.I), w) := by
  have h := discMap_polar hw (r := 1) (by norm_num) t
  rw [Complex.ofReal_one, one_mul, one_smul] at h
  exact h.symm

theorem nestPoint_real (r δ κ : ℝ) (z : ℂ) (p : ℝ) : nestPoint r δ κ (z, p) =
    (nestRadius r δ p * (discScale z)⁻¹) • !₂[z.re, z.im, 1, 0] := by
  ext i
  fin_cases i <;> simp [nestPoint]

theorem discScale_of_norm {z : ℂ} {s : ℝ} (h : ‖z‖ ^ 2 = s ^ 2) : discScale z = √(1 + s ^ 2) := by
  rw [discScale, h]

/-- The radial vector at the boundary of a disc. -/
theorem hasDerivAt_nestPoint_radial (r δ κ p θ : ℝ) :
    HasDerivAt (fun s : ℝ => nestPoint r δ κ (s * Complex.exp (θ * Complex.I), p))
      ((nestRadius r δ p * (√2)⁻¹ / 2) • !₂[Real.cos θ, Real.sin θ, -1, 0]) 1 := by
  have hsq : √(1 + (1 : ℝ) ^ 2) = √2 := by norm_num
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hf : HasDerivAt (fun s : ℝ => nestRadius r δ p * (√(1 + s ^ 2))⁻¹)
      (-(nestRadius r δ p * (√2)⁻¹ / 2)) 1 := by
    have h := ((((hasDerivAt_pow 2 (1 : ℝ)).const_add 1).sqrt (by norm_num)).inv
      (by rw [hsq]; exact h2)).const_mul (nestRadius r δ p)
    refine h.congr_deriv ?_
    rw [hsq, h22]
    norm_num
    field_simp
  have hg : HasDerivAt (fun s : ℝ => s • (!₂[Real.cos θ, Real.sin θ, 0, 0] : Space) +
      !₂[0, 0, 1, 0]) !₂[Real.cos θ, Real.sin θ, 0, 0] 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const _).add_const (!₂[0, 0, 1, 0] : Space)
  refine ((hf.smul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv
    ?_
  · show nestPoint r δ κ (s * Complex.exp (θ * Complex.I), p) = _
    rw [nestPoint_real, discScale_of_norm (s := s) (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs])]
    congr 1
    ext i
    fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [hsq]
    ext i
    fin_cases i <;> simp <;> ring

/-- The vector along the boundary of a disc. -/
theorem hasDerivAt_nestPoint_circle (r δ κ p d t : ℝ) :
    HasDerivAt (fun s : ℝ => nestPoint r δ κ (Complex.exp ((d * s : ℝ) * Complex.I), p))
      ((nestRadius r δ p * (√2)⁻¹ * d) • !₂[-Real.sin (d * t), Real.cos (d * t), 0, 0]) t := by
  have hc := (Real.hasDerivAt_cos (d * t)).comp t ((hasDerivAt_id t).const_mul d)
  have hs := (Real.hasDerivAt_sin (d * t)).comp t ((hasDerivAt_id t).const_mul d)
  refine (((((hc.smul_const (EuclideanSpace.single 0 1 : Space)).add
    (hs.smul_const (EuclideanSpace.single 1 1 : Space))).add_const
    (EuclideanSpace.single 2 1 : Space)).const_smul
      (nestRadius r δ p * (√2)⁻¹)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · show nestPoint r δ κ (Complex.exp ((d * s : ℝ) * Complex.I), p) = _
    rw [nestPoint_real, discScale_of_norm (s := 1) (by rw [Complex.norm_exp_ofReal_mul_I]),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_pow, one_add_one_eq_two]
    ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp <;> ring

/-- The vector across a disc. -/
theorem hasDerivAt_nestPoint_across (r δ κ : ℝ) (z : ℂ) (p : ℝ) :
    HasDerivAt (fun s : ℝ => nestPoint r δ κ (z, p + s * Complex.I))
      (κ • EuclideanSpace.single 3 1) 0 := by
  refine ((((hasDerivAt_id (0 : ℝ)).const_mul κ).smul_const
    (EuclideanSpace.single 3 1 : Space)).const_add (nestPoint r δ κ (z, p)) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (by rw [mul_one])
  ext i
  fin_cases i <;> simp [nestPoint]

/-- **The sphere of the ball crosses the nested spheres along a cable** of the great circle. -/
theorem crosses_cable (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (hr : 0 < r) (hδ : δ ≠ 0) (hκ : κ ≠ 0)
    {b : Ball (Manifold.Orientation.euclidean 4)}
    (hb : ∀ q, b.toFun (discMap q) = nestPoint r δ κ q) {S : Surface (𝓡 4) Space}
    (hc : S.carrier = ⋃ a : Strand c, roundSphere (nestRadius r δ a.point.re))
    (hn : S.normal = acrossField κ S.carrier)
    (hf : S.frames = ⋃ a : Strand c, roundFrames (nestRadius r δ a.point.re) a.direction) :
    S.Crosses b (cable (tube 0) c) := by
  have hp : ∀ a : Strand c, ((a.point.re : ℝ) : ℂ) = a.point := fun a =>
    Complex.ext rfl (Shape.point_im c a).symm
  have hp1 : ∀ a : Strand c, ‖a.point‖ < 1 := norm_point_lt_one
  have hd : ∀ a : Strand c, a.direction * a.direction = 1 := fun a => by
    rcases a.direction_eq with h | h <;> rw [h] <;> norm_num
  -- the strands in the ball
  have hs : ∀ (a : Strand c) (t : ℝ), b.toFun (strandCurve (tube 0) a t) =
      nestPoint r δ κ (Complex.exp ((a.direction * t : ℝ) * Complex.I), a.point) := fun a t => by
    rw [strandCurve, coe_tube (hp1 a).le, hb]
  have hmem : ∀ (a : Strand c) (t : ℝ), b.toFun (strandCurve (tube 0) a t) ∈ S.carrier :=
    fun a t => hc.symm.subset (mem_iUnion.2 ⟨a, by
      rw [hs, ← hp a]
      exact (nestPoint_mem_roundSphere_iff hr hδ hκ).2 rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.subset hy)
      have hx := discMap_discCoord (x : Space)
      have hx1 : ‖(x : Space)‖ = 1 := norm_eq_of_mem_sphere x
      set q := discCoord (x : Space)
      rw [show b.sphereMap x = nestPoint r δ κ q by rw [← hb, hx]; rfl,
        nestPoint_mem_roundSphere_iff hr hδ hκ, hp] at ha
      have hq : ‖q.2‖ ≤ 1 := ha ▸ (hp1 a).le
      have hq1 : ‖q.1‖ = 1 := by
        rcases lt_or_ge ‖q.1‖ 1 with h | h
        · exact absurd (hx1 ▸ hx ▸ norm_discMap_lt hq h) (lt_irrefl _)
        · rw [← norm_discMap hq (by linarith), hx, hx1]
      have he : q.1 = Complex.exp ((a.direction * (a.direction * q.1.arg) : ℝ) * Complex.I) := by
        rw [← mul_assoc, hd, one_mul]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q.1, hq1, Complex.ofReal_one, one_mul]
      refine ⟨x, ⟨⟨strandCurve (tube 0) a (a.direction * q.1.arg), _⟩,
        ⟨a, a.direction * q.1.arg, 1, one_pos, rfl⟩, Subtype.ext ?_⟩, rfl⟩
      rw [← hx, strandCurve, coe_tube (hp1 a).le, ← he, ← ha]
    · rintro ⟨_, ⟨_, ⟨a, t, u, -, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hmem a t, mem_range_self _⟩
  · rintro _ ⟨a, t, u, hu, rfl⟩
    set x := strandCurve (tube 0) a t with hx
    have hx1 : ‖(x : Space)‖ = 1 := norm_eq_of_mem_sphere x
    refine ⟨x, by rw [real_inner_self_eq_norm_sq, hx1]; norm_num, ?_⟩
    have h1 : mfderiv (𝓡 4) (𝓡 4) b.toFun x (x : Space) =
        (nestRadius r δ a.point.re * (√2)⁻¹ / 2) •
          !₂[Real.cos (a.direction * t), Real.sin (a.direction * t), -1, 0] := by
      have hb1 := (b.mdifferentiableAt_toFun (p := (1 : ℝ) • (x : Space)) (by
        rw [one_smul, mem_closedBall_zero_iff, hx1])).differentiableAt.hasFDerivAt
      have hd1 := hb1.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const (x : Space))
      rw [one_smul] at hd1
      rw [mfderiv_eq_fderiv]
      refine hd1.unique ((hasDerivAt_nestPoint_radial r δ κ a.point.re
        (a.direction * t)).congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
      rw [hp, ← hb, discMap_polar (hp1 a).le hs.le]
      rfl
    have h2 := tangentMap_sphereMap_of_curve b (γ := strandCurve (tube 0) a) (t := t)
      ((Knot.Tube.contMDiff_comp_curve (c₁ := fun t => a.direction * t) ((tube 0).contMDiff a.1)
        (contDiff_const.mul contDiff_id) contDiff_const).mdifferentiableAt (by simp))
      ((hasDerivAt_nestPoint_circle r δ κ a.point.re a.direction t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (hs a s).trans (by rw [hp]))) u
    rw [h2, hf]
    have hR := nestRadius_pos hr δ a.point.re
    have hX : b.toFun x = (nestRadius r δ a.point.re * (√2)⁻¹) •
        !₂[Real.cos (a.direction * t), Real.sin (a.direction * t), 1, 0] := by
      rw [hx, hs, ← hp a, nestPoint_real, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, discScale_of_norm (s := 1) (by
          rw [Complex.norm_exp_ofReal_mul_I]), one_pow, one_add_one_eq_two, hp]
    have hcs := Real.sin_sq_add_cos_sq (a.direction * t)
    refine mem_iUnion.2 ⟨a, b.toFun x, ?_, (nestRadius r δ a.point.re * (√2)⁻¹ / 2) •
      !₂[Real.cos (a.direction * t), Real.sin (a.direction * t), -1, 0], _, ?_, ?_, ?_, ?_, ?_,
      congrArg₂ Prod.mk (Bundle.TotalSpace.ext rfl (heq_of_eq h1)) rfl⟩
    · rw [hx, hs, ← hp a]
      exact (nestPoint_mem_roundSphere_iff hr hδ hκ).2 rfl
    · simp
    · simp
    · rw [hX, real_inner_smul_left, real_inner_smul_right]
      simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val]
      linear_combination (nestRadius r δ a.point.re * (√2)⁻¹ *
        (nestRadius r δ a.point.re * (√2)⁻¹ / 2)) * hcs
    · rw [hX, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val]
      ring
    · have e : a.direction * triple (b.toFun x) ((nestRadius r δ a.point.re * (√2)⁻¹ / 2) •
          !₂[Real.cos (a.direction * t), Real.sin (a.direction * t), -1, 0])
          (u • (nestRadius r δ a.point.re * (√2)⁻¹ * a.direction) •
            !₂[-Real.sin (a.direction * t), Real.cos (a.direction * t), 0, 0]) =
          (nestRadius r δ a.point.re * (√2)⁻¹) ^ 3 * u := by
        rw [hX]
        simp only [triple, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
        linear_combination ((nestRadius r δ a.point.re * (√2)⁻¹) ^ 3 * u) * hd a +
          ((nestRadius r δ a.point.re * (√2)⁻¹) ^ 3 * u * a.direction ^ 2) * hcs
      rw [e]
      positivity
  · rintro _ ⟨_, ⟨a, t, rfl⟩, rfl⟩
    have hc2 : ContDiff ℝ ∞ fun s : ℝ => a.point + s * Complex.I :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    have h0 : a.point + ((0 : ℝ) : ℂ) * Complex.I = a.point := by simp
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => tube 0 a.1 (t, a.point + s * Complex.I) :=
      Knot.Tube.contMDiff_comp_curve ((tube 0).contMDiff a.1) contDiff_const hc2
    have h2 := tangentMap_sphereMap_of_curve b (t := 0) (hγ.mdifferentiableAt (by simp))
      (u := κ • EuclideanSpace.single 3 1) ((hasDerivAt_nestPoint_across r δ κ
        (Complex.exp (t * Complex.I)) a.point.re).congr_of_eventuallyEq (by
          filter_upwards [hc2.continuous.norm.continuousAt.eventually_lt_const
            (show ‖a.point + ((0 : ℝ) : ℂ) * Complex.I‖ < 1 by rw [h0]; exact hp1 a)] with s hs
          rw [coe_tube (le_of_lt hs), hb, hp])) 1
    have h3 : (tube 0).parallelField a.point Complex.I a.1 t =
        ⟨tube 0 a.1 (t, a.point + ((0 : ℝ) : ℂ) * Complex.I), (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
          (fun s : ℝ => tube 0 a.1 (t, a.point + s * Complex.I)) 0 (1 : ℝ)⟩ := by
      have h4 : HasDerivAt (fun s : ℝ => a.point + s * Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add a.point
      have h5 := HasMFDerivAt.comp (0 : ℝ) (((tube 0).contMDiff a.1).mdifferentiableAt
        (by simp)).hasMFDerivAt ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t 0).prodMk
          (hasMFDerivAt_iff_hasFDerivAt.2 h4.hasFDerivAt))
      conv_lhs => rw [← h0]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      rw [one_smul]
      refine Eq.trans ?_ (congrArg (fun φ => φ (1 : ℝ)) h5.mfderiv).symm
      refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 a.1)
        (t, a.point + ((0 : ℝ) : ℂ) * Complex.I)) ?_
      exact Prod.ext rfl (one_smul ℝ Complex.I).symm
    rw [hn, h3, h2, one_smul]
    refine ⟨_, ?_, rfl⟩
    have := hmem a (a.direction * t)
    rwa [strandCurve, ← mul_assoc, hd, one_mul, ← h0] at this

end FurtherNotions

end
