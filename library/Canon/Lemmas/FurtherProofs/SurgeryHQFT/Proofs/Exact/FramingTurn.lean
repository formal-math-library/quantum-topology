/-
The twist against the vertical read in the coordinates of a drawn arc.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.DrawnArc
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.LineModel
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Twist

/-!
# Twists in the coordinates of a drawn arc

In the coordinates of a drawn arc the vertical is the framing direction and the differential
shears the cross-sections by a positive amount, so a field has as many turns against the vertical
as its part in the cross-section has about the middle line.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.isTurnNumber_section_of_isTurnNumber`: the turn number there.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

/-- A shear with positive scales does not change a number of turns. -/
theorem IsTurnNumber.of_shear {a b c x y : ℝ → ℝ} {m : ℤ}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (hx : ContinuousOn x (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (ha0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a t)
    (hc0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t) (hy0 : y 0 = 0) (hy1 : y 1 = 0) (hx0 : 0 < x 0)
    (hx1 : 0 < x 1) (h : IsTurnNumber (fun t => ⟨a t * x t + b t * y t, c t * y t⟩) m) :
    IsTurnNumber (fun t => ⟨x t, y t⟩) m := by
  set Z : ℝ → ℝ → ℂ := fun u t =>
    ⟨((1 - u) * a t + u) * x t + (1 - u) * b t * y t, ((1 - u) * c t + u) * y t⟩ with hZ
  have hcomb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {p : ℝ}, 0 < p → 0 < (1 - u) * p + u := fun u hu p hp => by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]; simpa using hp
    · have := mul_nonneg (sub_nonneg.2 hu.2) hp.le
      linarith
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Z u t ≠ 0 := fun u hu t ht e => by
    have hy' : y t = 0 := (mul_eq_zero.1 (congrArg Complex.im e)).resolve_left
      (hcomb u hu (hc0 t ht)).ne'
    have hx' : x t = 0 := by
      have := congrArg Complex.re e
      simp only [Z, hy', mul_zero, add_zero, Complex.zero_re, mul_eq_zero] at this
      exact this.resolve_left (hcomb u hu (ha0 t ht)).ne'
    exact h.ne_zero ht (Complex.ext (by simp [hx', hy']) (by simp [hy']))
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, y t = 0 → 0 < x t → ∀ u ∈ Icc (0 : ℝ) 1,
      (‖Z u t‖ : ℂ) = Z u t := fun t ht h0 hpos u hu => by
    have e : Z u t = ((((1 - u) * a t + u) * x t : ℝ) : ℂ) := Complex.ext (by simp [Z, h0]) (by
      simp [Z, h0])
    rw [e, Complex.norm_real, Real.norm_of_nonneg (mul_pos (hcomb u hu (ha0 t ht)) hpos).le]
  have hc2 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) →
      ContinuousOn (fun p : ℝ × ℝ => f p.2) (Icc 0 1 ×ˢ Icc 0 1) := fun hf =>
    hf.comp continuousOn_snd fun p hp => hp.2
  have hcont : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have e : (fun p : ℝ × ℝ => Z p.1 p.2) = fun p => Complex.equivRealProdCLM.symm
        (((1 - p.1) * a p.2 + p.1) * x p.2 + (1 - p.1) * b p.2 * y p.2,
          ((1 - p.1) * c p.2 + p.1) * y p.2) :=
      funext fun p => by apply Complex.ext <;> simp [Z, Complex.equivRealProdCLM_symm_apply]
    rw [e]
    have hf : ContinuousOn (fun p : ℝ × ℝ => p.1) (Icc 0 1 ×ˢ Icc 0 1) := continuousOn_fst
    have h1 : ContinuousOn (fun p : ℝ × ℝ => 1 - p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
      continuousOn_const.sub hf
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((((h1.mul (hc2 ha)).add hf).mul (hc2 hx)).add ((h1.mul (hc2 hb)).mul (hc2 hy))).prodMk
        (((h1.mul (hc2 hc)).add hf).mul (hc2 hy)))
  have hres := IsTurnNumber.of_homotopy hcont hne
    (hend 0 (by norm_num) hy0 hx0) (hend 1 (by norm_num) hy1 hx1)
    (h.congr (fun _ _ => one_pos) fun t _ => by apply Complex.ext <;> simp [Z])
  exact hres.congr (fun _ _ => one_pos) fun t _ => by apply Complex.ext <;> simp [Z]

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n)

/-- The coordinates of a drawn arc are orthogonal to the middle line up to a shift along it. -/
theorem fderiv_drawnArc_apply (r : ℕ) (t : ℝ) (u : ℝ × ℝ × ℝ) :
    fderiv ℝ (drawnArc w k r) (midLine t) u =
      u.2.1 • deriv (fun s => drawnArc w k r (midLine s)) t +
        (-(u.1 / 4)) • !₂[Real.cos (drawnAngle r (1 - t)), Real.sin (drawnAngle r (1 - t)), 0] +
        (u.2.2 / 8) • EuclideanSpace.single 2 1 := by
  have hd := ((contDiff_drawnArc w k r).differentiable (by simp) (midLine t)).hasFDerivAt
  have ey : fderiv ℝ (drawnArc w k r) (midLine t) (0, 1, 0) =
      deriv (fun s => drawnArc w k r (midLine s)) t :=
    (hd.comp_hasDerivAt t (hasDerivAt_midLine_comp (hasDerivAt_id t))).deriv.symm
  set θ := drawnAngle r (1 - t) with hθ
  set p := drawnPoint w k θ with hp
  have ex : fderiv ℝ (drawnArc w k r) (midLine t) (1, 0, 0) =
      (-(1 / 4 : ℝ)) • !₂[Real.cos θ, Real.sin θ, 0] := by
    have h1 : HasDerivAt (fun s : ℝ => ((1 / 2 + s, t, 0) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add _).prodMk
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have h2 : HasFDerivAt (drawnArc w k r) (fderiv ℝ (drawnArc w k r) (midLine t))
        ((1 / 2 + 0, t, 0) : ℝ × ℝ × ℝ) := by simpa [midLine] using hd
    refine (h2.comp_hasDerivAt (0 : ℝ) h1).unique ?_
    have e : (drawnArc w k r ∘ fun s : ℝ => ((1 / 2 + s, t, 0) : ℝ × ℝ × ℝ)) = fun s =>
        (-(s / 4)) • !₂[Real.cos θ, Real.sin θ, 0] + cyl ((n : ℝ) - p.re, -p.im) θ :=
      funext fun s => by
        ext i
        fin_cases i <;>
          simp [drawnArc_eq_cyl, cyl_apply_zero, cyl_apply_one, cyl_apply_two, ← hθ, ← hp] <;> ring
    rw [e]
    exact ((((hasDerivAt_id' (0 : ℝ)).div_const 4).neg).smul_const _).add_const _
  have ez : fderiv ℝ (drawnArc w k r) (midLine t) (0, 0, 1) =
      (1 / 8 : ℝ) • EuclideanSpace.single 2 1 := by
    have h1 : HasDerivAt (fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' 0))
    refine (HasFDerivAt.comp_hasDerivAt (l := drawnArc w k r) (0 : ℝ) hd h1).unique ?_
    have e : (drawnArc w k r ∘ fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ)) = fun z =>
        (z / 8) • EuclideanSpace.single 2 1 + cyl ((n : ℝ) - p.re, -p.im) θ :=
      funext fun s => by
        ext i
        fin_cases i <;>
          simp [drawnArc_eq_cyl, cyl_apply_zero, cyl_apply_one, cyl_apply_two, ← hθ, ← hp]
        ring
    rw [e]
    exact (((hasDerivAt_id' (0 : ℝ)).div_const 8).smul_const _).add_const _
  have hu : u = u.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) + u.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      u.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_add, map_smul, map_smul, map_smul, ex, ey, ez, smul_smul, smul_smul]
  ring_nf

/-- The middle line of a drawn arc runs against the angle. -/
theorem deriv_drawnArc_angular {r : ℕ} (hr : 0 < r) (t : ℝ) :
    0 < Real.sin (drawnAngle r (1 - t)) * deriv (fun s => drawnArc w k r (midLine s)) t 0 -
      Real.cos (drawnAngle r (1 - t)) * deriv (fun s => drawnArc w k r (midLine s)) t 1 := by
  set γ := fun s => drawnArc w k r (midLine s)
  set θ := fun s : ℝ => drawnAngle r (1 - s)
  set ρ := fun s : ℝ => (n : ℝ) - (drawnPoint w k (θ s)).re
  have hθ : HasDerivAt θ (deriv (drawnAngle r) (1 - t) * -1) t :=
    (((contDiff_drawnAngle r).differentiable (by simp)) _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub 1)
  have hρ : HasDerivAt ρ (deriv ρ t) t := by
    refine DifferentiableAt.hasDerivAt ?_
    exact (Complex.reCLM.differentiableAt.comp t
      (((contDiff_drawnPoint w k).differentiable (by simp) _).comp t hθ.differentiableAt)).const_sub _
  have hγ : DifferentiableAt ℝ γ t :=
    ((contDiff_drawnArc w k r).differentiable (by simp) _).comp t
      (hasDerivAt_midLine_comp (hasDerivAt_id t)).differentiableAt
  have e0 : (fun s => γ s 0) = fun s => ρ s * Real.cos (θ s) := funext fun s => by
    simp [γ, midLine, drawnArc_eq_cyl, cyl_apply_zero, ρ, θ]
  have e1 : (fun s => γ s 1) = fun s => ρ s * Real.sin (θ s) := funext fun s => by
    simp [γ, midLine, drawnArc_eq_cyl, cyl_apply_one, ρ, θ]
  have d0 : deriv γ t 0 = _ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).unique
      ((hρ.mul ((Real.hasDerivAt_cos _).comp t hθ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congrFun e0 s))
  have d1 : deriv γ t 1 = _ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).unique
      ((hρ.mul ((Real.hasDerivAt_sin _).comp t hθ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => congrFun e1 s))
  show 0 < Real.sin (θ t) * deriv γ t 0 - Real.cos (θ t) * deriv γ t 1
  rw [d0, d1]
  have key : 0 < ρ t * deriv (drawnAngle r) (1 - t) :=
    mul_pos (by linarith [(drawnPoint_re_mem w k (θ t)).2]) (deriv_drawnAngle_pos hr _)
  have := Real.sin_sq_add_cos_sq (θ t)
  simp only [Function.comp]
  nlinarith

/-- **The turn number in the coordinates of a drawn arc.** -/
theorem isTurnNumber_section_of_isTurnNumber {r : ℕ} (hr : 0 < r) {σ s : ℝ → ℝ}
    {u : ℝ → ℝ × ℝ × ℝ} {m : ℤ} (hσ : ContinuousOn σ (Icc 0 1)) (hs : ContinuousOn s (Icc 0 1))
    (hu : ContinuousOn u (Icc 0 1)) (hs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < s t)
    (hu0 : u 0 = (0, 0, 1)) (hu1 : u 1 = (0, 0, 1))
    (h : IsTurnNumber (fun t => normalCoord
      (s t • deriv (fun x => drawnArc w k r (midLine x)) (σ t)) (EuclideanSpace.single 2 1)
      (fderiv ℝ (drawnArc w k r) (midLine (σ t)) (u t))) m) :
    IsTurnNumber (fun t => ⟨(u t).2.2, (u t).1⟩) m := by
  set γ := fun x => drawnArc w k r (midLine x)
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_drawnArc w k r).comp (by unfold midLine; fun_prop)
  have hd : ∀ i : Fin 3, ContinuousOn (fun t => deriv γ (σ t) i) (Icc 0 1) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hγ.continuous_deriv (by simp))).comp_continuousOn hσ
  have hθc : ContinuousOn (fun t => drawnAngle r (1 - σ t)) (Icc 0 1) :=
    (contDiff_drawnAngle r).continuous.comp_continuousOn (continuousOn_const.sub hσ)
  have hcos := Real.continuous_cos.comp_continuousOn hθc
  have hsin := Real.continuous_sin.comp_continuousOn hθc
  have := hd 0; have := hd 1; have := hd 2
  refine IsTurnNumber.of_shear
    (a := fun t => s t ^ 2 / 8 * (deriv γ (σ t) 0 ^ 2 + deriv γ (σ t) 1 ^ 2))
    (b := fun t => s t ^ 2 / 4 * deriv γ (σ t) 2 *
      (Real.cos (drawnAngle r (1 - σ t)) * deriv γ (σ t) 0 +
        Real.sin (drawnAngle r (1 - σ t)) * deriv γ (σ t) 1))
    (c := fun t => s t / 4 * (Real.sin (drawnAngle r (1 - σ t)) * deriv γ (σ t) 0 -
      Real.cos (drawnAngle r (1 - σ t)) * deriv γ (σ t) 1))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t ht => ?_) (fun t ht => mul_pos (by linarith [hs0 t ht])
      (deriv_drawnArc_angular w k hr _))
    (by simp [hu0]) (by simp [hu1]) (by simp [hu0]) (by simp [hu1]) ?_
  · refine mul_pos (div_pos (pow_pos (hs0 t ht) 2) (by norm_num)) ?_
    by_contra hle
    have e0 : deriv γ (σ t) 0 = 0 := by
      nlinarith [sq_nonneg (deriv γ (σ t) 0), sq_nonneg (deriv γ (σ t) 1)]
    have e1 : deriv γ (σ t) 1 = 0 := by
      nlinarith [sq_nonneg (deriv γ (σ t) 0), sq_nonneg (deriv γ (σ t) 1)]
    have hang := deriv_drawnArc_angular w k hr (σ t)
    rw [e0, e1] at hang
    simp at hang
  · refine h.congr (fun _ _ => one_pos) fun t _ => ?_
    rw [Complex.ofReal_one, one_mul, fderiv_drawnArc_apply]
    apply Complex.ext <;> simp [normalCoord, Knot.inner_eq_three, Knot.cross, γ] <;> ring

end FieldTheoryResults.SurgeryHQFT.Exact

end
