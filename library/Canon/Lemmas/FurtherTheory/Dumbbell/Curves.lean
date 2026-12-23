/-
Closed curves in the plane that cross the cells of a dumbbell, given as graphs over an interval.
-/
import Canon.Lemmas.Skein.StripGraph.PlaneRing

/-!
# Curves round the holes of a dumbbell

A function `Q` positive on the line and an interval `[a, b]` give the closed curve of the points
`(x, y)` with `a ≤ x ≤ b` and `y ^ 2 = (x - a) (b - x) Q x`.  It is a smooth simple closed curve,
its vertical band is a framed link, and in the plane the class of the band is the loop value times
the empty link.  Three such curves are the states of the dumbbell with loops coloured one and stick
coloured two.

## Main results

* `FurtherTheory.Dumbbell.exists_framedLink_oval`: the vertical band over a curve is a framed link.
* `FurtherTheory.Dumbbell.mk_oval`: its class is the loop value times the empty link.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheory.Dumbbell

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed curve `y ^ 2 = (x - a) (b - x) Q x` over `[a, b]`. -/
def oval (a b : ℝ) (Q : ℝ → ℝ) : Set Plane :=
  {p | p 0 ∈ Icc a b ∧ p 1 ^ 2 = (p 0 - a) * (b - p 0) * Q (p 0)}

variable {a b : ℝ} {Q : ℝ → ℝ}

/-- The curve as a function of the parameter. -/
def loop (a b : ℝ) (Q : ℝ → ℝ) (t : ℝ) : Plane :=
  let x := (a + b) / 2 + (b - a) / 2 * Real.cos (2 * Real.pi * t)
  !₂[x, (b - a) / 2 * Real.sin (2 * Real.pi * t) * Real.sqrt (Q x)]

/-- The parametrisation covers exactly the curve. -/
theorem range_loop (hab : a < b) (hQ : ∀ x, 0 < Q x) : range (loop a b Q) = oval a b Q := by
  have hπ := Real.two_pi_pos
  have hr : (0 : ℝ) < (b - a) / 2 := by linarith
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have hc := Real.neg_one_le_cos (2 * Real.pi * t)
    have hc' := Real.cos_le_one (2 * Real.pi * t)
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [loop]
    · nlinarith
    · nlinarith
    · rw [mul_pow, mul_pow, Real.sq_sqrt (hQ _).le, Real.sin_sq]
      ring
  · rintro ⟨hx, hy⟩
    set c := (p 0 - (a + b) / 2) / ((b - a) / 2) with hc
    set d := p 1 / ((b - a) / 2 * Real.sqrt (Q (p 0))) with hd
    have hs : (0 : ℝ) < Real.sqrt (Q (p 0)) := Real.sqrt_pos.2 (hQ _)
    have hcd : c ^ 2 + d ^ 2 = 1 := by
      have hba : b - a ≠ 0 := by linarith
      rw [hc, hd, div_pow (p 0 - _), div_pow (p 1), hy, mul_pow, Real.sq_sqrt (hQ _).le]
      field_simp [(hQ (p 0)).ne']
      ring
    obtain ⟨θ, hθc, hθd⟩ : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = d := by
      refine ⟨Complex.arg ⟨c, d⟩, ?_, ?_⟩
      · rw [Complex.cos_arg (fun h => by simp [Complex.ext_iff] at h; simp [h.1, h.2] at hcd)]
        rw [show ‖(⟨c, d⟩ : ℂ)‖ = 1 by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
          nlinarith]
        simp
      · rw [Complex.sin_arg, show ‖(⟨c, d⟩ : ℂ)‖ = 1 by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
          nlinarith]
        simp
    refine ⟨θ / (2 * Real.pi), ?_⟩
    have ht : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ _ hπ.ne'
    ext i
    have hba : b - a ≠ 0 := by linarith
    have hx' : (a + b) / 2 + (b - a) / 2 * c = p 0 := by
      rw [hc, mul_div_cancel₀ _ hr.ne']
      ring
    fin_cases i <;> simp [loop, ht, hθc, hθd]
    · exact hx'
    ·       rw [hx', hd]; field_simp

/-- The parametrisation is smooth, periodic and regular, and injective up to the period. -/
theorem loop_spec (hab : a < b) (hQ : ∀ x, 0 < Q x) (hQs : ContDiff ℝ ∞ Q) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (loop a b Q) ∧ Function.Periodic (loop a b Q) 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loop a b Q) t ≠ 0) ∧
      ∀ t t', loop a b Q t = loop a b Q t' → ∃ k : ℤ, t' = t + k := by
  have hπ := Real.two_pi_pos
  have hr : (0 : ℝ) < (b - a) / 2 := by linarith
  have hx : ContDiff ℝ ∞ fun t : ℝ => (a + b) / 2 + (b - a) / 2 * Real.cos (2 * Real.pi * t) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hy : ContDiff ℝ ∞ fun t : ℝ => (b - a) / 2 * Real.sin (2 * Real.pi * t) *
      Real.sqrt (Q ((a + b) / 2 + (b - a) / 2 * Real.cos (2 * Real.pi * t))) :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul
      ((hQs.comp hx).sqrt fun t => (hQ _).ne')
  have hsm : ContDiff ℝ ∞ (loop a b Q) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [loop] <;> assumption
  refine ⟨hsm.contMDiff, fun t => ?_, fun t h0 => ?_, fun t t' h => ?_⟩
  · simp [loop, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · rw [mfderiv_eq_fderiv] at h0
    have hd := (hsm.differentiable (by simp) t).hasFDerivAt
    rw [h0] at hd
    have hd' := hd.hasDerivAt
    have hp : ∀ i : Fin 2, HasDerivAt (fun s => loop a b Q s i) 0 t := fun i => by
      have := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp t hd).hasDerivAt
      exact this.congr_deriv (map_zero (EuclideanSpace.proj i : Plane →L[ℝ] ℝ))
    have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hx1 : HasDerivAt (fun s => loop a b Q s 0)
        ((b - a) / 2 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
      simpa [loop] using (hl.cos.const_mul ((b - a) / 2)).const_add ((a + b) / 2)
    have hsin : Real.sin (2 * Real.pi * t) = 0 := by
      have := hx1.unique (hp 0)
      simpa [hr.ne', hπ.ne', Real.pi_ne_zero] using this
    have hq : HasDerivAt (fun s : ℝ =>
        Real.sqrt (Q ((a + b) / 2 + (b - a) / 2 * Real.cos (2 * Real.pi * s))))
        (deriv (fun s : ℝ =>
          Real.sqrt (Q ((a + b) / 2 + (b - a) / 2 * Real.cos (2 * Real.pi * s)))) t) t :=
      (((hQs.comp hx).sqrt fun s => (hQ _).ne').differentiable (by simp) t).hasDerivAt
    have hy1 := (hl.sin.const_mul ((b - a) / 2)).mul hq
    have h1 := hy1.unique (hp 1)
    rw [hsin] at h1
    have hcos : Real.cos (2 * Real.pi * t) = 0 := by
      simpa [hr.ne', hπ.ne', Real.pi_ne_zero, (Real.sqrt_pos.2 (hQ _)).ne'] using h1
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [hsin, hcos] at this
  · have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp [loop, hr.ne'] at h0 h1
    have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') := h0
    rw [hc] at h1
    have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') :=
      mul_left_cancel₀ hr.ne' (mul_right_cancel₀ (Real.sqrt_pos.2 (hQ _)).ne' h1)
    have hd : Real.cos (2 * Real.pi * t' - 2 * Real.pi * t) = 1 := by
      rw [Real.cos_sub, hc, hs]
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t')]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hd
    exact ⟨n, mul_left_cancel₀ hπ.ne' (by linarith)⟩

/-- The vertical band over a curve is a framed link. -/
theorem exists_framedLink_oval (hab : a < b) (hQ : ∀ x, 0 < Q x) (hQs : ContDiff ℝ ∞ Q) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Plane × ℝ),
      (L : Set (Plane × ℝ)) = oval a b Q ×ˢ Icc (-1) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := loop_spec hab hQ hQs
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := 𝓡 2)
    (γ := fun _ : Fin 1 => loop a b Q) (fun _ => h1) (fun _ => h2) (fun _ => h3)
    (fun i j t t' e => ⟨Subsingleton.elim i j, h4 t t' e⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  exact ⟨L, by rw [hL, iUnion_const, range_loop hab hQ]⟩

/-- In the plane the class of the band over a curve is the loop value times the empty link. -/
theorem mk_oval (o : Manifold.Orientation (𝓡 2) Plane) (A : ℂˣ) (hab : a < b) (hQ : ∀ x, 0 < Q x)
    (hQs : ContDiff ℝ ∞ Q) {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Plane × ℝ)}
    (hL : (L : Set (Plane × ℝ)) = oval a b Q ×ˢ Icc (-1) 1) :
    SkeinModule.mk (thickenedOrientation o) ℂ A L =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : SkeinModule (thickenedOrientation o) ℂ A) := by
  obtain ⟨L', hL', hx⟩ := (StripGraphExamples.isColouredSkein_planeRing_iff o A _).2 rfl
  rw [hx]
  have h1 : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  obtain ⟨C, hC, hCL⟩ := hL' fun _ => TemperleyLiebB.Diagram.id 1
  obtain ⟨K, hK⟩ : ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Plane × ℝ),
      (K : Set (Plane × ℝ)) = Metric.sphere 0 2 ×ˢ Icc (-1) 1 := by
    obtain ⟨K, hK⟩ := exists_framedLink_oval (a := -2) (b := 2) (Q := fun _ => 1) (by norm_num)
      (fun _ => one_pos) contDiff_const
    refine ⟨K, hK.trans ?_⟩
    congr 1
    ext p
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp only [oval, mem_ofPred_eq, mem_Icc, Real.norm_eq_abs, sq_abs, mul_one]
    constructor
    · rintro ⟨-, h⟩; nlinarith
    · intro h
      exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) (by norm_num)), by nlinarith⟩
  rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 1),
    Finset.prod_eq_one fun e _ => ?_, one_smul,
    StripGraph.mk_eq_of_isState o ℂ A hC (StripGraphExamples.isState_planeRing _) hCL hK]
  · -- straighten the curve onto the circle of radius two
    let r := (b - a) / 2
    have hr : (0 : ℝ) < r := by simp only [r]; linarith
    let f : Plane → Plane := fun p =>
      !₂[2 / r * (p 0 - (a + b) / 2), 2 / r * (p 1 / Real.sqrt (Q (p 0)))]
    have hf : Continuous f := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      have hs : Continuous fun p : Plane => Real.sqrt (Q (p 0)) :=
        (hQs.continuous.comp (PiLp.continuous_apply 2 _ 0)).sqrt
      fin_cases i <;> simp
      · fun_prop
      · exact continuous_const.mul
          ((PiLp.continuous_apply 2 _ 1).div hs fun p => (Real.sqrt_pos.2 (hQ _)).ne')
    refine mk_eq_of_homotopy o ℂ A hL hK
      (φ := fun q => (1 - q.1) • q.2 + q.1 • f q.2) ?_ (fun x _ => by simp) ?_ ?_
    · exact (((continuous_const.sub continuous_fst).smul continuous_snd).add
        (continuous_fst.smul (hf.comp continuous_snd))).continuousOn
    · intro p _ p' _ h
      simp only [sub_self, zero_smul, one_smul, zero_add] at h
      have h0 := congrArg (fun v : Plane => v 0) h
      have e1 := congrArg (fun v : Plane => v 1) h
      simp [f, hr.ne'] at h0 e1
      rw [h0] at e1
      have e1' := (div_left_inj' (Real.sqrt_pos.2 (hQ _)).ne').1 e1
      ext i
      fin_cases i
      · exact h0
      · exact e1'
    · ext y
      simp only [sub_self, zero_smul, one_smul, zero_add, mem_image, mem_sphere_zero_iff_norm]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      simp only [Real.norm_eq_abs, sq_abs]
      constructor
      · rintro ⟨p, ⟨hpx, hpy⟩, rfl⟩
        simp [f, mul_pow, div_pow, Real.sq_sqrt (hQ (p 0)).le, hpy]
        field_simp [(hQ (p 0)).ne']
        simp only [r]
        ring
      · intro hy
        set x := (a + b) / 2 + r / 2 * y 0 with hx
        have hxa : x ∈ Icc a b := by
          have := abs_le.1 (abs_le_of_sq_le_sq (show y 0 ^ 2 ≤ 2 ^ 2 by nlinarith) two_pos.le)
          constructor <;> simp only [hx, r] <;> nlinarith
        refine ⟨!₂[x, r / 2 * y 1 * Real.sqrt (Q x)], ⟨by simpa using hxa, ?_⟩, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
            Real.sq_sqrt (hQ x).le]
          simp only [hx, r]
          linear_combination (Q ((a + b) / 2 + (b - a) / 2 / 2 * y 0) * ((b - a) / 4) ^ 2) * hy
        · have hs : Real.sqrt (Q x) ≠ 0 := (Real.sqrt_pos.2 (hQ _)).ne'
          ext i
          fin_cases i <;> simp [f]
          · simp only [hx]; field_simp; ring
          · field_simp
  · rw [TemperleyLiebB.jonesWenzl_one, ← TemperleyLiebB.TL.basis_id, Module.Basis.repr_self,
      Finsupp.single_eq_same]

end FurtherTheory.Dumbbell

end
