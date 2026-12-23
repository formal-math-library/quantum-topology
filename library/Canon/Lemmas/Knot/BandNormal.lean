/-
The normal along the core of a half-twisted band glued to a Seifert surface in band position.
-/
import Canon.Lemmas.Knot.BandStrip
import Canon.Lemmas.Knot.SeifertNormal

/-!
# The normal along the core of the half-twisted band

Let `F` be a Seifert surface in band position (`Knot.IsBandPosition`) and let the half-twisted
band of sign `σ = ± 1` be glued to it (`Knot.bandSurface F σ`).  The straight segment
`(0, s, 0)`, `|s| ≤ 1`, is the core of the band, and the band is ruled by the segments through
the points of the core in the directions `(-s, 0, σ hill s)`.  A unit normal field of the glued
surface is orthogonal to the core and to the rulings, so along the core it is the vector
`(σ hill s, 0, s)` normalised, up to a sign; the sign is fixed at the end `s = 1` of the core,
where the positive normal of `F` is `(0, 0, 1)`.

## Main results

* `Knot.ruling_mem_bandSurface`, `Knot.core_mem_bandSurface`: the rulings and the core lie in
  the glued surface.
* `Knot.IsBandPosition.normal_upper_nonneg`: on the edge `y = 1` of a surface in band position
  the positive normal does not point downwards.
* `Knot.IsBandPosition.normal_core`: the positive normal of the glued surface along the core.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace Knot

/-- The rounded absolute value has derivative `0` at `0`. -/
theorem hasDerivAt_smoothAbs_zero : HasDerivAt Skein.smoothAbs 0 0 := by
  have h := (Skein.contDiff_smoothAbs.differentiable (by simp) (0 : ℝ)).hasDerivAt
  rwa [Skein.deriv_smoothAbs_zero] at h

/-- The rulings of the half-twisted band, in the world: the points
`(- s τ, s / smoothAbs (- s τ), σ τ hill s)` with `|s| ≤ 3`, `|τ| ≤ 1` lie in the band, for
`σ = ± 1`. -/
theorem ruling_mem_bandSurface (F : Set (EuclideanSpace ℝ (Fin 3))) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s τ : ℝ} (hs : |s| ≤ 3) (hτ : |τ| ≤ 1) :
    (!₂[-(s * τ), s / Skein.smoothAbs (-(s * τ)), σ * τ * Skein.hill s] :
      EuclideanSpace ℝ (Fin 3)) ∈ bandSurface F σ := by
  rw [Skein.smoothAbs_neg]
  exact Or.inr (stripPoint_mem_image hσ hτ (by nlinarith [abs_nonneg s, abs_nonneg τ]))

/-- A vector of `ℝ³` in terms of the three coordinate vectors. -/
theorem vec3_eq_smul_add (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) =
    a • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + b • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  ext k
  fin_cases k <;> simp

/-- The core of the band, and the straight segments that continue it into the two half-planes,
lie in the surface with the band glued in. -/
theorem core_mem_bandSurface (F : Set (EuclideanSpace ℝ (Fin 3))) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {y : ℝ} (hy : |y| ≤ 3) :
    (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ bandSurface F σ := by
  have h := ruling_mem_bandSurface F hσ hy (τ := 0) (by simp)
  simpa [Skein.smoothAbs_zero] using h

variable {n : ℕ}

/-- On the edge `y = 1` of a surface in band position the positive normal does not point
downwards. -/
theorem IsBandPosition.normal_upper_nonneg {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin n}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν) :
    0 ≤ ν !₂[0, 1, 0] 2 := by
  obtain ⟨-, -, -, -, -, ho⟩ := hF
  obtain ⟨a, c, hc, hL⟩ := hpos.upper
  have hL0 : L i (a + c * 0) = !₂[0, 1, 0] := hL 0 (by norm_num)
  -- the velocity of the link at the point
  have hd : HasDerivAt (L i) (c⁻¹ • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) (a + c * 0) := by
    have h1 : HasDerivAt (fun s : ℝ => (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((s - a) / c) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (c⁻¹ • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) (a + c * 0) := by
      have h2 : HasDerivAt (fun s : ℝ => (s - a) / c) c⁻¹ (a + c * 0) := by
        simpa [one_div] using ((hasDerivAt_id (a + c * 0)).sub_const a).div_const c
      exact (h2.smul_const _).const_add _
    refine h1.congr_of_eventuallyEq ?_
    have hball : Metric.ball (a + c * 0) (7 * c) ∈ 𝓝 (a + c * 0) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with s hs
    rw [Metric.mem_ball, Real.dist_eq, mul_zero, add_zero, abs_lt] at hs
    have hs' : (s - a) / c ∈ Icc (-7 : ℝ) 7 := by
      constructor
      · rw [le_div_iff₀ hc]
        linarith
      · rw [div_le_iff₀ hc]
        linarith
    have h3 := hL _ hs'
    have h4 : a + c * ((s - a) / c) = s := by
      field_simp
      ring
    rw [h4] at h3
    rw [h3, vec3_eq_smul_add ((s - a) / c) 1 0]
    simp [add_comm]
  -- a curve into the surface
  have hγ : ∀ t : ℝ, 0 ≤ t → (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F := by
    intro t ht
    obtain ⟨h0, h1⟩ := slowParam_mem zero_le_one ht
    have hmem : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ 1 ≤ |p 1| ∧ ∀ k, |p k| ≤ 7} := by
      refine ⟨by simp, ?_, fun k => ?_⟩
      · have : ((!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
            ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 1 =
            1 + 1 * (t / (1 + t ^ 2)) := by simp
        rw [this, abs_of_nonneg (by linarith)]
        linarith
      · fin_cases k
        · simp
        · have : ((!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
              ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 1 =
              1 + 1 * (t / (1 + t ^ 2)) := by simp
          show |((!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
              ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 1| ≤ 7
          rw [this, abs_of_nonneg (by linarith)]
          linarith
        · simp
    rw [← hpos.surface] at hmem
    exact hmem.1
  have hγd : HasDerivAt (fun t : ℝ => (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))
      ((1 : ℝ) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 0 :=
    ((hasDerivAt_slowParam 1).smul_const _).const_add _
  have h0 : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
      !₂[0, 1, 0] := by simp
  have hdet := (ho _ _ hγ hγd.hasDerivWithinAt).2 i (a + c * 0) (by rw [h0, hL0])
  rw [h0, hd.deriv, Matrix.det_fin_three] at hdet
  simp at hdet
  exact nonneg_of_mul_nonneg_left hdet (inv_pos.2 hc)

/-- The sum of the squares `hill s ^ 2 + s ^ 2` is positive. -/
theorem hill_sq_add_sq_pos (s : ℝ) : 0 < Skein.hill s ^ 2 + s ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [Skein.hill_zero]
    norm_num
  · have := sq_nonneg (Skein.hill s)
    have := pow_pos (abs_pos.2 hs) 2
    rw [sq_abs] at this
    linarith

/-- Along the core of the band, the normal of the surface with the band glued in is orthogonal
to the core and to the rulings, and of length one. -/
theorem normal_core_aux {m : ℕ} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF' : IsSeifertMatrix.IsOrientedSurface L' (bandSurface F σ) ν') {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    ν' !₂[0, s, 0] 1 = 0 ∧
      -s * ν' !₂[0, s, 0] 0 + σ * Skein.hill s * ν' !₂[0, s, 0] 2 = 0 ∧
      ν' !₂[0, s, 0] 0 ^ 2 + ν' !₂[0, s, 0] 2 ^ 2 = 1 := by
  obtain ⟨-, -, -, -, hunit', ho'⟩ := hF'
  have hs3 : |s| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hq : (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) ∈ bandSurface F σ :=
    core_mem_bandSurface F hσ hs3
  -- the curve along the core
  have hγ₁ : ∀ t : ℝ, 0 ≤ t → (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      bandSurface F σ := by
    intro t ht
    obtain ⟨h0, h1⟩ := slowParam_mem zero_le_one ht
    have e : (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
        !₂[0, s + 1 * (t / (1 + t ^ 2)), 0] := by
      ext k
      fin_cases k <;> simp
    rw [e]
    refine core_mem_bandSurface F hσ ?_
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hγ₁d : HasDerivAt (fun t : ℝ => (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((1 : ℝ) * (t / (1 + t ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))
      ((1 : ℝ) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) 0 :=
    ((hasDerivAt_slowParam 1).smul_const _).const_add _
  have h0 : (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) +
      ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
      !₂[0, s, 0] := by simp
  have t1 := (ho' _ _ hγ₁ hγ₁d.hasDerivWithinAt).1
  rw [h0] at t1
  -- the curve along the ruling
  have hγ₂ : ∀ t : ℝ, 0 ≤ t →
      (-(s * ((1 : ℝ) * (t / (1 + t ^ 2))))) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      (s / Skein.smoothAbs (-(s * ((1 : ℝ) * (t / (1 + t ^ 2)))))) •
        (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      (σ * ((1 : ℝ) * (t / (1 + t ^ 2))) * Skein.hill s) •
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ bandSurface F σ := by
    intro t ht
    obtain ⟨h0, h1⟩ := slowParam_mem zero_le_one ht
    rw [← vec3_eq_smul_add]
    exact ruling_mem_bandSurface F hσ hs3 (by rw [abs_of_nonneg h0]; exact h1)
  have hsl := hasDerivAt_slowParam 1
  have hu : HasDerivAt (fun t : ℝ => -(s * ((1 : ℝ) * (t / (1 + t ^ 2))))) (-(s * 1)) 0 :=
    (hsl.const_mul s).neg
  have hk : HasDerivAt (fun t : ℝ => Skein.smoothAbs (-(s * ((1 : ℝ) * (t / (1 + t ^ 2))))))
      (0 * -(s * 1)) 0 := by
    have h : HasDerivAt Skein.smoothAbs 0 (-(s * ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))))) := by
      simpa using hasDerivAt_smoothAbs_zero
    show HasDerivAt (Skein.smoothAbs ∘ fun t : ℝ => -(s * ((1 : ℝ) * (t / (1 + t ^ 2)))))
      (0 * -(s * 1)) 0
    exact h.comp (0 : ℝ) hu
  have hdiv := (hasDerivAt_const (0 : ℝ) s).div hk (Skein.smoothAbs_pos _).ne'
  have hz : HasDerivAt (fun t : ℝ => σ * ((1 : ℝ) * (t / (1 + t ^ 2))) * Skein.hill s)
      (σ * 1 * Skein.hill s) 0 := (hsl.const_mul σ).mul_const _
  have hγ₂d := ((hu.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
    (hdiv.smul_const (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))).add
    (hz.smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
  have t2 := (ho' _ _ hγ₂ hγ₂d.hasDerivWithinAt).1
  have h0' : (-(s * ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))))) •
        (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      (s / Skein.smoothAbs (-(s * ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2)))))) •
        (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      (σ * ((1 : ℝ) * ((0 : ℝ) / (1 + (0 : ℝ) ^ 2))) * Skein.hill s) •
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = !₂[0, s, 0] := by
    rw [← vec3_eq_smul_add]
    simp [Skein.smoothAbs_zero]
  rw [h0'] at t2
  -- the length
  have hn := real_inner_self_eq_norm_sq (ν' !₂[0, s, 0])
  rw [hunit' _ hq, PiLp.inner_apply, Fin.sum_univ_three] at hn
  simp [PiLp.inner_apply, Fin.sum_univ_three] at t1 t2 hn
  refine ⟨t1, ?_, ?_⟩
  · linarith
  · rw [t1] at hn
    nlinarith

/-- **The normal along the core of the band.**  Let `F` be a surface in band position, with
positive normal `ν`, and let `ν'` be the positive normal of the surface with the half-twisted
band of sign `σ = ± 1` glued in, agreeing with `ν` on `F`.  Then at the point `(0, s, 0)` of the
core of the band, `|s| ≤ 1`, the normal `ν'` is the vector `(σ hill s, 0, s)`, normalised. -/
theorem IsBandPosition.normal_core {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin n}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {m : ℕ} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF' : IsSeifertMatrix.IsOrientedSurface L' (bandSurface F σ) ν')
    (hν : ∀ p ∈ F, ν' p = ν p) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ν' !₂[0, s, 0] =
      (Real.sqrt (Skein.hill s ^ 2 + s ^ 2))⁻¹ • !₂[σ * Skein.hill s, 0, s] := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcont : Continuous ν' := hF'.2.2.2.1.continuous
  set g : ℝ → ℝ := fun s => σ * Skein.hill s * ν' !₂[0, s, 0] 0 + s * ν' !₂[0, s, 0] 2 with hg
  -- the square of `g`
  have hg2 : ∀ s ∈ Icc (-1 : ℝ) 1, g s ^ 2 = Skein.hill s ^ 2 + s ^ 2 := by
    intro s hs
    obtain ⟨-, h2, h3⟩ := normal_core_aux hσ hF' hs
    simp only [hg]
    linear_combination (-(-s * ν' !₂[0, s, 0] 0 + σ * Skein.hill s * ν' !₂[0, s, 0] 2)) * h2 +
      (Skein.hill s ^ 2 + s ^ 2) * h3 +
      (Skein.hill s ^ 2 * (ν' !₂[0, s, 0] 0 ^ 2 + ν' !₂[0, s, 0] 2 ^ 2)) * hσ2
  have hgne : ∀ s ∈ Icc (-1 : ℝ) 1, g s ≠ 0 := by
    intro s hs h0
    have := hg2 s hs
    rw [h0] at this
    have := hill_sq_add_sq_pos s
    nlinarith
  -- `g` is continuous
  have hvec : Continuous fun s : ℝ => (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3)) := by
    have e : (fun s : ℝ => (!₂[0, s, 0] : EuclideanSpace ℝ (Fin 3))) =
        fun s : ℝ => s • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext s
      ext k
      fin_cases k <;> simp
    rw [e]
    exact continuous_id.smul continuous_const
  have hgc : Continuous g := by
    have h0 : Continuous fun s : ℝ => ν' !₂[0, s, 0] 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hcont.comp hvec)
    have h2 : Continuous fun s : ℝ => ν' !₂[0, s, 0] 2 :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hcont.comp hvec)
    exact ((continuous_const.mul Skein.contDiff_hill.continuous).mul h0).add
      (continuous_id.mul h2)
  -- `g` is positive at `1`
  have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hg1 : 0 < g 1 := by
    have h1F : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F := by
      have hmem : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ 1 ≤ |p 1| ∧ ∀ k, |p k| ≤ 7} := by
        refine ⟨by simp, by simp, fun k => ?_⟩
        fin_cases k <;> simp
      rw [← hpos.surface] at hmem
      exact hmem.1
    have h := hpos.normal_upper_nonneg hF
    rw [← hν _ h1F] at h
    have hval : g 1 = ν' !₂[0, 1, 0] 2 := by
      simp only [hg]
      rw [Skein.hill_of_one_le (by simp)]
      ring
    rw [hval]
    exact lt_of_le_of_ne h fun h' => hgne 1 h1mem (by rw [hval, ← h'])
  -- `g` is positive along the core
  have hgpos : 0 < g s := by
    by_contra hcon
    have hlt : g s < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hgne s hs)
    obtain ⟨s', hs', hs'0⟩ := intermediate_value_Icc hs.2 hgc.continuousOn
      (⟨hlt.le, hg1.le⟩ : (0 : ℝ) ∈ Icc (g s) (g 1))
    exact hgne s' ⟨hs.1.trans hs'.1, hs'.2⟩ hs'0
  -- the conclusion
  obtain ⟨h1, h2, h3⟩ := normal_core_aux hσ hF' hs
  have hNpos := hill_sq_add_sq_pos s
  set N : ℝ := Real.sqrt (Skein.hill s ^ 2 + s ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 hNpos
  have hNN : N * N = Skein.hill s ^ 2 + s ^ 2 := Real.mul_self_sqrt hNpos.le
  have hgN : σ * Skein.hill s * ν' !₂[0, s, 0] 0 + s * ν' !₂[0, s, 0] 2 = N := by
    have h4 : g s = Real.sqrt (g s ^ 2) := (Real.sqrt_sq hgpos.le).symm
    rw [hg2 s hs] at h4
    exact h4
  ext k
  fin_cases k
  · show ν' !₂[0, s, 0] 0 = N⁻¹ * (σ * Skein.hill s)
    rw [eq_inv_mul_iff_mul_eq₀ hN0.ne']
    apply mul_left_cancel₀ hN0.ne'
    linear_combination (ν' !₂[0, s, 0] 0) * hNN + (σ * Skein.hill s) * hgN - s * h2 -
      (Skein.hill s ^ 2 * ν' !₂[0, s, 0] 0) * hσ2
  · show ν' !₂[0, s, 0] 1 = N⁻¹ * 0
    rw [h1, mul_zero]
  · show ν' !₂[0, s, 0] 2 = N⁻¹ * s
    rw [eq_inv_mul_iff_mul_eq₀ hN0.ne']
    apply mul_left_cancel₀ hN0.ne'
    linear_combination (ν' !₂[0, s, 0] 2) * hNN + s * hgN + (σ * Skein.hill s) * h2 -
      (Skein.hill s ^ 2 * ν' !₂[0, s, 0] 2) * hσ2

end Knot
