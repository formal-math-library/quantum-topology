/-
Bands around the cores of the two solid tori of a lens space.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.AnnulusCover
import Canon.Skein.LensSpace.Gluing

/-!
# Bands around the cores of two glued solid tori

The open solid torus is `(Circle × ℝ) × ℝ`, a circle times a plane.  A band of width `1` centred
at the core circle, which turns `n` times in the plane while it runs once along the circle, is a
band of the solid torus.  When two solid tori are glued outside their cores as in a lens space,
such bands of the two solid tori are disjoint.

## Main results

* `Published2.LensCores.isBandFamily_turning`: the turning band is a band.
* `Published2.LensCores.isBandFamily_cores`: the bands of the two solid tori which do not turn form
  a family of two bands.
-/

open Skein Skein.Lens Real Set
open scoped Manifold ContDiff

namespace Published2.LensCores

/-- The direction of the band at the parameter `s`: the last axis turned by the angle
`2 π n s + u`, in the coordinates of the covering of the solid torus. -/
noncomputable def direction (n : ℤ) (u s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, -sin (2 * π * n * s + u), cos (2 * π * n * s + u)]

theorem contDiff_direction (n : ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => direction n p.1 p.2 := by
  unfold direction
  exact Skein.contDiff_vec3 contDiff_const (by fun_prop) (by fun_prop)

theorem direction_add_one (n : ℤ) (u s : ℝ) : direction n u (s + 1) = direction n u s := by
  have h : 2 * π * n * (s + 1) + u = 2 * π * n * s + u + n * (2 * π) := by ring
  unfold direction
  rw [h, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

theorem direction_ne_zero (n : ℤ) (u s : ℝ) : direction n u s ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [direction] at h1 h2
  have h3 := sin_sq_add_cos_sq (2 * π * n * s + u)
  simp at h1 h2
  rw [h1, h2] at h3
  norm_num at h3

/-- A radial band in the turning directions is a band modulo the deck group of the covering of
the solid torus. -/
theorem isBandFamilyMod_direction {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hper : ∀ s t, ρ (s + 1, t) = ρ (s, t)) (hder : ∀ s t, 0 < deriv (fun r => ρ (s, r)) t)
    (n : ℤ) (u : ℝ) :
    IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 => KCF.radialBand ρ (direction n u) := by
  have hV : ContDiff ℝ ∞ fun s => direction n u s :=
    ContDiff.comp (g := fun p : ℝ × ℝ => direction n p.1 p.2) (f := fun s => (u, s))
      (contDiff_direction n) (contDiff_const.prodMk contDiff_id)
  have h0 : ∀ s, direction n u s 0 = 0 := fun s => rfl
  exact KCF.isBandFamilyMod_radialBand hρ hper hder hV (direction_add_one n u) h0
    (direction_ne_zero n u)

/-- The covering of the solid torus on a radial band in the turning directions. -/
theorem solidCover_radialBand (ρ : ℝ × ℝ → ℝ) (n : ℤ) (u : ℝ) (p : ℝ × ℝ) :
    solidCover (2 * π) (KCF.radialBand ρ (direction n u) p) =
      ((Circle.exp (2 * π * p.1), -(ρ p * sin (2 * π * n * p.1 + u))),
        ρ p * cos (2 * π * n * p.1 + u)) := by
  simp [solidCover_apply, KCF.radialBand, direction]

/-- The band of width `1` around the core `S¹ × 0` of the solid torus `S¹ × ℝ × ℝ` with framing `n`.
Over the point `exp (2 π i s)` of the circle it is the segment with midpoint `0` in the direction
`(-sin (2 π n s), cos (2 π n s))`, which turns `n` times, from the first axis of the plane to the
second, while the band runs once along the core. -/
noncomputable def turning (n : ℤ) (p : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (2 * π * p.1), -(p.2 / 2 * sin (2 * π * n * p.1))),
    p.2 / 2 * cos (2 * π * n * p.1))

/-- **The turning band is a band** of the solid torus. -/
theorem isBandFamily_turning (n : ℤ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => turning n := by
  have h := Homfly.FramedAnnulus.isLatticeCover_solidCover.isBandFamily
    (isBandFamilyMod_direction (ρ := fun p => p.2 / 2) (by fun_prop) (fun _ _ => rfl)
      (fun s t => by
        have d : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        change 0 < deriv (fun r : ℝ => r / 2) t
        rw [d.deriv]
        norm_num) n 0)
  simp only [solidCover_radialBand, add_zero] at h
  exact h

/-- The core annulus of the solid torus is the band which does not turn. -/
theorem bandSet_turning_zero :
    bandSet (fun _ : Fin 1 => turning 0) =
      {x : (Circle × ℝ) × ℝ | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} := by
  ext ⟨⟨l, x⟩, y⟩
  simp only [bandSet, turning, Int.cast_zero, mul_zero, zero_mul, sin_zero, neg_zero, cos_zero, mul_one,
    mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨-, s, t, ht, ⟨-, rfl⟩, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  · rintro ⟨rfl, hy⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
    refine ⟨0, θ / (2 * π), 2 * y, ?_, ⟨?_, rfl⟩, by ring⟩
    · rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    · rw [mul_div_cancel₀ _ two_pi_pos.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b p q : ℤ}

/-- In a gluing of two solid tori, a point of the first at distance less than `1` from its core is
not a point of the second at distance less than `1` from its core. -/
theorem ne_of_near_core (h : FurtherNotions.IsTorusGluing o i₁ i₂ a b p q) {x y : (Circle × ℝ) × ℝ}
    (hx : x.1.2 ^ 2 + x.2 ^ 2 < 1) (hy : y.1.2 ^ 2 + y.2 ^ 2 < 1) : i₁ x ≠ i₂ y := by
  intro hxy
  obtain ⟨w, rfl, rfl⟩ := h.eq_iff.1 hxy
  have key : ∀ v : (Circle × Circle) × ℝ,
      (shell v).1.2 ^ 2 + (shell v).2 ^ 2 = Real.exp v.2 ^ 2 := by
    intro v
    have h1 := congrArg Complex.normSq (shell_plane v)
    rw [Complex.normSq_mul, Complex.normSq_conj, Circle.normSq_coe, Complex.normSq_ofReal,
      Complex.normSq_mk] at h1
    linarith
  rw [key] at hx hy
  have h1 : Real.exp w.2 < 1 := by
    nlinarith [Real.exp_pos w.2]
  have h2 : Real.exp (-w.2) < 1 := by
    have : (FurtherNotions.torusFlip a p b q w).2 = -w.2 := rfl
    rw [this] at hy
    nlinarith [Real.exp_pos (-w.2)]
  rw [Real.exp_lt_one_iff] at h1 h2
  linarith

/-- In a gluing of two solid tori, the core annuli of the two solid tori are two disjoint bands. -/
theorem isBandFamily_cores (h : FurtherNotions.IsTorusGluing o i₁ i₂ a b p q) :
    IsBandFamily I (Fin.append (fun (_ : Fin 1) x => i₁ (turning 0 x))
        fun (_ : Fin 1) x => i₂ (turning 0 x)) ∧
      bandSet (Fin.append (fun (_ : Fin 1) x => i₁ (turning 0 x))
        fun (_ : Fin 1) x => i₂ (turning 0 x)) =
          i₁ '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} ∪ i₂ '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} := by
  have e₁ := (bandSet_comp i₁ _).trans (congrArg (image i₁) bandSet_turning_zero)
  have e₂ := (bandSet_comp i₂ _).trans (congrArg (image i₂) bandSet_turning_zero)
  refine ⟨((isBandFamily_turning 0).comp_of_preserves h.contMDiff₁ h.injective₁ h.preserves₁).append
    ((isBandFamily_turning 0).comp_of_preserves h.contMDiff₂ h.injective₂ h.preserves₂) ?_, ?_⟩
  · rw [e₁, e₂, Set.disjoint_left]
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, hxy⟩
    refine ne_of_near_core h (x := x) (y := y) ?_ ?_ hxy.symm
    · rw [hx, ← sq_abs x.2]
      nlinarith [abs_nonneg x.2]
    · rw [hy, ← sq_abs y.2]
      nlinarith [abs_nonneg y.2]
  · rw [bandSet_append, e₁, e₂]

end Published2.LensCores
