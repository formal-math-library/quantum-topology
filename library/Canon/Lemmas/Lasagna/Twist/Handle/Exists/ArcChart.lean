/-
A global chart of space in which an arc of a parallel is straight.
-/
import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.Magnified

/-!
# Straightened arcs of parallels

For a parallel of a tubed link of space there is a diffeomorphism of space that takes the ball of
radius `3` so close to a point of the parallel that it meets the cable only in the image of the
first axis, which runs along the parallel, and whose third coordinate is the imaginary part of the
disc coordinate.

## Main results

* `FoamCat.KirbyColour.exists_arcChart`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The carrier of the cable is the union of the parallels. -/
theorem mem_alternatingCable_carrier (T : Knot.Tube L) {m : Fin n → ℕ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (alternatingCable T m).carrier ↔ ∃ (b : Parallel m) (t : ℝ), parallelCurve T b t = x := by
  constructor
  · intro h
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    exact ⟨_, t, rfl⟩
  · rintro ⟨b, t, rfl⟩
    exact mem_iUnion.2 ⟨Fintype.equivFin _ b, t, by simp [alternatingCable]⟩

/-- The linear part of the coordinates along a parallel: the first coordinate runs along the
component with the given sign, the two others are the disc coordinate. -/
def arcLinear (σ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (σ • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))

theorem arcLinear_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    arcLinear σ x = (σ * x 0, (x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by
  simp [arcLinear, mul_comm]

theorem injective_arcLinear {σ : ℝ} (hσ : σ ≠ 0) : Injective (arcLinear σ) := by
  intro x y h
  rw [arcLinear_apply, arcLinear_apply, Prod.mk.injEq] at h
  have h1 := congrArg Complex.re h.2
  have h2 := congrArg Complex.im h.2
  simp at h1 h2
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ hσ h.1, h1, h2]

/-- **A straightened arc of a parallel.**  A diffeomorphism of space takes the points of the ball
of radius `3` to points of the closed solid torus around its component with imaginary disc
coordinate a multiple of the third coordinate, those of the cable being the images of the first
axis, which runs along the parallel. -/
theorem exists_arcChart (T : Knot.Tube L) {m : Fin n → ℕ} (a : Parallel m) :
    ∃ (ε : ℝ) (h : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)), 0 < ε ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3,
        (∃ u w, ‖w‖ ≤ 1 ∧ h x = T a.1 (u, w) ∧ w.im = ε * x 2) ∧
        (h x ∈ (alternatingCable T m).carrier ↔ x 1 = 0 ∧ x 2 = 0) ∧
        (x 1 = 0 → x 2 = 0 → h x = parallelCurve T a (ε * x 0)) := by
  set σ := parallelSign a.2 with hσ
  set p₀ : ℝ × ℂ := ((0 : ℝ), (copyRadius a.2 : ℂ)) with hp₀
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    T a.1 (p₀ + arcLinear σ x)
  have hg : ContDiff ℝ ∞ g :=
    (T.contDiff_apply a.1).comp (contDiff_const.add (arcLinear σ).contDiff)
  have hd : Bijective (fderiv ℝ g 0) := by
    have hA : HasFDerivAt (fun x => p₀ + arcLinear σ x) (arcLinear σ) 0 :=
      (arcLinear σ).hasFDerivAt.const_add p₀
    have hT := ((T.contDiff_apply a.1).differentiable (by simp) (p₀ + arcLinear σ 0)).hasFDerivAt
    rw [show fderiv ℝ g 0 = _ from (HasFDerivAt.comp (f := fun x => p₀ + arcLinear σ x)
      (0 : EuclideanSpace ℝ (Fin 3)) hT hA).fderiv]
    have hTb := T.mfderiv_self_injective a.1 (p₀ + arcLinear σ 0)
    rw [mfderiv_eq_fderiv] at hTb
    have hinj : Injective ((fderiv ℝ (T a.1) (p₀ + arcLinear σ 0)).comp (arcLinear σ)) :=
      hTb.comp (injective_arcLinear (parallelSign_ne_zero _))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((fderiv ℝ (T a.1)
      (p₀ + arcLinear σ 0)).comp (arcLinear σ)).toLinearMap)).1 hinj⟩
  have hev := Manifold.eventually_exists_diffeomorph_eqOn_magnified hg hd
    (show (0 : ℝ) ≤ 3 by norm_num)
  have hsep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : Parallel m, copyRadius b.2 ≠ copyRadius a.2 →
      3 * ε < |copyRadius b.2 - copyRadius a.2| := by
    refine eventually_all.2 fun b => ?_
    by_cases hb : copyRadius b.2 = copyRadius a.2
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have := abs_pos.2 (sub_ne_zero.2 hb)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (show (0 : ℝ) < |copyRadius b.2 - copyRadius a.2| / 3 by positivity))] with ε hε _
      have hε' : ε < |copyRadius b.2 - copyRadius a.2| / 3 := hε
      linarith
  have hr : copyRadius a.2 < 1 := by
    rw [copyRadius, div_lt_one (by positivity)]
    linarith
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < (1 - copyRadius a.2) / 6 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨ε, ⟨⟨⟨h, hh⟩, hsep⟩, hsmall⟩, hε⟩ :=
    (((hev.and hsep).and hsmall).and self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, h, hε, fun x hx => ?_⟩
  have hline : x 1 = 0 → x 2 = 0 → h x = parallelCurve T a (ε * x 0) := fun h1 h2 => by
    rw [hh x hx]
    simp [g, p₀, parallelCurve, arcLinear_apply, h1, h2, hσ]
  have hxi : ∀ i, |x i| ≤ 3 := fun i =>
    (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)
  refine ⟨⟨(p₀ + arcLinear σ (ε • x)).1, _, ?_, hh x hx, ?_⟩, ⟨fun hc => ?_, fun hxy =>
    (mem_alternatingCable_carrier T).2 ⟨a, _, (hline hxy.1 hxy.2).symm⟩⟩, hline⟩
  · have e : (p₀ + arcLinear σ (ε • x)).2 =
        (copyRadius a.2 : ℂ) + (((ε * x 1 : ℝ) : ℂ) + ((ε * x 2 : ℝ) : ℂ) * Complex.I) := by
      simp [hp₀, arcLinear_apply, mul_assoc]
    have h1 := (norm_add_le (copyRadius a.2 : ℂ)
      (((ε * x 1 : ℝ) : ℂ) + ((ε * x 2 : ℝ) : ℂ) * Complex.I)).trans
        (add_le_add le_rfl (norm_add_le _ _))
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Lasagna.Strand.copyRadius_pos _).le, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_pos hε] at h1
    refine (congrArg norm e).trans_le (h1.trans ?_)
    nlinarith [hxi 1, hxi 2]
  · simp [hp₀, arcLinear_apply]
  · obtain ⟨b, t, hb⟩ := (mem_alternatingCable_carrier T).1 hc
    rw [hh x hx] at hb
    obtain ⟨hi, hw, -⟩ := T.injective (show T b.1 (parallelSign b.2 * t, (copyRadius b.2 : ℂ)) =
      T a.1 ((p₀ + arcLinear σ (ε • x)).1, (p₀ + arcLinear σ (ε • x)).2) from hb)
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    simp [p₀, arcLinear_apply] at hre him
    refine ⟨?_, him.resolve_left hε.ne'⟩
    by_contra h1
    have hne : copyRadius b.2 ≠ copyRadius a.2 := fun e => by
      rw [e] at hre
      simp [hε.ne', h1] at hre
    have := hsep b hne
    rw [hre, add_sub_cancel_left, abs_mul, abs_of_pos hε] at this
    nlinarith [hxi 1]

end FoamCat.KirbyColour

end
