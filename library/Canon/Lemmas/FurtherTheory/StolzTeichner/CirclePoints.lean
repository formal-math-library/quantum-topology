import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleSpinors

/-!
# The points of the circle

The circle of length one over the point is a curve that is given by `x = v + t` in the charts.

## Main definitions

* `FurtherTheory.SuperCylinder.circlePoint t`: the points of the circle.
* `FurtherTheory.SuperCylinder.circleTheta`: the coordinate `θ` on the circle.

## Main results

* `FurtherTheory.SuperCylinder.exists_circlePoint`: the circle in a chart.
* `FurtherTheory.SuperCylinder.hasCoefficient_mode`: the spinors `exp (2πikx) θ`.
-/

open TopologicalSpace Set
open scoped Topology

noncomputable section

namespace FurtherTheory.SuperCylinder

open CSManifold

/-- The point `t` of the circle of length one over the point. -/
def circlePoint (t : ℝ) : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.space :=
  ⟨cover (⟨0, trivial⟩, (t : ℂ)), (cylinderHeight_cover _).trans (Complex.ofReal_im t)⟩

theorem periodic_circlePoint (t : ℝ) : circlePoint (t + 1) = circlePoint t :=
  Subtype.ext (cover_congr _ (wind_eq_iff.2 ⟨1, by simp⟩))

theorem bijOn_circlePoint : BijOn circlePoint (Ico 0 1) univ := by
  refine ⟨fun _ _ => trivial, fun t ht t' ht' h => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := wind_eq_iff.1 (cover_eq_iff.1 (congrArg Subtype.val h)).2
    have hn' : t = t' + n := by exact_mod_cast (show (t : ℂ) = t' + n from hn)
    have h1 : (n : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h2 : (-1 : ℝ) < n := by linarith [ht.1, ht'.2]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    rw [hn', show n = 0 by omega, Int.cast_zero, add_zero]
  · rintro ⟨y, hy⟩ -
    obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover y
    obtain rfl : ⟨0, trivial⟩ = s := Subsingleton.elim _ _
    refine ⟨Int.fract z.re, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Subtype.ext <|
      cover_congr _ (wind_eq_iff.2 ⟨-⌊z.re⌋, Complex.ext ?_ ?_⟩)⟩
    · simp [Int.fract, sub_eq_add_neg]
    · simp [show z.im = 0 from (cylinderHeight_cover (_, z)).symm.trans hy]

/-- The coordinate `θ` on the circle of length one. -/
def circleTheta : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functions ⊤ :=
  (circle ⊤ 0).incl.onGlobal (oddCoord (Fin.last 0))

/-- In a chart the circle is the curve `x = v + t`, with the positive side on the left, and spinors
have the same coefficients as in the coordinate `θ` of the circle. -/
theorem exists_circlePoint {c : PlaneChart (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).total}
    (hc : c ∈ (circle ⊤ 0).atlas) {t : ℝ} (ht : (circle ⊤ 0).incl (circlePoint t) ∈ c.domain) :
    ∃ v : ℝ, (∀ᶠ r in 𝓝 t, (circle ⊤ 0).total.HasValue c.coords.z
        ((circle ⊤ 0).incl (circlePoint r)) ↑(v + r)) ∧
      (∀ᶠ y in 𝓝 ((circle ⊤ 0).incl (circlePoint t)), y ∈ (circle ⊤ 0).plus →
        ∃ z, (circle ⊤ 0).total.HasValue c.coords.z y z ∧ 0 < z.im) ∧
      ∀ (a : (circle ⊤ 0).core.functions ⊤) w, HasCoefficient a circleTheta (circlePoint t) w →
        HasCoefficient a ((circle ⊤ 0).incl.pullback c.domain c.coords.θ) (circlePoint t) w := by
  obtain ⟨α, rfl⟩ := hc
  have ht' : wind t * wind (-α) ∈ Complex.slitPlane := by
    have : (splitPlane 0 (circlePoint t).1.1).2 * wind (-α) ∈ Complex.slitPlane := ht.2
    rwa [circlePoint, splitPlane_cover] at this
  have hw : Continuous fun r : ℝ => wind r :=
    contDiff_wind.continuous.comp Complex.continuous_ofReal
  obtain ⟨n, hn⟩ := exists_int_add (f := fun r : ℝ => (r : ℂ))
    (g := fun r : ℝ => branch α (wind r)) (y := t) Complex.continuous_ofReal.continuousAt
    (ContinuousAt.comp (g := branch α) (contDiffAt_branch ht').continuousAt hw.continuousAt)
    (.of_forall fun r => wind_branch α (wind_ne_zero r))
  have hd : ∀ᶠ y in 𝓝 (circlePoint t).1, y ∈ (branchChart ⊤ 0 α).domain :=
    (branchChart ⊤ 0 α).domain.2.mem_nhds ht
  have hc : Continuous fun r : ℝ => (circlePoint r).1 :=
    continuous_cover.comp (continuous_const.prodMk Complex.continuous_ofReal)
  have hθ : (circle ⊤ 0).core.restrict le_top circleTheta =
      (circle ⊤ 0).incl.pullback (branchChart ⊤ 0 α).domain (branchChart ⊤ 0 α).coords.θ :=
    ((circle ⊤ 0).incl.restrict_pullback_global le_rfl _).symm.trans (restrict_refl _ _ _)
  refine ⟨n, ?_, ?_, fun a w ha => hθ ▸ ha.restrict_right le_top ht⟩
  · filter_upwards [hn, hc.continuousAt.eventually hd] with r hr hr'
    have := hasValue_planeFunction (q := 0) (contDiffOn_branch α) (circlePoint r).1 hr'
    rw [circlePoint, splitPlane_cover] at this
    have e : branch α (wind r) = ((n + r : ℝ) : ℂ) := by
      rw [hr]
      push_cast
      ring
    exact e ▸ this
  · filter_upwards [hd] with y hy hp
    refine ⟨_, hasValue_planeFunction (q := 0) (contDiffOn_branch α) y hy, ?_⟩
    rw [← height_eq α y.2.2]
    exact hp

/-- The spinor `exp (2πikx) θ` on the circle has the coefficient `exp (2πikt)` at the point `t`. -/
theorem hasCoefficient_mode (k : ℤ) (t : ℝ) :
    HasCoefficient (mode (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0 k).1 circleTheta (circlePoint t)
      (wind (k * t)) := by
  have h1 := (hasValue_onGlobal_iff (circle ⊤ 0).incl (x := circlePoint t)).2
    (hasValue_conjMode 0 k (circlePoint t).1)
  rw [circlePoint, splitPlane_cover, ← wind_int_mul_conj, Complex.conj_ofReal] at h1
  refine ⟨⊤, le_rfl, le_rfl, _, trivial, h1, ?_⟩
  rw [restrict_refl, restrict_refl]
  exact map_mul (circle ⊤ 0).incl.onGlobal.toAlgHom _ _

end FurtherTheory.SuperCylinder

end
