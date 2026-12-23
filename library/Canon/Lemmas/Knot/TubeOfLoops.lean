/-
Tubes whose meridian and reversed parallel are homotopic to given loops of the boundary torus.
-/
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.TubeTurn
import Canon.Lemmas.Surface.TorusCurveDegrees

/-!
# Tubes through a meridian and a longitude

Let two loops on a boundary torus of a tube run once round the component and once along it, in
corresponding directions.  Then there is a tube with the same exterior whose meridian and reversed
parallel are homotopic to them, with the same base point.

## Main results

* `Knot.Tube.exists_tube_of_planePaths`, `Knot.Tube.exists_tube_of_degrees`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The point of a boundary torus with given angles along the component and round it. -/
def anglePoint (T : Tube L) (i : Fin n) (p : ℝ × ℝ) : T.exterior :=
  ⟨T i (p.1, Complex.exp (p.2 * Complex.I)), T.boundaryTorus_subset_exterior i
    ⟨_, ⟨mem_univ _, by simp [Complex.norm_exp_ofReal_mul_I]⟩, rfl⟩⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The point of a boundary torus depends continuously on its angles. -/
theorem continuous_anglePoint (T : Tube L) (i : Fin n) : Continuous (T.anglePoint i) :=
  ((T.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _

/-- **A tube through a meridian and a longitude.**  Let `m` and `l` be loops on a boundary torus of
a tube, in the angles along and round the component `m` from `(θ, φ)` to `(θ, φ + 2πε)` and `l`
from `(θ, φ)` to `(θ - 2πε, φ + 2πk)`, with `ε = ± 1`.  Then they are homotopic to the meridian and
to the reversed parallel of a tube with the same exterior. -/
theorem exists_tube_of_planePaths (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (i : Fin n) {x₀ : T.exterior} (m l : Path x₀ x₀) {θ φ : ℝ}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k : ℤ)
    (cm : Path (θ, φ) (θ, φ + ε * (2 * Real.pi)))
    (cl : Path (θ, φ) (θ - ε * (2 * Real.pi), φ + k * (2 * Real.pi)))
    (hm : ∀ s, m s = T.anglePoint i (cm s)) (hl : ∀ s, l s = T.anglePoint i (cl s)) :
    ∃ (L' : Link (𝓡 3) M n) (T' : Tube L') (m' l' : Path x₀ x₀),
      T'.PreservesOrientation o ∧ T'.exterior = T.exterior ∧
      (∀ s : unitInterval,
        (m' s : M) = T' i (0, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))) ∧
      (∀ s : unitInterval, (l' s : M) = T' i (-(2 * Real.pi * (s : ℝ)), 1)) ∧
      m.Homotopic m' ∧ l.Homotopic l' := by
  obtain ⟨L', T', h', hx, hM, hL⟩ := T.exists_turn_twist hT θ φ hε k
  have h0 : T.anglePoint i (θ, φ) = x₀ := by rw [← m.source, hm, cm.source]
  have h1 : T.anglePoint i (θ, φ + ε * (2 * Real.pi)) = x₀ := by rw [← m.target, hm, cm.target]
  have h2 : T.anglePoint i (θ - ε * (2 * Real.pi), φ + k * (2 * Real.pi)) = x₀ := by
    rw [← l.target, hl, cl.target]
  refine ⟨L', T', FundamentalGroup.planePath (T.continuous_anglePoint i)
    (FundamentalGroup.planeSegment _ _) h0 h1, FundamentalGroup.planePath
      (T.continuous_anglePoint i) (FundamentalGroup.planeSegment _ _) h0 h2, h', hx,
    fun s => ?_, fun s => ?_, ?_, ?_⟩
  · have := hM i (2 * Real.pi * s)
    push_cast at this
    rw [this]
    simp only [FundamentalGroup.planePath_apply, FundamentalGroup.planeSegment_apply, anglePoint]
    congr 2
    · simp
    · simp
      ring_nf
  · rw [hL i (2 * Real.pi * s)]
    simp only [FundamentalGroup.planePath_apply, FundamentalGroup.planeSegment_apply, anglePoint]
    congr 2
    · simp
      ring
    · simp
      ring_nf
  · convert FundamentalGroup.planePath_homotopic (T.continuous_anglePoint i) cm _ h0 h1
    exact Path.ext (funext hm)
  · convert FundamentalGroup.planePath_homotopic (T.continuous_anglePoint i) cl _ h0 h2
    exact Path.ext (funext hl)

/-- The point of a boundary torus with given unit complex numbers round the component and against
it. With these coordinates the torus is positive as the boundary of the exterior. -/
def phasePoint (T : Tube L) (i : Fin n) (p : Circle × Circle) : T.exterior :=
  T.anglePoint i (-Complex.arg p.2, Complex.arg p.1)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The coordinates on a boundary torus in terms of angles. -/
theorem phasePoint_exp (T : Tube L) (i : Fin n) (x y : ℝ) :
    T.phasePoint i (Circle.exp x, Circle.exp y) = T.anglePoint i (-y, x) := by
  refine Subtype.ext ?_
  have h := T.apply_int_mul_arg_exp i (-1) y (Complex.exp (x * Complex.I))
  change T i (-Complex.arg (Circle.exp y), Complex.exp (Complex.arg (Circle.exp x) * Complex.I)) =
    T i (-y, Complex.exp (x * Complex.I))
  rw [← Circle.coe_exp (Complex.arg _), Circle.exp_arg, Circle.coe_exp]
  simpa using h

/-- **A tube through a meridian and a longitude.**  Let `f` and `g` be closed curves of the torus
with a common base point. In the coordinates of the boundary of the exterior let `f` run `ε` times
round the component and `0` times along it, and `g` run `ε` times against it, for a sign `ε`. Then
the loops given by `f` and `g` are homotopic to the meridian and the reversed parallel of a tube
with the same exterior. -/
theorem exists_tube_of_degrees (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (i : Fin n) {x₀ : T.exterior} (m l : Path x₀ x₀)
    {f g : C(Circle, Circle × Circle)} (hfg : f 1 = g 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hm : ∀ s : unitInterval, m s = T.phasePoint i (f (Circle.exp (2 * Real.pi * s))))
    (hl : ∀ s : unitInterval, l s = T.phasePoint i (g (Circle.exp (2 * Real.pi * s))))
    (hf₁ : Circle.degree (.comp .fst f) = ε) (hf₂ : Circle.degree (.comp .snd f) = 0)
    (hg₂ : Circle.degree (.comp .snd g) = ε) :
    ∃ (L' : Link (𝓡 3) M n) (T' : Tube L') (m' l' : Path x₀ x₀),
      T'.PreservesOrientation o ∧ T'.exterior = T.exterior ∧
      (∀ s : unitInterval,
        (m' s : M) = T' i (0, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))) ∧
      (∀ s : unitInterval, (l' s : M) = T' i (-(2 * Real.pi * (s : ℝ)), 1)) ∧
      m.Homotopic m' ∧ l.Homotopic l' := by
  obtain ⟨k₁, hk₁⟩ := Surface.exists_eq_zpow_mul_exp (.comp .fst f)
  obtain ⟨k₂, hk₂⟩ := Surface.exists_eq_zpow_mul_exp (.comp .snd f)
  obtain ⟨l₁, hl₁⟩ := Surface.exists_eq_zpow_mul_exp (.comp .fst g)
  obtain ⟨l₂, hl₂⟩ := Surface.exists_eq_zpow_mul_exp (.comp .snd g)
  rw [hf₁] at hk₁
  simp only [hf₂, zpow_zero, one_mul] at hk₂
  rw [hg₂] at hl₂
  set k := Circle.degree (.comp .fst g)
  have he (z : Circle) : f z = (z ^ ε * Circle.exp (k₁ z), Circle.exp (k₂ z)) :=
    Prod.ext (hk₁ z) (hk₂ z)
  have he' (z : Circle) : g z = (z ^ k * Circle.exp (l₁ z), z ^ ε * Circle.exp (l₂ z)) :=
    Prod.ext (hl₁ z) (hl₂ z)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((he 1).symm.trans (hfg.trans (he' 1)))
  simp only [one_zpow, one_mul] at h₁ h₂
  obtain ⟨j₁, hj₁⟩ := Circle.exp_eq_exp.1 h₁
  obtain ⟨j₂, hj₂⟩ := Circle.exp_eq_exp.1 h₂
  have h2π : Circle.exp (2 * Real.pi) = 1 := Circle.exp_two_pi
  refine T.exists_tube_of_planePaths hT i m l (θ := -k₂ 1) (φ := k₁ 1) hε k
    { toFun s := (-k₂ (Circle.exp (2 * Real.pi * s)),
        ε * (2 * Real.pi * s) + k₁ (Circle.exp (2 * Real.pi * s)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [h2π, add_comm] }
    { toFun s := (-(ε * (2 * Real.pi * s) + l₂ (Circle.exp (2 * Real.pi * s)) +
          j₂ * (2 * Real.pi)),
        k * (2 * Real.pi * s) + l₁ (Circle.exp (2 * Real.pi * s)) + j₁ * (2 * Real.pi))
      continuous_toFun := by fun_prop
      source' := by simp [hj₁, hj₂]
      target' := by
        simp [h2π, hj₁, hj₂]
        constructor <;> ring } (fun s => ?_) fun s => ?_
  · rw [hm, he, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    exact T.phasePoint_exp i _ _
  · rw [hl, he', ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add,
      ← Circle.exp_add]
    refine (congrArg (T.phasePoint i) (Prod.ext ?_ ?_)).trans (T.phasePoint_exp i _ _)
    · exact Circle.exp_eq_exp.2 ⟨-j₁, by push_cast; ring⟩
    · exact Circle.exp_eq_exp.2 ⟨-j₂, by push_cast; ring⟩

end Knot.Tube

end
