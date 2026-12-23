/-
Regular projections of curves in Euclidean 3-space: almost every direction is regular.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Bases

/-!
# Regular projections

For finitely many `C²` curves in Euclidean 3-space, almost every direction `v` is *regular*: no
velocity of a curve is parallel to `v`, any two points of the curves on a line of direction `v`
are passed transversally (the two velocities and `v` are linearly independent), and no line of
direction `v` meets the curves in three points.  These are the conditions under which the
projection of a link along `v` is a link diagram.

The proof is a dimension count made with Sard's lemma in equal dimensions
(`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), applied to three maps of
3-space to itself:

* the cone over the velocities, `(t, r, _) ↦ r • γ' t`, whose derivative is singular everywhere;
* the cone over the secants, `(s, t, r) ↦ r • (γ₁ s - γ₂ t)`, whose regular points are the
  transverse pairs;
* the identity on a set that has an approximate tangent plane at each of its points (see
  `MeasureTheory.Measure.addHaar_eq_zero_of_isLittleO_functional`), used for the set of pairs
  `(s, t)` that extend to a collinear triple.

## Main results

* `MeasureTheory.Measure.addHaar_eq_zero_of_isLittleO_functional`: a set with an approximate
  tangent hyperplane at each point is a null set.
* `Knot.RegularProjection.volume_badDirections`: the non-regular directions form a null set.
* `Knot.RegularProjection.dense_regular_directions`: the regular directions are dense.
-/

open MeasureTheory Filter Topology Asymptotics

/-- A subset `s` of a finite-dimensional real normed space is Haar-null as soon as at each of its
points `x` some nonzero continuous linear functional `ξ x` is negligible along `s`:
`ξ x (y - x) = o(‖y - x‖)` as `y` tends to `x` within `s` (an approximate tangent hyperplane). -/
theorem MeasureTheory.Measure.addHaar_eq_zero_of_isLittleO_functional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} (ξ : E → (E →L[ℝ] ℝ))
    (hξ : ∀ x ∈ s, ξ x ≠ 0)
    (h : ∀ x ∈ s, (fun y => ξ x (y - x)) =o[𝓝[s] x] (fun y => y - x)) : μ s = 0 := by
  classical
  have hex : ∀ x : E, ∃ e : E, x ∈ s → ξ x e = 1 := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨e, he⟩ : ∃ e, ξ x e ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hξ x hx (ContinuousLinearMap.ext hcon)
      refine ⟨(ξ x e)⁻¹ • e, fun _ => ?_⟩
      simp [he]
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using hex
  set f' : E → (E →L[ℝ] E) := fun x => ContinuousLinearMap.id ℝ E - (ξ x).smulRight (e x) with hf'
  have h1 : ∀ x ∈ s, HasFDerivWithinAt (id : E → E) (f' x) s x := by
    intro x hx
    rw [hasFDerivWithinAt_iff_isLittleO]
    have h3 : (fun y => id y - id x - f' x (y - x)) = fun y => ξ x (y - x) • e x := by
      funext y
      simp [hf']
    rw [h3]
    have h4 : (fun y => ξ x (y - x) • e x) =O[𝓝[s] x] (fun y => ξ x (y - x)) := by
      refine Asymptotics.IsBigO.of_bound ‖e x‖ (Eventually.of_forall fun y => ?_)
      simp [norm_smul, mul_comm]
    exact h4.trans_isLittleO (h x hx)
  have h2 : ∀ x ∈ s, (f' x).det = 0 := by
    intro x hx
    by_contra hdet
    have hinj := (LinearMap.equivOfDetNeZero (f' x : E →ₗ[ℝ] E) hdet).injective
    have h0 : f' x (e x) = 0 := by simp [hf', he x hx]
    have h5 : e x = 0 := by
      apply hinj
      simpa using h0
    have h6 := he x hx
    rw [h5] at h6
    simp at h6
  have h7 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ h1 h2
  simpa using h7

namespace Knot.RegularProjection

/-- The `i`-th coordinate of Euclidean 3-space as a continuous linear functional. -/
noncomputable def coord (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
theorem coord_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : coord i x = x i :=
  rfl

/-- Chain rule for a curve composed with a coordinate of Euclidean space. -/
theorem hasStrictFDerivAt_comp_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ → F} {d : F} (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3))
    (h : HasStrictDerivAt c d (x i)) :
    HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => c (y i))
      ((coord i).smulRight d) x := by
  have h1 : HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i) (coord i) x :=
    (coord i).hasStrictFDerivAt
  have h2 := h.hasStrictFDerivAt.comp x h1
  have h3 : (coord i).smulRight d =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp (coord i) := by
    ext z
    simp
  rw [h3]
  exact h2

/-- The cone over the secants from the curve `c₁` to the curve `c₂`, in the coordinates
`x = (s, t, r) ↦ r • (c₁ s - c₂ t)`. -/
noncomputable def secantCone (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x 2 • (c₁ (x 0) - c₂ (x 1))

/-- The derivative of `secantCone` at a point where the secant vector is `a`, the two velocities
are `d₁` and `d₂` and the scalar is `r`. -/
noncomputable def secantConeDeriv (a d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (coord 2).smulRight a + r • ((coord 0).smulRight d₁ - (coord 1).smulRight d₂)

theorem hasStrictFDerivAt_secantCone {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d₁ d₂ : EuclideanSpace ℝ (Fin 3)} (x : EuclideanSpace ℝ (Fin 3))
    (h₁ : HasStrictDerivAt c₁ d₁ (x 0)) (h₂ : HasStrictDerivAt c₂ d₂ (x 1)) :
    HasStrictFDerivAt (secantCone c₁ c₂)
      (secantConeDeriv (c₁ (x 0) - c₂ (x 1)) d₁ d₂ (x 2)) x := by
  have h3 : HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (coord 2) x :=
    (coord 2).hasStrictFDerivAt
  have h4 := (hasStrictFDerivAt_comp_coord 0 x h₁).sub (hasStrictFDerivAt_comp_coord 1 x h₂)
  have h5 := h3.smul h4
  unfold secantCone secantConeDeriv
  rw [add_comm]
  exact h5

theorem secantConeDeriv_apply (a d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    secantConeDeriv a d₁ d₂ r z = z 2 • a + r • (z 0 • d₁ - z 1 • d₂) := by
  simp [secantConeDeriv]

/-- If the derivative of the secant cone is invertible, then the two velocities and the secant
vector are linearly independent. -/
theorem linearIndependent_of_det_secantConeDeriv_ne_zero {a d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (h : (secantConeDeriv a d₁ d₂ r).det ≠ 0) : LinearIndependent ℝ ![d₁, d₂, a] := by
  have hinj := (LinearMap.equivOfDetNeZero
    (secantConeDeriv a d₁ d₂ r : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      h).injective
  have hinj' : ∀ z : EuclideanSpace ℝ (Fin 3), secantConeDeriv a d₁ d₂ r z = 0 → z = 0 := by
    intro z hz
    apply hinj
    simpa using hz
  have hr : r ≠ 0 := by
    rintro rfl
    have := hinj' (EuclideanSpace.single 0 1) (by simp [secantConeDeriv_apply])
    simp at this
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp [Fin.sum_univ_three] at hg
  have hz := hinj' (!₂[g 0 / r, - g 1 / r, g 2]) (by
    rw [secantConeDeriv_apply]
    simp
    rw [← hg]
    simp [smul_sub, smul_smul, mul_div_cancel₀ _ hr]
    abel)
  have h0 : g 0 / r = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hz
  have h1 : - g 1 / r = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hz
  have h2 : g 2 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hz
  intro i
  fin_cases i
  · simpa [hr] using h0
  · simpa [hr] using h1
  · exact h2

theorem linearIndependent_smul_third {a b v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0)
    (h : LinearIndependent ℝ ![a, b, r • v]) : LinearIndependent ℝ ![a, b, v] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  simp [Fin.sum_univ_three] at hg
  have h1 := h ![g 0, g 1, g 2 / r] (by
    simp [Fin.sum_univ_three, smul_smul, div_mul_cancel₀ _ hr]
    exact hg)
  intro i
  fin_cases i
  · simpa using h1 0
  · simpa using h1 1
  · have := h1 2
    simpa [hr] using this

theorem linearIndependent_smul_third_iff {a b v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℝ ![a, b, r • v] ↔ LinearIndependent ℝ ![a, b, v] := by
  refine ⟨linearIndependent_smul_third hr, fun h => ?_⟩
  apply linearIndependent_smul_third (r := r⁻¹) (inv_ne_zero hr)
  rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- The critical values of the secant cone of two curves: the directions (with all their
multiples) along which the two curves have a non-transverse pair of points on a common line. -/
def secantCritical (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  secantCone c₁ c₂ '' {x | (secantConeDeriv (c₁ (x 0) - c₂ (x 1)) (deriv c₁ (x 0))
    (deriv c₂ (x 1)) (x 2)).det = 0}

/-- Sard's lemma for the secant cone: its critical values form a null set. -/
theorem volume_secantCritical {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) : volume (secantCritical c₁ c₂) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => secantConeDeriv (c₁ (x 0) - c₂ (x 1)) (deriv c₁ (x 0))
      (deriv c₂ (x 1)) (x 2)) (fun x _ => ?_) (fun x hx => hx)
  exact (hasStrictFDerivAt_secantCone x (h₁.hasStrictDerivAt one_ne_zero)
    (h₂.hasStrictDerivAt one_ne_zero)).hasFDerivAt.hasFDerivWithinAt

/-- Outside the critical values of the secant cone, every pair of distinct points of the two
curves on a line of direction `v` is transverse: the two velocities and `v` are linearly
independent. -/
theorem linearIndependent_of_notMem_secantCritical {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∉ secantCritical c₁ c₂) {s t r : ℝ} (hr : r ≠ 0)
    (h : c₁ s - c₂ t = r • v) : LinearIndependent ℝ ![deriv c₁ s, deriv c₂ t, v] := by
  apply linearIndependent_smul_third hr
  rw [← h]
  have hx : secantCone c₁ c₂ !₂[s, t, r⁻¹] = v := by
    simp [secantCone, h, smul_smul, inv_mul_cancel₀ hr]
  have hdet : (secantConeDeriv (c₁ s - c₂ t) (deriv c₁ s) (deriv c₂ t) r⁻¹).det ≠ 0 := by
    intro h0
    apply hv
    refine ⟨!₂[s, t, r⁻¹], ?_, hx⟩
    simpa using h0
  exact linearIndependent_of_det_secantConeDeriv_ne_zero hdet

/-- The cone over the values of a curve `d` (in applications the velocity of a curve), in the
coordinates `x = (t, r, _) ↦ r • d t`. -/
noncomputable def tangentCone (d : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x 1 • d (x 0)

/-- The cone over a differentiable curve in 3-space is a null set. -/
theorem volume_range_tangentCone {d : ℝ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ 1 d) :
    volume (Set.range (tangentCone d)) = 0 := by
  rw [← Set.image_univ]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => (coord 1).smulRight (d (x 0)) + x 1 • (coord 0).smulRight (deriv d (x 0)))
    (fun x _ => ?_) (fun x _ => ?_)
  · have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 1) (coord 1) x :=
      (coord 1).hasFDerivAt
    have h2 := (hasStrictFDerivAt_comp_coord 0 x
      (hd.hasStrictDerivAt (x := x 0) one_ne_zero)).hasFDerivAt
    have h3 := h1.smul h2
    rw [add_comm]
    exact h3.hasFDerivWithinAt
  · by_contra hdet
    have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
    have h0 : ((coord 1).smulRight (d (x 0)) + x 1 • (coord 0).smulRight (deriv d (x 0)))
        (EuclideanSpace.single 2 1) = 0 := by
      simp
    have h4 : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      apply hinj
      simp
    simp at h4

/-- A direction outside the cone over the velocities of a curve is not parallel to any nonzero
velocity of the curve. -/
theorem notMem_span_of_notMem_range_tangentCone {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∉ Set.range (tangentCone (deriv c))) {t : ℝ}
    (ht : deriv c t ≠ 0) : deriv c t ∉ Submodule.span ℝ {v} := by
  intro hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ht
    simpa using hr.symm
  apply hv
  refine ⟨!₂[t, r⁻¹, 0], ?_⟩
  simp [tangentCone, ← hr, smul_smul, inv_mul_cancel₀ hr0]

/-- Three linearly independent vectors of 3-space have dual functionals. -/
theorem exists_dual_of_linearIndependent {e : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ e) :
    ∃ φ : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), ∀ i j, φ i (e j) = if i = j then 1 else 0 := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank h (by simp)
  refine ⟨fun i => LinearMap.toContinuousLinearMap (b.coord i), fun i j => ?_⟩
  have hb : b j = e j := by simp [b]
  rw [← hb]
  simp [Finsupp.single_apply, eq_comm]

/-- The collinearity defect of three points, one on each of three curves, measured by a pair of
linear functionals: it vanishes when the two secant vectors are parallel. -/
noncomputable def collinearityDefect (c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3))
    (l m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  m (c₁ (y 0) - c₂ (y 1)) * l (c₂ (y 1) - c₃ (y 2)) -
    l (c₁ (y 0) - c₂ (y 1)) * m (c₂ (y 1) - c₃ (y 2))

theorem collinearityDefect_eq_zero {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (l m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) {y : EuclideanSpace ℝ (Fin 3)} {k : ℝ}
    (h : c₂ (y 1) - c₃ (y 2) = k • (c₁ (y 0) - c₂ (y 1))) :
    collinearityDefect c₁ c₂ c₃ l m y = 0 := by
  simp only [collinearityDefect, h, map_smul, smul_eq_mul]
  ring

/-- The derivative of the collinearity defect. -/
noncomputable def collinearityDefectDeriv (a b d₁ d₂ d₃ : EuclideanSpace ℝ (Fin 3))
    (l m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (m a • l.comp ((coord 1).smulRight d₂ - (coord 2).smulRight d₃) +
      l b • m.comp ((coord 0).smulRight d₁ - (coord 1).smulRight d₂)) -
    (l a • m.comp ((coord 1).smulRight d₂ - (coord 2).smulRight d₃) +
      m b • l.comp ((coord 0).smulRight d₁ - (coord 1).smulRight d₂))

theorem hasStrictFDerivAt_collinearityDefect {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d₁ d₂ d₃ : EuclideanSpace ℝ (Fin 3)} (l m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (h₁ : HasStrictDerivAt c₁ d₁ (y 0))
    (h₂ : HasStrictDerivAt c₂ d₂ (y 1)) (h₃ : HasStrictDerivAt c₃ d₃ (y 2)) :
    HasStrictFDerivAt (collinearityDefect c₁ c₂ c₃ l m)
      (collinearityDefectDeriv (c₁ (y 0) - c₂ (y 1)) (c₂ (y 1) - c₃ (y 2)) d₁ d₂ d₃ l m) y := by
  have hA := (hasStrictFDerivAt_comp_coord 0 y h₁).sub (hasStrictFDerivAt_comp_coord 1 y h₂)
  have hB := (hasStrictFDerivAt_comp_coord 1 y h₂).sub (hasStrictFDerivAt_comp_coord 2 y h₃)
  have hmA := m.hasStrictFDerivAt.comp y hA
  have hlA := l.hasStrictFDerivAt.comp y hA
  have hmB := m.hasStrictFDerivAt.comp y hB
  have hlB := l.hasStrictFDerivAt.comp y hB
  exact (hmA.mul hlB).sub (hlA.mul hmB)

theorem collinearityDefectDeriv_apply (a b d₁ d₂ d₃ : EuclideanSpace ℝ (Fin 3))
    (l m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    collinearityDefectDeriv a b d₁ d₂ d₃ l m z =
      (m a * l (z 1 • d₂ - z 2 • d₃) + l b * m (z 0 • d₁ - z 1 • d₂)) -
        (l a * m (z 1 • d₂ - z 2 • d₃) + m b * l (z 0 • d₁ - z 1 • d₂)) := by
  simp [collinearityDefectDeriv]

theorem norm_le_sum_abs (z : EuclideanSpace ℝ (Fin 3)) : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), sq_abs (z 0), sq_abs (z 1),
    sq_abs (z 2), mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1)),
    mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 2)),
    mul_nonneg (abs_nonneg (z 1)) (abs_nonneg (z 2))]

theorem abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z i

/-- Triples of parameters at which the three points `c₁ s`, `c₂ t`, `c₃ u` lie on a line, the
secant vectors being nonzero, with the outer pair transverse to the line. -/
def tripleSet (c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∃ k : ℝ, k ≠ 0 ∧ c₂ (y 1) - c₃ (y 2) = k • (c₁ (y 0) - c₂ (y 1)) ∧
    LinearIndependent ℝ ![deriv c₁ (y 0), deriv c₃ (y 2), c₁ (y 0) - c₂ (y 1)]}

/-- Near a point of the triple set, the third parameter is a Lipschitz function of the first
two along the triple set. -/
theorem exists_lipschitz_of_mem_tripleSet {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (h₃ : ContDiff ℝ 1 c₃)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : y₀ ∈ tripleSet c₁ c₂ c₃) :
    ∃ ε > 0, ∃ K : ℝ, 0 < K ∧ ∀ y ∈ tripleSet c₁ c₂ c₃, ∀ y' ∈ tripleSet c₁ c₂ c₃,
      dist y y₀ < ε → dist y' y₀ < ε → ‖y' - y‖ ≤ K * (|y' 0 - y 0| + |y' 1 - y 1|) := by
  obtain ⟨k, hk, hcol, hli⟩ := hy₀
  obtain ⟨φ, hφ⟩ := exists_dual_of_linearIndependent hli
  have hl1 : φ 1 (deriv c₁ (y₀ 0)) = 0 := by simpa using hφ 1 0
  have hl3 : φ 1 (deriv c₃ (y₀ 2)) = 1 := by simpa using hφ 1 1
  have hla : φ 1 (c₁ (y₀ 0) - c₂ (y₀ 1)) = 0 := by simpa using hφ 1 2
  have hma : φ 2 (c₁ (y₀ 0) - c₂ (y₀ 1)) = 1 := by simpa using hφ 2 2
  have hQ := hasStrictFDerivAt_collinearityDefect (φ 1) (φ 2) y₀
    (h₁.hasStrictDerivAt one_ne_zero) (h₂.hasStrictDerivAt one_ne_zero)
    (h₃.hasStrictDerivAt one_ne_zero)
  have hL : ∀ z : EuclideanSpace ℝ (Fin 3),
      collinearityDefectDeriv (c₁ (y₀ 0) - c₂ (y₀ 1)) (c₂ (y₀ 1) - c₃ (y₀ 2)) (deriv c₁ (y₀ 0))
        (deriv c₂ (y₀ 1)) (deriv c₃ (y₀ 2)) (φ 1) (φ 2) z =
      (1 + k) * φ 1 (deriv c₂ (y₀ 1)) * z 1 - z 2 := by
    intro z
    rw [collinearityDefectDeriv_apply, hcol]
    simp only [map_sub, map_smul, smul_eq_mul, hl1, hl3, hla, hma]
    ring
  have hev := hQ.isLittleO.def (c := 1 / 2) (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set q : ℝ := (1 + k) * φ 1 (deriv c₂ (y₀ 1)) with hq
  refine ⟨ε, hε, 2 * |q| + 2, by positivity, ?_⟩
  intro y hy y' hy' hd hd'
  have h0 := hball (y := (y', y)) (by simp [Prod.dist_eq, hd, hd'])
  have hQy : collinearityDefect c₁ c₂ c₃ (φ 1) (φ 2) y = 0 := by
    obtain ⟨k', _, hk', _⟩ := hy
    exact collinearityDefect_eq_zero _ _ hk'
  have hQy' : collinearityDefect c₁ c₂ c₃ (φ 1) (φ 2) y' = 0 := by
    obtain ⟨k', _, hk', _⟩ := hy'
    exact collinearityDefect_eq_zero _ _ hk'
  simp only [hQy, hQy', hL, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at h0
  have hn := norm_le_sum_abs (y' - y)
  simp only [PiLp.sub_apply] at hn h0
  have h2 : |y' 2 - y 2| ≤ |q * (y' 1 - y 1) - (y' 2 - y 2)| + |q| * |y' 1 - y 1| := by
    calc |y' 2 - y 2| = |q * (y' 1 - y 1) - (q * (y' 1 - y 1) - (y' 2 - y 2))| := by ring_nf
      _ ≤ |q * (y' 1 - y 1)| + |q * (y' 1 - y 1) - (y' 2 - y 2)| := abs_sub _ _
      _ = |q * (y' 1 - y 1) - (y' 2 - y 2)| + |q| * |y' 1 - y 1| := by rw [abs_mul]; ring
  nlinarith [abs_nonneg (y' 0 - y 0), abs_nonneg (y' 1 - y 1), abs_nonneg (y' 2 - y 2),
    abs_nonneg q, mul_nonneg (abs_nonneg q) (abs_nonneg (y' 1 - y 1)),
    mul_nonneg (abs_nonneg q) (abs_nonneg (y' 0 - y 0))]

/-- At each point `y` of the triple set a nonzero linear functional of the first two
coordinates is negligible along the triple set. -/
theorem exists_isLittleO_of_mem_tripleSet {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (h₃ : ContDiff ℝ 1 c₃)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ tripleSet c₁ c₂ c₃) :
    ∃ p q : ℝ, p ≠ 0 ∧
      (fun y' : EuclideanSpace ℝ (Fin 3) => p * (y' 0 - y 0) + q * (y' 1 - y 1))
        =o[𝓝[tripleSet c₁ c₂ c₃] y] (fun y' => y' - y) := by
  obtain ⟨k, hk, hcol, hli⟩ := id hy
  obtain ⟨φ, hφ⟩ := exists_dual_of_linearIndependent hli
  have hl1 : φ 0 (deriv c₁ (y 0)) = 1 := by simpa using hφ 0 0
  have hl3 : φ 0 (deriv c₃ (y 2)) = 0 := by simpa using hφ 0 1
  have hla : φ 0 (c₁ (y 0) - c₂ (y 1)) = 0 := by simpa using hφ 0 2
  have hma : φ 2 (c₁ (y 0) - c₂ (y 1)) = 1 := by simpa using hφ 2 2
  have hQ := (hasStrictFDerivAt_collinearityDefect (φ 0) (φ 2) y
    (h₁.hasStrictDerivAt one_ne_zero) (h₂.hasStrictDerivAt one_ne_zero)
    (h₃.hasStrictDerivAt one_ne_zero)).hasFDerivAt
  have hL : ∀ z : EuclideanSpace ℝ (Fin 3),
      collinearityDefectDeriv (c₁ (y 0) - c₂ (y 1)) (c₂ (y 1) - c₃ (y 2)) (deriv c₁ (y 0))
        (deriv c₂ (y 1)) (deriv c₃ (y 2)) (φ 0) (φ 2) z =
      - k * z 0 + (1 + k) * φ 0 (deriv c₂ (y 1)) * z 1 := by
    intro z
    rw [collinearityDefectDeriv_apply, hcol]
    simp only [map_sub, map_smul, smul_eq_mul, hl1, hl3, hla, hma]
    ring
  refine ⟨k, -((1 + k) * φ 0 (deriv c₂ (y 1))), hk, ?_⟩
  have hlo := hQ.isLittleO.mono (nhdsWithin_le_nhds (s := tripleSet c₁ c₂ c₃))
  refine hlo.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_mem_nhdsWithin] with y' hy'
  have hQy : collinearityDefect c₁ c₂ c₃ (φ 0) (φ 2) y = 0 := by
    exact collinearityDefect_eq_zero _ _ hcol
  have hQy' : collinearityDefect c₁ c₂ c₃ (φ 0) (φ 2) y' = 0 := by
    obtain ⟨k', _, hk', _⟩ := hy'
    exact collinearityDefect_eq_zero _ _ hk'
  rw [hQy, hQy', hL]
  simp only [PiLp.sub_apply]
  ring

/-- The part of the shadow of the triple set (its projection to the first two coordinates,
times the third axis) that comes from a small ball is a null set. -/
theorem volume_shadow_local {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (h₃ : ContDiff ℝ 1 c₃)
    {y₀ : EuclideanSpace ℝ (Fin 3)} {ε K : ℝ} (hK : 0 < K)
    (hlip : ∀ y ∈ tripleSet c₁ c₂ c₃, ∀ y' ∈ tripleSet c₁ c₂ c₃,
      dist y y₀ < ε → dist y' y₀ < ε → ‖y' - y‖ ≤ K * (|y' 0 - y 0| + |y' 1 - y 1|)) :
    volume {x : EuclideanSpace ℝ (Fin 3) |
      ∃ y ∈ tripleSet c₁ c₂ c₃, dist y y₀ < ε ∧ y 0 = x 0 ∧ y 1 = x 1} = 0 := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∃ y ∈ tripleSet c₁ c₂ c₃, dist y y₀ < ε ∧ y 0 = x 0 ∧ y 1 = x 1} with hS
  have hw : ∀ x : EuclideanSpace ℝ (Fin 3), ∃ y : EuclideanSpace ℝ (Fin 3),
      x ∈ S → (y ∈ tripleSet c₁ c₂ c₃ ∧ dist y y₀ < ε ∧ y 0 = x 0 ∧ y 1 = x 1) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y, hy⟩ := hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose w hw using hw
  have hpq : ∀ y : EuclideanSpace ℝ (Fin 3), ∃ p q : ℝ, y ∈ tripleSet c₁ c₂ c₃ → (p ≠ 0 ∧
      (fun y' : EuclideanSpace ℝ (Fin 3) => p * (y' 0 - y 0) + q * (y' 1 - y 1))
        =o[𝓝[tripleSet c₁ c₂ c₃] y] (fun y' => y' - y)) := by
    intro y
    by_cases hy : y ∈ tripleSet c₁ c₂ c₃
    · obtain ⟨p, q, hp⟩ := exists_isLittleO_of_mem_tripleSet h₁ h₂ h₃ hy
      exact ⟨p, q, fun _ => hp⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose p q hpq using hpq
  refine Measure.addHaar_eq_zero_of_isLittleO_functional volume
    (fun x => p (w x) • coord 0 + q (w x) • coord 1) (fun x hx => ?_) (fun x hx => ?_)
  · intro h0
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      f (EuclideanSpace.single 0 1)) h0
    simp at h1
    exact (hpq (w x) (hw x hx).1).1 h1
  · obtain ⟨hwT, hwd, hw0, hw1⟩ := hw x hx
    have hbound : ∀ x' ∈ S, ‖w x' - w x‖ ≤ 2 * K * ‖x' - x‖ := by
      intro x' hx'
      obtain ⟨hwT', hwd', hw0', hw1'⟩ := hw x' hx'
      have h2 := hlip (w x) hwT (w x') hwT' hwd hwd'
      rw [hw0, hw1, hw0', hw1'] at h2
      have h3 := abs_coord_le_norm (x' - x) 0
      have h4 := abs_coord_le_norm (x' - x) 1
      simp only [PiLp.sub_apply] at h3 h4
      nlinarith
    have htend : Tendsto w (𝓝[S] x) (𝓝[tripleSet c₁ c₂ c₃] (w x)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun x' hx' => (hw x' hx').1⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_nhdsWithin_of_forall hbound) ?_
      have hc : Continuous fun x' : EuclideanSpace ℝ (Fin 3) => 2 * K * ‖x' - x‖ := by
        fun_prop
      have := hc.tendsto x
      simp only [sub_self, norm_zero, mul_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hlo := ((hpq (w x) hwT).2).comp_tendsto htend
    have hbig : (fun x' => w x' - w x) =O[𝓝[S] x] (fun x' => x' - x) := by
      refine IsBigO.of_bound (2 * K) (eventually_nhdsWithin_of_forall fun x' hx' => ?_)
      exact hbound x' hx'
    refine (hlo.trans_isBigO hbig).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_mem_nhdsWithin] with x' hx'
    obtain ⟨hwT', hwd', hw0', hw1'⟩ := hw x' hx'
    simp [hw0, hw1, hw0', hw1']

/-- The shadow of the triple set: all `x` whose first two coordinates are those of a point of
the triple set. -/
def tripleShadow (c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ y ∈ tripleSet c₁ c₂ c₃, y 0 = x 0 ∧ y 1 = x 1}

/-- The shadow of the triple set of three `C¹` curves is a null set. -/
theorem volume_tripleShadow {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (h₃ : ContDiff ℝ 1 c₃) :
    volume (tripleShadow c₁ c₂ c₃) = 0 := by
  classical
  have hloc : ∀ y₀ : EuclideanSpace ℝ (Fin 3), ∃ ε : ℝ, y₀ ∈ tripleSet c₁ c₂ c₃ → (0 < ε ∧
      volume {x : EuclideanSpace ℝ (Fin 3) |
        ∃ y ∈ tripleSet c₁ c₂ c₃, dist y y₀ < ε ∧ y 0 = x 0 ∧ y 1 = x 1} = 0) := by
    intro y₀
    by_cases hy₀ : y₀ ∈ tripleSet c₁ c₂ c₃
    · obtain ⟨ε, hε, K, hK, hlip⟩ := exists_lipschitz_of_mem_tripleSet h₁ h₂ h₃ hy₀
      exact ⟨ε, fun _ => ⟨hε, volume_shadow_local h₁ h₂ h₃ hK hlip⟩⟩
    · exact ⟨0, fun h => absurd h hy₀⟩
  choose ε hε using hloc
  obtain ⟨t, hts, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y₀ => Metric.ball y₀ (ε y₀)) (s := tripleSet c₁ c₂ c₃)
    (fun y₀ hy₀ => mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y₀ (hε y₀ hy₀).1))
  have hsub : tripleShadow c₁ c₂ c₃ ⊆ ⋃ y₀ ∈ t, {x : EuclideanSpace ℝ (Fin 3) |
      ∃ y ∈ tripleSet c₁ c₂ c₃, dist y y₀ < ε y₀ ∧ y 0 = x 0 ∧ y 1 = x 1} := by
    rintro x ⟨y, hy, h0, h1⟩
    obtain ⟨y₀, hy₀, hmem⟩ := Set.mem_iUnion₂.1 (hcover hy)
    exact Set.mem_iUnion₂.2 ⟨y₀, hy₀, y, hy, Metric.mem_ball.1 hmem, h0, h1⟩
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff htc).2 fun y₀ hy₀ => (hε y₀ (hts hy₀)).2

/-- The directions of the lines that meet the three curves in three points, the outer two
transversally (with all their multiples). -/
def tripleDirections (c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  secantCone c₁ c₂ '' tripleShadow c₁ c₂ c₃

theorem volume_tripleDirections {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (h₃ : ContDiff ℝ 1 c₃) :
    volume (tripleDirections c₁ c₂ c₃) = 0 := by
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (volume_tripleShadow h₁ h₂ h₃)
  intro x _
  exact (hasStrictFDerivAt_secantCone x (h₁.hasStrictDerivAt one_ne_zero)
    (h₂.hasStrictDerivAt one_ne_zero)).hasFDerivAt.differentiableAt.differentiableWithinAt

/-- A direction `v` outside the critical values of the secant cone of the outer pair and outside
the triple directions carries no line meeting the three curves in three distinct points. -/
theorem not_collinear_of_notMem {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hv₂ : v ∉ secantCritical c₁ c₃)
    (hv₃ : v ∉ tripleDirections c₁ c₂ c₃) {s t u a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (h₁₂ : c₁ s - c₂ t = a • v) (h₂₃ : c₂ t - c₃ u = b • v) : False := by
  have h₁₃ : c₁ s - c₃ u = (a + b) • v := by
    rw [add_smul, ← h₁₂, ← h₂₃]
    abel
  have hli := linearIndependent_of_notMem_secantCritical hv₂ hab h₁₃
  apply hv₃
  refine ⟨!₂[s, t, a⁻¹], ⟨!₂[s, t, u], ⟨b / a, div_ne_zero hb ha, ?_, ?_⟩, by simp, by simp⟩, ?_⟩
  · simp [h₁₂, h₂₃, smul_smul, div_mul_cancel₀ _ ha]
  · have h4 := (linearIndependent_smul_third_iff ha).2 hli
    rw [← h₁₂] at h4
    simpa using h4
  · simp [secantCone, h₁₂, smul_smul, inv_mul_cancel₀ ha]

/-- The directions that are not regular for a family of curves in 3-space, by one of the three
failures: parallel to a tangent, a non-transverse pair of points on a line of this direction, or
three points on such a line. -/
def badDirections {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ((⋃ i, Set.range (tangentCone (deriv (γ i)))) ∪ ⋃ i, ⋃ j, secantCritical (γ i) (γ j)) ∪
    ⋃ i, ⋃ j, ⋃ k, tripleDirections (γ i) (γ j) (γ k)

/-- The non-regular directions of a family of `C²` curves form a null set. -/
theorem volume_badDirections {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, ContDiff ℝ 2 (γ i)) : volume (badDirections γ) = 0 := by
  have h1 : ∀ i, ContDiff ℝ 1 (γ i) := fun i => (hγ i).of_le (by norm_num)
  have h2 : ∀ i, ContDiff ℝ 1 (deriv (γ i)) := fun i => by
    have h3 : ContDiff ℝ (1 + 1) (γ i) := by
      rw [one_add_one_eq_two]
      exact hγ i
    exact h3.deriv'
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact measure_iUnion_null fun i => volume_range_tangentCone (h2 i)
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      volume_secantCritical (h1 i) (h1 j)
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun k =>
      volume_tripleDirections (h1 i) (h1 j) (h1 k)

/-- **Regular projections exist.**  For finitely many `C²` curves in Euclidean 3-space, the
directions `v` with the following three properties form a dense set:

* `v` is parallel to no nonzero velocity of a curve;
* whenever two points of the curves differ by a nonzero multiple of `v`, the two velocities
  there and `v` are linearly independent;
* no three points of the curves differ pairwise by nonzero multiples of `v`.

These are the conditions for the projection along `v` to be an immersion whose only multiple
points are transversal double points. -/
theorem dense_regular_directions {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, ContDiff ℝ 2 (γ i)) :
    Dense {v : EuclideanSpace ℝ (Fin 3) |
      (∀ i t, deriv (γ i) t ≠ 0 → deriv (γ i) t ∉ Submodule.span ℝ {v}) ∧
      (∀ i j s t, ∀ r : ℝ, r ≠ 0 → γ i s - γ j t = r • v →
        LinearIndependent ℝ ![deriv (γ i) s, deriv (γ j) t, v]) ∧
      ∀ i j k s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → γ i s - γ j t = a • v →
        γ j t - γ k u ≠ b • v} := by
  have hd : Dense (badDirections γ)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null (volume_badDirections hγ))
  refine hd.mono fun v hv => ?_
  simp only [badDirections, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or,
    not_exists] at hv
  obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
  refine ⟨fun i t ht => notMem_span_of_notMem_range_tangentCone (hv1 i) ht,
    fun i j s t r hr h => linearIndependent_of_notMem_secantCritical (hv2 i j) hr h,
    fun i j k s t u a b ha hb hab h₁₂ h₂₃ => ?_⟩
  exact not_collinear_of_notMem (hv2 i k) (hv3 i j k) ha hb hab h₁₂ h₂₃

end Knot.RegularProjection
