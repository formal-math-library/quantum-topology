/-
The axial gauge of a connection form on a cube in three-space and its bounds.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.CubeFamily
import Canon.Lemmas.Gauge.RadialGauge.Conjugation

/-!
# The axial gauge on a cube

A connection form on a cube in three-space is axial when its first component vanishes, its second
one where the first coordinate does, and its third one where the first two do.  Every form with
skew-adjoint values is carried to an axial one by a unitary gauge which is one at the origin, and
the components of an axial form are bounded to the order to which its curvature is, as their
derivatives along the coordinate lines of the gauge are components of the curvature.

## Main definitions

* `GaugeAnalysis.formCurvature`, `GaugeAnalysis.IsAxial`.

## Main results

* `GaugeAnalysis.exists_axialGauge`: existence of the gauge.
* `GaugeAnalysis.isBoundedFamily_of_axial`: the bounds.
-/

open Set Filter Gauge.RadialGauge Gauge.RemovableSingularity
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The curvature of a connection form in coordinates. -/
def formCurvature (a : Fin 3 → R3 → 𝔸) (μ ν : Fin 3) (x : R3) : 𝔸 :=
  fderiv ℝ (a ν) x (EuclideanSpace.single μ 1) - fderiv ℝ (a μ) x (EuclideanSpace.single ν 1) +
    (a μ x * a ν x - a ν x * a μ x)

/-- The form is axial on `U`. -/
def IsAxial (a : Fin 3 → R3 → 𝔸) (U : Set R3) : Prop :=
  (∀ x ∈ U, a 0 x = 0) ∧ (∀ x ∈ U, x 0 = 0 → a 1 x = 0) ∧
    ∀ x ∈ U, x 0 = 0 → x 1 = 0 → a 2 x = 0

/-- The projections preserve boundedness. -/
theorem IsBoundedFamily.comp_coordProj {ι : Type*} {r : ℝ} {k : ℕ} {f : ι → R3 → 𝔸} (ν : Fin 3)
    (hf : IsBoundedFamily k f (cube 3 r)) :
    IsBoundedFamily k (fun t x => f t (coordProj ν x)) (cube 3 r) :=
  hf.comp_right (isOpen_cube r) isOpen_univ (coordProj ν).contDiff.contDiffOn
    (K := Metric.closedBall 0 (|r| * 3)) (isCompact_closedBall _ _)
    (fun _ hx => mem_closedBall_zero_iff.2 (norm_le_of_mem_cube hx)) (subset_univ _)
    fun _ hx => coordProj_mem_cube hx ν

/-- **Bounds from the derivatives along the lines of the gauge.**  Axial forms are bounded to the
order to which the derivatives along the first coordinate, and on the plane where it vanishes that
of the last component along the second one, are.  Both are linear in the form. -/
theorem isBoundedFamily_of_axial_lines {ι : Type*} {r : ℝ} {k : ℕ} {a : ι → Fin 3 → R3 → 𝔸}
    (ha : ∀ t μ, ContDiffOn ℝ ∞ (a t μ) (cube 3 r)) (hax : ∀ t, IsAxial (a t) (cube 3 r))
    (hv : ∀ ν, IsBoundedFamily k
      (fun t x => fderiv ℝ (a t ν) x (EuclideanSpace.single 0 1)) (cube 3 r))
    (hw : IsBoundedFamily k
      (fun t x => fderiv ℝ (a t 2) (coordProj 0 x) (EuclideanSpace.single 1 1)) (cube 3 r))
    (μ : Fin 3) : IsBoundedFamily k (fun t => a t μ) (cube 3 r) := by
  have hc := isOpen_cube (n := 3) r
  have hproj : ∀ (ν : Fin 3) x, coordProj ν x ν = 0 := fun ν x => by simp [coordProj_apply]
  have h0 : IsBoundedFamily k (fun t => a t 0) (cube 3 r) :=
    (IsBoundedFamily.const hc (0 : 𝔸)).congr fun t x hx => (hax t).1 x hx
  have h1 : IsBoundedFamily k (fun t => a t 1) (cube 3 r) := by
    refine IsBoundedFamily.of_fderiv_coord 0 (fun t => ha t 1) (hv 1)
      ((IsBoundedFamily.const hc (0 : 𝔸)).congr fun t x hx => ?_)
    exact (hax t).2.1 _ (coordProj_mem_cube hx 0) (hproj 0 x)
  have h2 : IsBoundedFamily k (fun t x => a t 2 (coordProj 0 x)) (cube 3 r) := by
    refine IsBoundedFamily.of_fderiv_coord 1
      (fun t => (ha t 2).comp (coordProj 0).contDiff.contDiffOn fun x hx => coordProj_mem_cube hx 0)
      (hw.congr fun t x hx => ?_)
      ((IsBoundedFamily.const hc (0 : 𝔸)).congr fun t x hx => ?_)
    · have hd : DifferentiableAt ℝ (a t 2) (coordProj 0 x) :=
        ((ha t 2).differentiableOn (by simp)).differentiableAt
          (hc.mem_nhds (coordProj_mem_cube hx 0))
      rw [show (fun y => a t 2 (coordProj 0 y)) = a t 2 ∘ coordProj 0 from rfl,
        fderiv_comp x hd (coordProj 0).differentiableAt, (coordProj 0).fderiv]
      simp [coordProj_single]
    · refine (hax t).2.2 _ (coordProj_mem_cube (coordProj_mem_cube hx 1) 0) (hproj 0 _) ?_
      simp [coordProj_apply]
  have h3 : IsBoundedFamily k (fun t => a t 2) (cube 3 r) :=
    IsBoundedFamily.of_fderiv_coord 0 (fun t => ha t 2) (hv 2) h2
  fin_cases μ
  · exact h0
  · exact h1
  · exact h3

/-- The curvature of an axial form along the first coordinate is linear. -/
theorem IsAxial.formCurvature_zero {a : Fin 3 → R3 → 𝔸} {r : ℝ} (ha : IsAxial a (cube 3 r))
    {x : R3} (hx : x ∈ cube 3 r) (ν : Fin 3) :
    formCurvature a 0 ν x = fderiv ℝ (a ν) x (EuclideanSpace.single 0 1) := by
  have hd0 : fderiv ℝ (a 0) x = 0 := by
    rw [(eventuallyEq_of_mem ((isOpen_cube r).mem_nhds hx) fun y hy => ha.1 y hy).fderiv_eq]
    exact fderiv_const_apply (0 : 𝔸)
  simp [formCurvature, hd0, ha.1 x hx]

/-- The last component of the curvature of an axial form is linear on the plane where the first
coordinate vanishes. -/
theorem IsAxial.formCurvature_slice {a : Fin 3 → R3 → 𝔸} {r : ℝ} (ha : IsAxial a (cube 3 r))
    (hd : DifferentiableOn ℝ (a 1) (cube 3 r)) {x : R3} (hx : x ∈ cube 3 r) :
    formCurvature a 1 2 (coordProj 0 x) =
      fderiv ℝ (a 2) (coordProj 0 x) (EuclideanSpace.single 1 1) := by
  have hc := isOpen_cube (n := 3) r
  have hm := coordProj_mem_cube hx 0
  have hproj : ∀ y, coordProj (n := 3) 0 y 0 = 0 := fun y => by simp [coordProj_apply]
  have hs : fderiv ℝ (a 1) (coordProj 0 x) (EuclideanSpace.single 2 1) = 0 := by
    have hg : (fun y => a 1 (coordProj 0 y)) =ᶠ[𝓝 x] fun _ => (0 : 𝔸) :=
      eventuallyEq_of_mem (hc.mem_nhds hx) fun y hy =>
        ha.2.1 _ (coordProj_mem_cube hy 0) (hproj y)
    have h := congrArg (fun L : R3 →L[ℝ] 𝔸 => L (EuclideanSpace.single 2 1)) hg.fderiv_eq
    rw [show (fun y => a 1 (coordProj 0 y)) = a 1 ∘ coordProj 0 from rfl,
      fderiv_comp x (hd.differentiableAt (hc.mem_nhds hm)) (coordProj 0).differentiableAt,
      (coordProj 0).fderiv] at h
    simpa [coordProj_single] using h
  simp [formCurvature, hs, ha.2.1 _ hm (hproj x)]

/-- **Bounds in an axial gauge.**  Axial forms are bounded to the order to which their curvatures
are. -/
theorem isBoundedFamily_of_axial {ι : Type*} {r : ℝ} {k : ℕ} {a : ι → Fin 3 → R3 → 𝔸}
    (ha : ∀ t μ, ContDiffOn ℝ ∞ (a t μ) (cube 3 r)) (hax : ∀ t, IsAxial (a t) (cube 3 r))
    (hF : ∀ μ ν, IsBoundedFamily k (fun t => formCurvature (a t) μ ν) (cube 3 r)) (μ : Fin 3) :
    IsBoundedFamily k (fun t => a t μ) (cube 3 r) :=
  isBoundedFamily_of_axial_lines ha hax
    (fun ν => (hF 0 ν).congr fun t _ hx => ((hax t).formCurvature_zero hx ν).symm)
    (((hF 1 2).comp_coordProj 0).congr fun t _ hx =>
      ((hax t).formCurvature_slice ((ha t 1).differentiableOn (by simp)) hx).symm) μ

variable [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [FiniteDimensional ℝ 𝔸]

/-- **The axial gauge.**  A form with skew-adjoint values on a cube is carried to an axial one by
a unitary gauge that is one at the origin. -/
theorem exists_axialGauge {r : ℝ} (hr : 0 < r) {A : Fin 3 → R3 → 𝔸}
    (hA : ∀ μ, ContDiffOn ℝ ∞ (A μ) (cube 3 r))
    (hskew : ∀ μ, ∀ x ∈ cube 3 r, star (A μ x) = -A μ x) :
    ∃ u : R3 → 𝔸, ContDiffOn ℝ ∞ u (cube 3 r) ∧ (∀ x ∈ cube 3 r, u x ∈ unitary 𝔸) ∧ u 0 = 1 ∧
      IsAxial (fun μ => transformed u (A μ) (EuclideanSpace.single μ 1)) (cube 3 r) := by
  have hcomplete : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hc := isOpen_cube (n := 3) r
  let ℓ : Fin 3 → R3 →L[ℝ] ℝ := fun μ => EuclideanSpace.proj μ
  have hℓ : ∀ μ, ℓ μ (EuclideanSpace.single μ 1) = 1 := fun μ => by simp [ℓ]
  have hseg : ∀ μ, ∀ x ∈ cube 3 r, ∀ τ ∈ uIcc (0 : ℝ) (ℓ μ x),
      x + (τ - ℓ μ x) • EuclideanSpace.single μ 1 ∈ cube 3 r := fun μ x hx τ hτ ν => by
    have hτ' : |τ| ≤ |x μ| := by simpa [ℓ] using abs_sub_left_of_mem_uIcc hτ
    rcases eq_or_ne ν μ with rfl | h
    · simpa [ℓ] using hτ'.trans_lt (hx ν)
    · simpa [ℓ, h] using hx ν
  choose u hu hud hu1 using fun μ => exists_verticalTransport hc (hℓ μ) (hseg μ) (hA μ)
  have hstar : Differentiable ℝ fun a : 𝔸 => star a * a :=
    ((starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).differentiable).mul differentiable_id
  have huU : ∀ μ, ∀ x ∈ cube 3 r, u μ x ∈ unitary 𝔸 := fun μ x hx => by
    have h1 : star (u μ x) * u μ x = 1 := by
      have := apply_eq_of_invariant (φ := fun a => star a * a) (hℓ μ) (hseg μ)
        (fun y hy => ((hu μ).differentiableOn (by simp)).differentiableAt (hc.mem_nhds hy))
        (hud μ) (hu1 μ) hstar (fun y hy => ?_) hx
      · simpa using this
      · have hs := ((starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).toContinuousLinearMap.hasFDerivAt (x := u μ y)).mul'
          (hasFDerivAt_id (u μ y))
        rw [show (fun a : 𝔸 => star a * a) =
            (⇑(starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).toContinuousLinearMap : 𝔸 → 𝔸) * (id : 𝔸 → 𝔸) from rfl,
          hs.fderiv]
        simp [star_mul, hskew μ y hy, mul_assoc]
    have h2 : Function.Surjective (LinearMap.mulLeft ℝ (u μ x)) := by
      refine LinearMap.injective_iff_surjective.1 fun p q hpq => ?_
      simpa [← mul_assoc, h1] using congrArg (star (u μ x) * ·) hpq
    obtain ⟨z, hz⟩ := h2 1
    have hz' : u μ x * z = 1 := hz
    refine Unitary.mem_iff.2 ⟨h1, ?_⟩
    calc u μ x * star (u μ x) = u μ x * (star (u μ x) * (u μ x * z)) := by rw [hz', mul_one]
      _ = u μ x * z := by rw [← mul_assoc (star _), h1, one_mul]
      _ = 1 := hz'
  set π₀ := coordProj (n := 3) 0
  set π₁ : R3 →L[ℝ] R3 := (coordProj 1).comp (coordProj 0) with hπ₁
  have hπ₀m : MapsTo π₀ (cube 3 r) (cube 3 r) := fun x hx => coordProj_mem_cube hx 0
  have hπ₁m : MapsTo π₁ (cube 3 r) (cube 3 r) := fun x hx =>
    coordProj_mem_cube (coordProj_mem_cube hx 0) 1
  refine ⟨fun x => u 0 x * u 1 (π₀ x) * u 2 (π₁ x),
    ((hu 0).mul ((hu 1).comp π₀.contDiff.contDiffOn hπ₀m)).mul
      ((hu 2).comp π₁.contDiff.contDiffOn hπ₁m),
    fun x hx => mul_mem (mul_mem (huU 0 x hx) (huU 1 _ (hπ₀m hx))) (huU 2 _ (hπ₁m hx)), ?_, ?_⟩
  · have h0 := zero_mem_cube (n := 3) hr
    simp [hu1 _ 0 h0, π₀, π₁, ℓ]
  -- the derivative of the product along a coordinate vector
  have key : ∀ x ∈ cube 3 r, ∀ μ : Fin 3,
      fderiv ℝ (fun y => u 0 y * u 1 (π₀ y) * u 2 (π₁ y)) x (EuclideanSpace.single μ 1) =
        u 0 x * u 1 (π₀ x) * fderiv ℝ (u 2) (π₁ x) (π₁ (EuclideanSpace.single μ 1)) +
          (u 0 x * fderiv ℝ (u 1) (π₀ x) (π₀ (EuclideanSpace.single μ 1)) +
            fderiv ℝ (u 0) x (EuclideanSpace.single μ 1) * u 1 (π₀ x)) * u 2 (π₁ x) := by
    intro x hx μ
    have hd : ∀ ν, ∀ y ∈ cube 3 r, DifferentiableAt ℝ (u ν) y := fun ν y hy =>
      ((hu ν).differentiableOn (by simp)).differentiableAt (hc.mem_nhds hy)
    have ha := hd 0 x hx
    have hb : DifferentiableAt ℝ (fun y => u 1 (π₀ y)) x :=
      (hd 1 _ (hπ₀m hx)).comp x π₀.differentiableAt
    have he : DifferentiableAt ℝ (fun y => u 2 (π₁ y)) x :=
      (hd 2 _ (hπ₁m hx)).comp x π₁.differentiableAt
    rw [fderiv_mul_apply (ha.fun_mul hb) he, fderiv_mul_apply ha hb,
      show (fun y => u 1 (π₀ y)) = u 1 ∘ π₀ from rfl,
      show (fun y => u 2 (π₁ y)) = u 2 ∘ π₁ from rfl,
      fderiv_comp x (hd 1 _ (hπ₀m hx)) π₀.differentiableAt,
      fderiv_comp x (hd 2 _ (hπ₁m hx)) π₁.differentiableAt, π₀.fderiv, π₁.fderiv]
    rfl
  -- on the level of the first coordinate the first factor is constant along the others
  have hzero : ∀ μ ν : Fin 3, ν ≠ μ → ∀ x ∈ cube 3 r, x μ = 0 →
      fderiv ℝ (u μ) x (EuclideanSpace.single ν 1) = 0 := by
    intro μ ν hν x hx hxμ
    have hev : (fun y => u μ (coordProj μ y)) =ᶠ[𝓝 x] fun _ => (1 : 𝔸) :=
      eventuallyEq_of_mem (hc.mem_nhds hx) fun y hy =>
        hu1 μ _ (coordProj_mem_cube hy μ) (by simp [ℓ, coordProj_apply])
    have hfix : coordProj μ x = x := by
      ext i
      rcases eq_or_ne i μ with rfl | h <;> simp [coordProj_apply, *]
    have h := congrArg (fun L : R3 →L[ℝ] 𝔸 => L (EuclideanSpace.single ν 1)) hev.fderiv_eq
    rw [show (fun y => u μ (coordProj μ y)) = u μ ∘ coordProj μ from rfl,
      fderiv_comp x (((hu μ).differentiableOn (by simp)).differentiableAt
        (hc.mem_nhds (hfix.symm ▸ hx))) (coordProj μ).differentiableAt,
      (coordProj μ).fderiv] at h
    simpa [coordProj_single, hν, hfix] using h
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, fun x hx h0 h1 => ?_⟩
  · simp only [transformed]
    rw [key x hx 0]
    simp [π₀, π₁, coordProj_single, hud 0 x hx, mul_assoc]
  · have hp : π₀ x = x := by
      ext i
      rcases eq_or_ne i 0 with rfl | h <;> simp [π₀, coordProj_apply, *]
    simp only [transformed]
    rw [key x hx 1]
    simp [hp, π₀, π₁, coordProj_single, hu1 0 x hx h0, hud 1 x hx,
      hzero 0 1 (by decide) x hx h0, mul_assoc]
  · have hp : π₀ x = x := by
      ext i
      rcases eq_or_ne i 0 with rfl | h <;> simp [π₀, coordProj_apply, *]
    have hp1 : π₁ x = x := by
      ext i
      rw [hπ₁, ContinuousLinearMap.comp_apply, show coordProj 0 x = x from hp]
      rcases eq_or_ne i 1 with rfl | h <;> simp [coordProj_apply, *]
    simp only [transformed]
    rw [key x hx 2]
    simp [hp, hp1, π₀, π₁, coordProj_single, hu1 0 x hx h0,
      hu1 1 x hx h1, hud 2 x hx, hzero 0 2 (by decide) x hx h0,
      hzero 1 2 (by decide) x hx h1, mul_assoc]

end GaugeAnalysis
