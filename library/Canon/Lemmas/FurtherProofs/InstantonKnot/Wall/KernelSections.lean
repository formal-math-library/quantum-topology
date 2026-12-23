/-
The kernel of the linearised equation of anti-self-duality for the line bundle near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.KernelForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusSections

/-!
# The kernel of the linearised equation near the wall

The forms in the kernel are given by the sections of the line bundle on the product of the sphere
and the torus which are antiholomorphic along the sphere and holomorphic along the torus.  These are
the products of such sections on the factors, so they form a complex plane.

## Main result

* `FurtherProofs.InstantonKnot.exists_kernelEquiv`: the kernel.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

private theorem LineBundle.isParallel_mul (L : LineBundle T) (c : ℂ) :
    IsParallel L.toMetricBundle L.toMetricBundle (LinearMap.mulLeft ℝ c) where
  turn {k x} _ p := by
    simp only [toMetricBundle, rotation_apply, LinearMap.mulLeft_apply]
    ring
  form {k x} _ i p := by
    simp only [toMetricBundle, LinearMap.smul_apply, LinearMap.mulLeft_apply, Complex.real_smul]
    ring

private theorem LineBundle.isSmooth_mul_add (L : LineBundle T) {f g : M → ℂ}
    (hf : L.toMetricBundle.IsSmooth f) (hg : L.toMetricBundle.IsSmooth g) (a b : ℂ) :
    L.toMetricBundle.IsSmooth (fun x => a * f x + b * g x) ∧ ∀ i x,
      L.toMetricBundle.deriv i (fun x => a * f x + b * g x) x =
        a * L.toMetricBundle.deriv i f x + b * L.toMetricBundle.deriv i g x := by
  have h1 := (L.isParallel_mul a).isSmooth hf
  have h2 := (L.isParallel_mul b).isSmooth hg
  refine ⟨h1.add h2, fun i x => (MetricBundle.deriv_add (h1.isDiffAt x) (h2.isDiffAt x)).trans ?_⟩
  rw [(L.isParallel_mul a).deriv (hf.isDiffAt x), (L.isParallel_mul b).deriv (hg.isDiffAt x)]
  rfl

/-- The equations for a section of the line bundle are equations along the factors. -/
private theorem equation_wallLine {r : ℝ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ}
    (hf : (wallLine r).toMetricBundle.IsSmooth f)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ((wallLine r).toMetricBundle.deriv 0 f p = Complex.I * (wallLine r).toMetricBundle.deriv 1 f p ↔
      hopfLine.toMetricBundle.deriv 0 (fun x => f (x, p.2)) p.1 =
        Complex.I * hopfLine.toMetricBundle.deriv 1 (fun x => f (x, p.2)) p.1) ∧
    ((wallLine r).toMetricBundle.deriv 2 f p =
        -(Complex.I * (wallLine r).toMetricBundle.deriv 3 f p) ↔
      squareLine.toMetricBundle.deriv 0 (fun y => f (p.1, y)) p.2 =
        -(Complex.I * squareLine.toMetricBundle.deriv 1 (fun y => f (p.1, y)) p.2)) := by
  have h0 : (wallLine r).toMetricBundle = MetricBundle.stretch (T := wallFrame) (wallStretch r)
      (LineBundle.toMetricBundle (T := wallFrame) (hopfLine.prod squareLine)) :=
    LineBundle.toMetricBundle_stretch (T := wallFrame) (hopfLine.prod squareLine) (wallStretch r)
  have h (i : Fin 4) : (wallLine r).toMetricBundle.deriv i f p = ![1, 1, Real.exp r, Real.exp r] i •
      (LineBundle.toMetricBundle (T := wallFrame) (hopfLine.prod squareLine)).deriv i f p := by
    refine (congrArg (fun F => F.deriv i f p) h0).trans
      ((MetricBundle.deriv_stretch (T := wallFrame) _ _ _ _ _).trans ?_)
    simp [wallStretch, MetricFrame.IsSurfaceTimesPlane.planeStretch, Matrix.diagonal_apply]
  have h1 := LineBundle.deriv_prod_castAdd hopfLine squareLine hf
  have h2 := LineBundle.deriv_prod_natAdd hopfLine squareLine hf
  rw [← h1, ← h1, ← h2, ← h2, h, h, h, h]
  constructor
  · show (1 : ℝ) • _ = Complex.I * (1 : ℝ) • _ ↔ _
    rw [one_smul, one_smul]
    rfl
  · show Real.exp r • _ = -(Complex.I * Real.exp r • _) ↔ _
    rw [mul_smul_comm, ← smul_neg, (smul_right_injective ℂ (Real.exp_ne_zero r)).eq_iff]
    rfl

/-- The sections which solve the equations form a complex plane. -/
private theorem exists_wallSections (r : ℝ) : ∃ f : ℂ × ℂ →ₗ[ℂ]
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ, Function.Injective f ∧
      ∀ g, (∃ c, f c = g) ↔ (wallLine r).toMetricBundle.IsSmooth g ∧ ∀ p,
        (wallLine r).toMetricBundle.deriv 0 g p =
          Complex.I * (wallLine r).toMetricBundle.deriv 1 g p ∧
        (wallLine r).toMetricBundle.deriv 2 g p =
          -(Complex.I * (wallLine r).toMetricBundle.deriv 3 g p) := by
  obtain ⟨θ, hθ, hθ0, hθ1, hθ2⟩ := exists_squareLine_section
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := exists_hopfLine_sections
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hθ0
  let f : ℂ × ℂ →ₗ[ℂ] sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℂ :=
    { toFun := fun c p => (c.1 * φ 0 p.1 + c.2 * φ 1 p.1) * θ p.2
      map_add' := fun c d => by
        funext p
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      map_smul' := fun a c => by
        funext p
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨f, ?_, fun g => ⟨?_, fun hg => ?_⟩⟩
  · refine (injective_iff_map_eq_zero f).2 fun c hc => ?_
    have h := Fintype.linearIndependent_iff.1 hφ ![c.1, c.2] (funext fun x => by
      simpa [Fin.sum_univ_two] using
        (mul_eq_zero.1 (congrFun hc (x, y))).resolve_right hy)
    exact Prod.ext (h 0) (h 1)
  · rintro ⟨c, rfl⟩
    obtain ⟨h1, h2⟩ := hopfLine.isSmooth_mul_add (hφ1 0).1 (hφ1 1).1 c.1 c.2
    have h3 : (wallLine r).toMetricBundle.IsSmooth (f c) :=
      LineBundle.isSmooth_prod_mul hopfLine squareLine h1 hθ
    refine ⟨h3, fun p => ⟨(equation_wallLine h3 p).1.2 ?_, (equation_wallLine h3 p).2.2 ?_⟩⟩
    · obtain ⟨-, h4⟩ := hopfLine.isSmooth_mul_add (hφ1 0).1 (hφ1 1).1 (c.1 * θ p.2) (c.2 * θ p.2)
      have h5 : (fun x => f c (x, p.2)) =
          fun x => c.1 * θ p.2 * φ 0 x + c.2 * θ p.2 * φ 1 x := funext fun x => by
        show (c.1 * φ 0 x + c.2 * φ 1 x) * θ p.2 = _
        ring
      rw [h5, h4, h4, (hφ1 0).2, (hφ1 1).2]
      ring
    · have h4 (i : Fin 2) := (squareLine.isParallel_mul (c.1 * φ 0 p.1 + c.2 * φ 1 p.1)).deriv
        (hθ.isDiffAt p.2) i
      refine (h4 0).trans (Eq.trans ?_ (congrArg (fun z => -(Complex.I * z)) (h4 1)).symm)
      rw [hθ1, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
      ring
  · have h1 := (hopfLine.isParallel_mul (θ y)⁻¹).isSmooth
      (LineBundle.isSmooth_left hopfLine squareLine hg.1 y)
    have h2 (x) (i : Fin 2) := (hopfLine.isParallel_mul (θ y)⁻¹).deriv
      ((LineBundle.isSmooth_left hopfLine squareLine hg.1 y).isDiffAt x) i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hφ2 _ h1 fun x => by
      refine (h2 x 0).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (h2 x 1)).symm)
      have h3 := (equation_wallLine hg.1 (x, y)).1.1 (hg.2 (x, y)).1
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, h3]
      ring)
    refine ⟨(c 0, c 1), funext fun p => ?_⟩
    obtain ⟨a, ha⟩ := hθ2 (fun y => g (p.1, y))
      (LineBundle.isSmooth_right hopfLine squareLine hg.1 p.1)
      fun q => (equation_wallLine hg.1 (p.1, q)).2.1 (hg.2 (p.1, q)).2
    have h3 : c 0 * φ 0 p.1 + c 1 * φ 1 p.1 = (θ y)⁻¹ * g (p.1, y) := by
      simpa [Fin.sum_univ_two] using congrFun hc p.1
    show (c 0 * φ 0 p.1 + c 1 * φ 1 p.1) * θ p.2 = g p
    have h4 : g (p.1, y) = a * θ y := congrFun ha y
    have h5 : g p = a * θ p.2 := congrFun ha p.2
    rw [h3, h4, h5]
    have h6 : θ y ≠ 0 := hy
    field_simp

/-- **The kernel of the linearised equation** for the line bundle is a complex plane. -/
theorem exists_kernelEquiv (r : ℝ) :
    ∃ e : (ℂ × ℂ) ≃L[ℝ] (wallLine r).toMetricBundle.formDeformation.ker, ∀ (c : ℂ) ψ,
      (wallLine r).toMetricBundle.forms.jetValue (e (c • ψ)).1 =ᵐ[(wallMetric r).volume]
        fun x => c • (wallLine r).toMetricBundle.forms.jetValue (e ψ).1 x := by
  have h := exists_wallSections r
  obtain ⟨f, hf, hf'⟩ := h
  have h := (hasConstantCurvature_wallLine r).exists_equiv_ker (isSurfaceTimesPlane_wallMetric r)
    (by simp) (by norm_num) (by positivity) (f := f.restrictScalars ℝ) hf hf'
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun c ψ => ?_⟩
  filter_upwards [he (c • ψ), he ψ] with x h1 h2
  refine h1.trans (Eq.trans ?_ (congrArg (c • ·) h2).symm)
  ext i
  fin_cases i <;> simp [typeForm, mul_left_comm]

end FurtherProofs.InstantonKnot
