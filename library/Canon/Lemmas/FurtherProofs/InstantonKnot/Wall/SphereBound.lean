/-
The curvature of connections over products with the round sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.OddSphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Sphere

/-!
# Products with a sphere

The bundle of a product of line bundles over the product of the round sphere with a surface is odd
on the spheres.  So the curvature of every connection along the spheres is large, and its mean over
the product is bounded below by the area of the surface.

## Main result

* `FurtherProofs.InstantonKnot.pi_mul_volume_le_integral_norm_curvature`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
  {T : MetricFrame I M 2} {T' : MetricFrame I' N n} {F : QuaternionBundle (T.prod T')}
  {A : M × N → PiLp 2 fun _ : Fin (2 + n) => ℍ[ℝ]}

private theorem curvature_self (i : Fin (2 + n)) (p : M × N) : F.curvature A i i p = 0 := by
  linear_combination (norm := module) (1 / 2 : ℝ) • F.curvature_swap A i i p

/-- The curvature on two vectors along the first surface. -/
private theorem sum_append_smul_curvature (u v : Fin 2 → ℝ) (p : M × N) :
    ∑ i, ∑ j, ((Fin.append u 0 : Fin (2 + n) → ℝ) i * (Fin.append v 0 : Fin (2 + n) → ℝ) j) •
      F.curvature A i j p = (u 0 * v 1 - u 1 * v 0) •
        F.curvature A (Fin.castAdd n 0) (Fin.castAdd n 1) p := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_two, Pi.zero_apply,
    mul_zero, zero_mul, zero_smul, Finset.sum_const_zero, add_zero, curvature_self,
    F.curvature_swap A (Fin.castAdd n 1) (Fin.castAdd n 0)]
  module

/-- The curvature along the first surface is smooth. -/
private theorem isSmooth_curvature [BoundarylessManifold I M] [BoundarylessManifold I' N]
    (hA : F.forms.IsSmooth A) :
    F.IsSmooth (F.curvature A (Fin.castAdd n 0) (Fin.castAdd n 1)) := fun k p hp => by
  refine (contMDiffAt_subtype_iff.1 ((PropertyP.contMDiff_curvature
    ((T.prod T').isLocalFrameOn_gaugeFrame k) (fun i y => QuaternionBundle.isSmoothAt_forms_iff.1
      (hA.isSmoothAt y) i) (Fin.castAdd n 0) (Fin.castAdd n 1) ⟨p, hp⟩).congr_of_eventuallyEq
        (.of_forall fun y => ?_))).contMDiffWithinAt
  have h := ((Matrix.mem_specialOrthogonalGroup_iff).1 (T.turn_mem k.1 (y : M × N).1)).2
  rw [Matrix.det_fin_two] at h
  have h1 : (T.prod T').turn k (y : M × N) =
    productTurn (T.turn k.1 (y : M × N).1) (T'.turn k.2 (y : M × N).2) := rfl
  rw [← QuaternionBundle.sum_turn_curvature (hA.isDiffAt y), h1]
  simp only [Fin.sum_univ_add, productTurn_castAdd_castAdd, productTurn_castAdd_natAdd,
    Fin.sum_univ_two, mul_zero, zero_mul, zero_smul, Finset.sum_const_zero, add_zero,
    curvature_self, map_zero, smul_zero, F.curvature_swap A (Fin.castAdd n 1) (Fin.castAdd n 0),
    map_neg]
  show F.turn k y _ = _
  linear_combination (norm := module) -h • F.turn k y
    (F.curvature A (Fin.castAdd n 0) (Fin.castAdd n 1) y)

end Curvature

/-- The square root of a phase, as a quaternion. -/
private def halfTurn (t : ℝ) : ℍ[ℝ] := ofPair (Circle.exp (t / 2)) 0

private theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn := by
  refine contDiff_ofPair.comp (.prodMk ?_ contDiff_const)
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul contDiff_const).cexp

private theorem norm_halfTurn (t : ℝ) : ‖halfTurn t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', one_pow]
  simp only [halfTurn, re_ofPair, imI_ofPair, imJ_ofPair, imK_ofPair, Complex.zero_re,
    Complex.zero_im]
  linear_combination normSq_circle (Circle.exp (t / 2))

private theorem halfTurn_add (t : ℝ) : halfTurn (t + 2 * π) = -halfTurn t := by
  have h : (Circle.exp ((t + 2 * π) / 2) : ℂ) = -Circle.exp (t / 2) := by
    rw [add_div, mul_div_cancel_left₀ _ two_ne_zero, Circle.exp_add, Circle.coe_mul]
    simp [Circle.coe_exp]
  rw [halfTurn, h]
  ext <;> simp [halfTurn]

private theorem halfTurn_mul (t : ℝ) {c d : Circle} (h : (d : ℂ) = Complex.exp (t * Complex.I) * c)
    (p : ℍ[ℝ]) : halfTurn t * lineTurn c p = lineTurn d p * halfTurn t := by
  have h1 : Complex.exp (t * Complex.I) = (Circle.exp (t / 2) : ℂ) * Circle.exp (t / 2) := by
    rw [← Circle.coe_mul, ← Circle.exp_add, add_halves, Circle.coe_exp]
  have h2 := normSq_circle (Circle.exp (t / 2))
  rw [lineTurn_apply, lineTurn_apply, h, h1, halfTurn]
  generalize (Circle.exp (t / 2) : ℂ) = s at *
  ext <;> simp
  · ring
  · ring
  · linear_combination -(s.re * ((c : ℂ).re * p.imJ - (c : ℂ).im * p.imK) -
      s.im * ((c : ℂ).re * p.imK + (c : ℂ).im * p.imJ)) * h2
  · linear_combination -(s.re * ((c : ℂ).re * p.imK + (c : ℂ).im * p.imJ) +
      s.im * ((c : ℂ).re * p.imJ - (c : ℂ).im * p.imK)) * h2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N]

section Sphere

variable {T : MetricFrame (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2} {L : LineBundle T}
  {T' : MetricFrame I' N 2} {L' : LineBundle T'}
  {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × N → PiLp 2 fun _ : Fin (2 + 2) => ℍ[ℝ]}

/-- The curvature over one sphere, as the union of two discs. -/
private theorem pi_le_integral_norm_curvature (hA : (L.prod L').toQuaternionBundle.IsConnection A)
    {k l : T.Index} {φ ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {u v : ℂ → ℂ → Fin 2 → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ) (hψ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ)
    (hu : ∀ z w, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ z w = ∑ i, u z w i • T.frame i (φ z))
    (hv : ∀ z w, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ z w = ∑ i, v z w i • T.frame i (ψ z))
    (hk : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ T.source k)
    (hl : ∀ z ∈ closedBall (0 : ℂ) 1, ψ z ∈ T.source l) (h : ∀ z : ℂ, ‖z‖ = 1 → φ z = ψ z)
    (hphase : ∀ t : ℝ, ((L.phase l (φ (Complex.exp (t * Complex.I))) : Circle) : ℂ) =
      Complex.exp (t * Complex.I) * L.phase k (φ (Complex.exp (t * Complex.I)))) (y : N) :
    π ≤ (∫ z in closedBall 0 1, |u z 1 0 * u z Complex.I 1 - u z 1 1 * u z Complex.I 0| *
        ‖(L.prod L').toQuaternionBundle.curvature A 0 1 (φ z, y)‖) +
      ∫ z in closedBall 0 1, |v z 1 0 * v z Complex.I 1 - v z 1 1 * v z Complex.I 0| *
        ‖(L.prod L').toQuaternionBundle.curvature A 0 1 (ψ z, y)‖ := by
  have hd {χ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {w : ℂ → ℂ → Fin 2 → ℝ}
      (hχ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ)
      (hw : ∀ z a, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ z a = ∑ i, w z a i • T.frame i (χ z)) (z a : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod I') (fun z => (χ z, y)) z a =
        ∑ i, (Fin.append (w z a) 0 : Fin (2 + 2) → ℝ) i • (T.prod T').frame i (χ z, y) := by
    refine Eq.trans ?_ (sum_smul_productFrame _ _).symm
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
    refine (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) × E' => L a)
      (mfderiv_prodMk ((hχ z).mdifferentiableAt (by simp)) mdifferentiableAt_const)).trans ?_
    refine Prod.ext (hw z a) ((congrArg (fun L : ℂ →L[ℝ] E' => L a) mfderiv_const).trans ?_)
    exact (Finset.sum_eq_zero (s := Finset.univ) (f := fun j => (0 : ℝ) • (T'.frame j y : E'))
      fun j _ => zero_smul ℝ _).symm
  refine (QuaternionBundle.pi_le_integral_norm_curvature hA (hφ.prodMk contMDiff_const)
    (hψ.prodMk contMDiff_const) (hd hφ hu) (hd hψ hv) (k := (k, T'.index y))
    (l := (l, T'.index y)) (fun z hz => ⟨hk z hz, T'.mem_source_index y⟩)
    (fun z hz => ⟨hl z hz, T'.mem_source_index y⟩) (fun z hz => by rw [h z hz])
    contDiff_halfTurn norm_halfTurn halfTurn_add fun t p => halfTurn_mul t ?_ p).trans_eq ?_
  · show ((L.phase l _ * L'.phase _ y : Circle) : ℂ) =
      _ * ((L.phase k _ * L'.phase _ y : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_mul, hphase, mul_assoc]
  · refine congrArg₂ (· + ·) (integral_congr_ae (.of_forall fun z => ?_))
      (integral_congr_ae (.of_forall fun z => ?_)) <;>
    · refine (congrArg norm (sum_append_smul_curvature _ _ _)).trans (norm_smul _ _)

end Sphere

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] [SecondCountableTopology N]

/-- **The curvature over the spheres** of a product, on which the bundle is odd. -/
theorem pi_mul_volume_le_integral_norm_curvature {T' : MetricFrame I' N 2} (L' : LineBundle T')
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × N → PiLp 2 fun _ : Fin (2 + 2) => ℍ[ℝ]}
    (hA : (hopfLine.prod L').toQuaternionBundle.IsConnection A) :
    π * T'.volume.real univ ≤ ∫ p, ‖(hopfLine.prod L').toQuaternionBundle.curvature A 0 1 p‖
      ∂(roundSphere.prod T').volume := by
  have hc : Continuous fun p => ‖(hopfLine.prod L').toQuaternionBundle.curvature A 0 1 p‖ :=
    continuous_iff_continuousAt.2 fun p =>
      ((isSmooth_curvature hA.1).isSmoothAt p).continuousAt_norm
  obtain ⟨k, l, φ, ψ, u, v, hφ, hψ, hu, hv, hk, hl, h, hphase, hint⟩ := exists_hopfDiscs
  have hi : Integrable (fun p => ‖(hopfLine.prod L').toQuaternionBundle.curvature A 0 1 p‖)
      (roundSphere.volume.prod T'.volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MetricFrame.volume_prod, integral_prod_symm _ hi, mul_comm, ← smul_eq_mul, ← integral_const]
  exact integral_mono (integrable_const _) hi.integral_prod_right fun y =>
    (pi_le_integral_norm_curvature hA hφ hψ hu hv hk hl h hphase y).trans_eq
      (hint _ (hc.comp (.prodMk_left y))).symm

end FurtherProofs.InstantonKnot
