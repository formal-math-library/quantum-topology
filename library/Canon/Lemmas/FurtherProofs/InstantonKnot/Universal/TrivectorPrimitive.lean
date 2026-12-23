/-
One-forms on the connections over a manifold which are given by forms of degree `n - 3`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RecentreCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bianchi
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PairForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointFormChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Trivector

/-!
# The one-form of a trivector on the connections

On an oriented Riemannian manifold of dimension `n` the forms of degree `n - 3` correspond to the
antisymmetric fields `ζ i j k`.  Such a field with compact support gives a one-form on the
connections of a bundle, the integral of the product of `ζ` with a variation of the connection and
the curvature.  It does not change under gauge transformations.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.trivectorPrimitive`: the one-form.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isExtDeriv_trivectorPrimitive`: its exterior
  derivative.
* `FurtherProofs.InstantonKnot.QuaternionBundle.trivectorPrimitive_covForm`: its values on
  covariant derivatives.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Functions of three indices whose cyclic sums are zero are orthogonal to antisymmetric fields. -/
theorem IsTrivector.sum_mul_eq_zero
    {ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hζ : IsTrivector T ζ) (x : M) {u : Fin n → Fin n → Fin n → ℝ}
    (hu : ∀ i j k, u i j k + u j k i + u k i j = 0) : ∑ i, ∑ j, ∑ k, ζ x i j k * u i j k = 0 := by
  have e1 := hζ.sum_mul_swap_right x u
  have e2 := hζ.sum_mul_swap_left x u
  have e3 := hζ.sum_mul_swap_left x fun i j k => u i k j
  have e4 := hζ.sum_mul_swap_right x fun i j k => u j i k
  have e5 (i j k : Fin n) : ζ x i j k * u k i j =
      -(ζ x i j k * u i j k) - ζ x i j k * u j k i := by
    linear_combination ζ x i j k * hu i j k
  simp only [e5, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at e4
  linarith

namespace QuaternionBundle

/-- The integral of the product of `ζ` with a variation of the connection and the curvature. -/
def trivectorPrimitive (F : QuaternionBundle T)
    (ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :
    SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1 :=
  .ofLinear fun A => linearIntegral T.volume ∘ₗ LinearMap.pi fun x => ∑ i, ∑ j, ∑ k,
    ζ x i j k • innerₗ ℍ[ℝ] (F.curvature A j k x) ∘ₗ componentAt x i

variable {F : QuaternionBundle T}
  {ζ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The values of the one-form. -/
theorem trivectorPrimitive_eq (b : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.trivectorPrimitive ζ A b = linearIntegral T.volume fun x => ∑ i, ∑ j, ∑ k,
      ζ x i j k * ⟪F.curvature A j k x, b 0 x i⟫ := by
  refine congrArg (linearIntegral T.volume) (funext fun x => ?_)
  simp [componentAt]

/-- The one-form sees the connections near the support of `ζ` only. -/
theorem seesOnly_trivectorPrimitive {K : Set M} (hK : tsupport ζ ⊆ interior K) :
    (F.trivectorPrimitive ζ).SeesOnly K := by
  intro A A' b b' hA hb
  rw [trivectorPrimitive_eq, trivectorPrimitive_eq]
  refine congrArg (linearIntegral T.volume) (funext fun x => ?_)
  by_cases hx : x ∈ tsupport ζ
  · have h1 : A =ᶠ[𝓝 x] A' := Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 (hK hx)) hA
    simp only [curvature_congr h1, hb 0 (interior_subset (hK hx))]
  · simp [image_eq_zero_of_notMem_tsupport hx]

variable [I.Boundaryless]

/-- The one-form does not change under gauge transformations. -/
theorem trivectorPrimitive_gaugeTransform {u : M → ℍ[ℝ]}
    {b : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    F.trivectorPrimitive ζ (F.gaugeTransform u A) (fun i => conjForm u (b i)) =
      F.trivectorPrimitive ζ A b := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  simp only [trivectorPrimitive_eq, curvature_gaugeTransform (hA.1.isDiffAt _) (hu.1.isSmoothAt _)
    (h0 _), conjForm, inner_conj (h0 _)]

variable [T2Space M] [SigmaCompactSpace M] (hζ : IsTrivector T ζ)
include hζ

/-- **The exterior derivative of the one-form** is the integral of the product of the divergence of
`ζ` with `⟪b ∧ c⟫`, up to a factor. -/
theorem isExtDeriv_trivectorPrimitive {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2}
    (h : ∀ A b c, F.forms.IsSmooth A → F.forms.IsSmooth b → F.forms.IsSmooth c → Ω A ![b, c] =
      ∫ x, ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j *
        ⟪b x i, c x j⟫ ∂T.volume) :
    F.forms.IsExtDeriv univ (F.trivectorPrimitive ζ) ((-2 : ℝ) • Ω) := by
  refine MetricBundle.isExtDeriv_ofLinear fun {P _ _ _ U B} hU hB _ => ?_
  have hd (w : P) := hB.fderiv hU w
  have hq := F.isParallelPairing_innerForm.forms.flip.forms.flip
  have h1 (w : P) := hq.isSmoothFamily (hd w) (isSmoothFamily_curvatureForm hU hB)
  have h2 (w p : P) (x : M) : ⟪ζ x, (mapForm n ∘ₗ (mapForm n ∘ₗ innerForm n ℍ[ℝ]).flip).flip
      (fderiv ℝ (fun q => B q x) p w) (F.curvatureForm (B p) x)⟫ = ∑ i, ∑ j, ∑ k, ζ x i j k *
        ⟪fderiv ℝ (fun q => B q x) p w i, F.curvature (B p) j k x⟫ := by
    rw [PiLp.inner_apply]
    simp only [inner_eq_sum_mul]
    rfl
  refine ⟨fun w p => F.trivectorForm ζ B p w, fun w p hp => ?_, fun w => ?_, fun p hp v w => ?_⟩
  · have h3 := hζ.isSmooth.integrable_inner hζ.hasCompactSupport ((h1 w).isSmooth hp)
    simp only [h2] at h3
    refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (linearIntegral_apply h3)
    simp [componentAt, real_inner_comm]
  · have h3 := (h1 w).contDiffOn_integral_inner hU hζ.isSmooth hζ.hasCompactSupport
    simp only [h2] at h3
    exact h3
  · exact (fderiv_trivectorForm_sub hζ hU hB hp v w).trans (congrArg (-2 * ·)
      (h _ _ _ (hB.isSmooth hp) ((hd v).isSmooth hp) ((hd w).isSmooth hp)).symm)

/-- **The value on a covariant derivative**, by the identity of Bianchi. -/
theorem trivectorPrimitive_covForm {ξ : M → ℍ[ℝ]} {b : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) (hξ : F.IsSmooth ξ) (hb : b 0 = F.covForm A ξ) :
    F.trivectorPrimitive ζ A b =
      -∫ x, ∑ i, ∑ j, (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i j *
        ⟪ξ x, F.curvature A i j x⟫ ∂T.volume := by
  let G := F.recentre hA.1
  have hG : G.curvature 0 = F.curvature A := by rw [curvature_recentre hA, add_zero]
  have hW : G.forms.forms.IsSmooth (G.curvatureForm 0) :=
    isSmooth_curvatureForm MetricBundle.isSmooth_zero
  have hξ' : G.IsSmooth ξ := hξ
  have hq := G.isParallelPairing_innerForm.forms
  have hc := hq.isSmooth hξ' hW
  have h1 := MetricBundle.integral_inner_divergence _ hc hζ.isSmooth (.inr hζ.hasCompactSupport)
  have h2 (x : M) : ⟪ζ x, (MetricBundle.trivial T ℝ).forms.forms.gradient
      (fun x => (mapForm n ∘ₗ innerForm n ℍ[ℝ]) (ξ x) (G.curvatureForm 0 x)) x⟫ =
        ∑ i, ∑ j, ∑ k, ζ x i j k * ⟪F.curvature A j k x, F.covForm A ξ x i⟫ := by
    have h3 (i j k : Fin n) : (MetricBundle.trivial T ℝ).forms.forms.gradient
        (fun x => (mapForm n ∘ₗ innerForm n ℍ[ℝ]) (ξ x) (G.curvatureForm 0 x)) x i j k =
          ⟪F.curvature A j k x, F.covForm A ξ x i⟫ +
            ⟪ξ x, G.forms.forms.deriv i (G.curvatureForm 0) x j k⟫ := by
      rw [MetricBundle.gradient_apply, hq.deriv (hξ'.isDiffAt x) (hW.isDiffAt x),
        deriv_recentre, ← hG, real_inner_comm]
      rfl
    have h4 := hζ.sum_mul_eq_zero x fun i j k => by
      simpa only [inner_add_right, inner_zero_right] using
        congrArg (fun v => ⟪ξ x, v⟫) (G.deriv_curvatureForm_add i j k x)
    rw [PiLp.inner_apply]
    simp only [inner_eq_sum_mul, h3, mul_add, Finset.sum_add_distrib]
    exact (congrArg _ h4).trans (add_zero _)
  have h5 := hζ.isSmooth.integrable_inner hζ.hasCompactSupport (MetricBundle.isSmooth_gradient hc)
  simp only [h2] at h5
  simp only [real_inner_comm (ζ _), h2] at h1
  rw [trivectorPrimitive_eq, hb, linearIntegral_apply h5, ← neg_eq_iff_eq_neg.2 h1]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))
  beta_reduce
  rw [real_inner_comm, inner_eq_sum_mul, ← hG]
  rfl

end QuaternionBundle

end FurtherProofs.InstantonKnot

end
