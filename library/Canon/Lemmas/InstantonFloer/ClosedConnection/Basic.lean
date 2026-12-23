/-
The coefficient in a smooth frame depends continuously on the tangent vector.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.ClosedConnection.Core
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.ClosedCurveVelocity

/-!
# Connections in a frame: lemmas: basic lemmas

* `InstantonFloer.Closed.existsUnique_holonomy`: along a continuously differentiable curve a
  continuous connection form has exactly one parallel transport to the time `2π`.
* `InstantonFloer.Closed.holonomy_gaugeTransform`: the holonomy of a gauge transform.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coefficient in a smooth frame depends continuously on the tangent vector. -/
theorem continuous_frame_coeff_comp {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (a : ι) {X : Type*} [TopologicalSpace X]
    {s : X → TangentBundle I M} (hs : Continuous s) :
    Continuous fun z => he.coeff a (s z).proj (s z).2 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  set x₀ := (s z₀).proj
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hW : ∀ j, ContinuousAt (fun y => (t ⟨y, e j y⟩).2) x₀ := fun j =>
    ((Bundle.contMDiffAt_section x₀).1 (he.contMDiffAt isOpen_univ (mem_univ x₀) j)).continuousAt
  let A : M → (ι → ℝ) →L[ℝ] E := fun y =>
    ∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight (t ⟨y, e j y⟩).2
  have hA : ContinuousAt A x₀ := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
      (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)).continuous.continuousAt.comp (hW j)
  let eqv : ∀ y (hy : y ∈ t.baseSet), (ι → ℝ) ≃L[ℝ] E := fun y hy =>
    (((he.toBasisAt (mem_univ y)).equivFun.symm).trans
      (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv).toContinuousLinearEquiv
  have heqv : ∀ y (hy : y ∈ t.baseSet) (c : ι → ℝ),
      eqv y hy c = (t ⟨y, ∑ j, c j • e j y⟩).2 := by
    intro y hy c
    show (t.continuousLinearEquivAt ℝ y hy) ((he.toBasisAt (mem_univ y)).equivFun.symm c) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [IsLocalFrameOn.toBasisAt_coe]
    rfl
  have hAeq : ∀ y (hy : y ∈ t.baseSet), A y = (eqv y hy : (ι → ℝ) →L[ℝ] E) := by
    intro y hy
    ext c
    rw [ContinuousLinearEquiv.coe_coe, heqv y hy c]
    show (∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight
      (t ⟨y, e j y⟩).2) c = (t.continuousLinearEquivAt ℝ y hy) (∑ j, c j • e j y)
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have hproj : ContinuousAt (fun z => (s z).proj) z₀ :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp hs).continuousAt
  have hsrc : s z₀ ∈ t.source := t.mem_source.2 hx₀
  have hfib : ContinuousAt (fun z => (t (s z)).2) z₀ :=
    continuous_snd.continuousAt.comp ((t.continuousAt hsrc).comp hs.continuousAt)
  have hinv : ContinuousAt (fun z => ContinuousLinearMap.inverse (A (s z).proj)) z₀ := by
    have h1 : ContinuousAt ContinuousLinearMap.inverse (A x₀) := by
      rw [hAeq x₀ hx₀]
      exact (contDiffAt_map_inverse (n := 1) _).continuousAt
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse) h1
      (ContinuousAt.comp (g := A) (f := fun z => (s z).proj) hA hproj)
  refine ((continuous_apply a).continuousAt.comp (hinv.clm_apply hfib)).congr ?_
  filter_upwards [hproj.eventually (t.open_baseSet.mem_nhds hx₀)] with z hz
  rw [Function.comp_apply, hAeq _ hz, ContinuousLinearMap.inverse_equiv]
  suffices h : (eqv _ hz).symm (t (s z)).2 = fun j => he.coeff j (s z).proj (s z).2 from
    congrFun h a
  rw [ContinuousLinearEquiv.symm_apply_eq, heqv _ hz]
  refine congrArg Prod.snd (congrArg t (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
  conv_lhs => rw [← (he.toBasisAt (mem_univ (s z).proj)).sum_repr (s z).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsLocalFrameOn.coeff, dif_pos (mem_univ _), IsLocalFrameOn.toBasisAt_coe]
  rfl

end Manifold

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

section Transport

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Along a continuously differentiable curve a continuous form has a continuous coefficient. -/
theorem continuous_alongCurve {A : Form M} (hA : ∀ a, Continuous (A a)) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) : Continuous (alongCurve e A c) := by
  refine continuous_finsetSum _ fun a _ => ?_
  have h1 : Continuous fun τ : ℝ => e.isFrame.coeff a (c τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ)) :=
    Manifold.continuous_frame_coeff_comp e.isFrame a
      (s := fun τ : ℝ => tangentMap 𝓘(ℝ, ℝ) (𝓡 3) c ⟨τ, (1 : ℝ)⟩)
      ((hc.continuous_tangentMap le_rfl).comp Manifold.continuous_unitSection)
  exact h1.smul ((hA a).comp hc.continuous)

/-- A continuous connection form has exactly one parallel transport along a continuously
differentiable curve, as far as its value at the time `2π` goes. -/
theorem existsUnique_holonomy {A : Form M} (hA : ∀ a, Continuous (A a)) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) :
    ∃! w, ∃ u, IsTransport e A c u ∧ u (2 * Real.pi) = w := by
  have hα := continuous_alongCurve e hA hc
  obtain ⟨G, hG0, hG⟩ := @LinearEquationLine.exists_solution ℍ[ℝ] _ _ _ (fun τ => -(alongCurve e A c τ))
    hα.neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hα.continuousOn
  refine ⟨G (2 * Real.pi), ⟨G, ⟨hG0, fun τ _ => (hG τ).hasDerivWithinAt⟩, rfl⟩, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  exact SingularInstanton.eqOn_of_hasDerivWithinAt_neg_mul
    (fun τ hτ => hK τ (Ico_subset_Icc_self hτ)) hu.2 (fun τ _ => (hG τ).hasDerivWithinAt)
    (hu.1.trans hG0.symm) ⟨by positivity, le_rfl⟩

/-- The holonomy is the value at `2π` of every parallel transport. -/
theorem holonomy_eq_of_isTransport {A : Form M} (hA : ∀ a, Continuous (A a)) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) {u : ℝ → ℍ[ℝ]} (hu : IsTransport e A c u) :
    holonomy e A c = u (2 * Real.pi) := by
  have h := existsUnique_holonomy e hA hc
  rw [holonomy, dif_pos h]
  exact h.unique h.choose_spec.1 ⟨u, hu, rfl⟩

/-- Along a curve the gauge transform has the coefficient `g⁻¹ α g + g⁻¹ (g ∘ c)'`. -/
theorem alongCurve_gaugeTransform (g : M → ℍ[ℝ]) (A : Form M) (c : ℝ → M) (τ : ℝ)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (c τ))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c τ) :
    alongCurve e (gaugeTransform e g A) c τ =
      (g (c τ))⁻¹ * alongCurve e A c τ * g (c τ) + (g (c τ))⁻¹ * deriv (g ∘ c) τ := by
  have hd : deriv (g ∘ c) τ = mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (c τ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ)) := by
    have h1 := mfderiv_comp τ hg hc
    rw [mfderiv_eq_fderiv] at h1
    rw [← fderiv_apply_one_eq_deriv]
    exact congrFun (congrArg DFunLike.coe h1) (1 : ℝ)
  have hv : ∀ v : TangentSpace (𝓡 3) (c τ),
      mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (c τ) v =
        ∑ a, e.isFrame.coeff a (c τ) v • e.deriv a g (c τ) := fun v => by
    let b := e.isFrame.toBasisAt (mem_univ (c τ))
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, IsLocalFrameOn.coeff, dif_pos (mem_univ _),
      IsLocalFrameOn.toBasisAt_coe]
    rfl
  rw [hd, hv]
  simp only [alongCurve, gaugeTransform, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Gauge covariance.**  The holonomy of the gauge transform around a closed curve is conjugate
by the value of the gauge transformation at the base point. -/
theorem holonomy_gaugeTransform {A : Form M} (hA : ∀ a, Continuous (A a)) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hclosed : c (2 * Real.pi) = c 0) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hne : ∀ x, g x ≠ 0) :
    holonomy e (gaugeTransform e g A) c = (g (c 0))⁻¹ * holonomy e A c * g (c 0) := by
  have hα := continuous_alongCurve e hA hc
  obtain ⟨G, hG0, hG⟩ := @LinearEquationLine.exists_solution ℍ[ℝ] _ _ _ (fun τ => -(alongCurve e A c τ))
    hα.neg
  have hG' : IsTransport e A c G := ⟨hG0, fun τ _ => (hG τ).hasDerivWithinAt⟩
  have hA' : ∀ a, Continuous (gaugeTransform e g A a) := fun a =>
    (((hg.continuous.inv₀ hne).mul (hA a)).mul hg.continuous).add
      ((hg.continuous.inv₀ hne).mul
        (Manifold.contMDiff_frameDeriv (contMDiff_frame e a) hg).continuous)
  let h : ℝ → ℍ[ℝ] := fun τ => g (c τ)
  have hh : ∀ τ, HasDerivAt h (deriv (g ∘ c) τ) τ := fun τ => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (g ∘ c) τ :=
      (hg.mdifferentiableAt (by simp)).comp τ (hc.mdifferentiableAt one_ne_zero)
    exact hd.differentiableAt.hasDerivAt
  have hu : IsTransport e (gaugeTransform e g A) c fun τ => (h τ)⁻¹ * G τ * h 0 := by
    refine ⟨?_, fun τ _ => ?_⟩
    · simp [hG0, h, hne]
    · have hinv : HasDerivAt (fun s => (h s)⁻¹)
          (-((h τ)⁻¹ * deriv (g ∘ c) τ * (h τ)⁻¹)) τ :=
        ((hasFDerivAt_inv' (hne (c τ))).comp_hasDerivAt (f := h) τ (hh τ)).congr_deriv (by simp [h])
      refine (((hinv.mul (hG τ)).mul_const (h 0)).congr_deriv ?_).hasDerivWithinAt
      rw [alongCurve_gaugeTransform e g A c τ (hg.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt one_ne_zero)]
      simp only [h]
      have := hne (c τ)
      simp [mul_assoc, add_mul, this]
  rw [holonomy_eq_of_isTransport e hA' hc hu, holonomy_eq_of_isTransport e hA hc hG']
  simp only [h, hclosed]

end Transport

end InstantonFloer.Closed
