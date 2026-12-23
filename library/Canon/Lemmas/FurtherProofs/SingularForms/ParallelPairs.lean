/-
Scalar products of parallel sections over two manifolds above the three-sphere.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.SingularForms.ParallelSections

/-!
# Parallel sections of two bundles over the three-sphere

Let two manifolds with bundles lie over open parts of the three-sphere, and let functions on the
sphere carry the connection of one to that of the other.  They carry parallel sections to parallel
sections, so the scalar products of the images with parallel sections of the other bundle are
locally constant.

## Main result

* `FurtherProofs.InstantonKnot.IsReading.inner_eq`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

section Twined

variable {y : N} {α β γ : TangentSpace I y → ℍ[ℝ]} {f g : N → ℍ[ℝ]}

/-- At `y` the derivative of `f` is `f β - α f`. -/
private def IsTwined (α β : TangentSpace I y → ℍ[ℝ]) (f : N → ℍ[ℝ]) : Prop :=
  ∃ L : TangentSpace I y →L[ℝ] ℍ[ℝ], HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) f y L ∧
    ∀ w, L w = f y * β w - α w * f y

private theorem IsTwined.mul (hf : IsTwined α β f) (hg : IsTwined β γ g) :
    IsTwined α γ fun z => f z * g z := by
  obtain ⟨L, hL, hf⟩ := hf
  obtain ⟨M, hM, hg⟩ := hg
  refine ⟨_, hL.mul' hM, fun w => ?_⟩
  show f y * M w + L w * g y = _
  rw [hf, hg]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem IsTwined.star (hf : IsTwined α β f) (hα : ∀ w, (α w).re = 0)
    (hβ : ∀ w, (β w).re = 0) : IsTwined β α fun z => star (f z) := by
  obtain ⟨L, hL, hf⟩ := hf
  refine ⟨_, (conjugation.hasMFDerivAt (x := f y)).comp y hL, fun w => ?_⟩
  show Star.star (L w) = _
  rw [hf, star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 (hα w),
    Quaternion.star_eq_neg.2 (hβ w), neg_mul, mul_neg]
  abel

/-- The scalar product of two functions which are twined in the same way has no derivative. -/
private theorem IsTwined.inner (hf : IsTwined α β f) (hg : IsTwined α β g) (hα : ∀ w, (α w).re = 0)
    (hβ : ∀ w, (β w).re = 0) : HasMFDerivAt I 𝓘(ℝ) (fun z => ⟪f z, g z⟫) y 0 := by
  obtain ⟨L, hL, h⟩ := hf.mul (hg.star hα hβ)
  have h1 := ((innerSL ℝ (1 : ℍ[ℝ])).hasMFDerivAt (x := f y * Star.star (g y))).comp y hL
  have h2 : ⇑(innerSL ℝ (1 : ℍ[ℝ])) ∘ (fun z => f z * Star.star (g z)) = fun z => ⟪f z, g z⟫ := by
    funext z
    simp [Quaternion.inner_def]
  rw [h2] at h1
  refine h1.congr_mfderiv (ContinuousLinearMap.ext fun w => ?_)
  show ⟪(1 : ℍ[ℝ]), L w⟫ = 0
  rw [h, Quaternion.inner_def]
  simp
  ring

end Twined

variable [IsManifold I ∞ N] {T : MetricFrame I N 3} {V W : Set ℍ[ℝ]} {G R : Gram} {A A' : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N} {f : N → ℍ[ℝ]}

/-- Parallel sections over the open part of the sphere. -/
private theorem IsReading.isTwined (h : IsReading V G A R F p) (hy : p y ∈ V)
    (hf : F.IsParallelAt f y) :
    IsTwined (fun w => radialForm A (p y) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y w))
      (fun w => radialForm A (p y) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y w)) f := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : F.read k f =ᶠ[𝓝 y] f := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f y :=
    (((MetricBundle.isSmoothAt_iff hk).1 hf.1).congr_of_eventuallyEq h2.symm).mdifferentiableAt
      (by simp)
  let C : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (f y) - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (f y)
  have hC (q : ℍ[ℝ]) : C q = f y * q - q * f y := rfl
  refine ⟨mfderiv I 𝓘(ℝ, ℍ[ℝ]) f y, h3.hasMFDerivAt, fun w => ?_⟩
  suffices h4 : (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f y : TangentSpace I y →L[ℝ] ℍ[ℝ]).toLinearMap =
      (C ∘L radialForm A (p y) ∘L (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y :
        TangentSpace I y →L[ℝ] ℍ[ℝ])).toLinearMap from DFunLike.congr_fun h4 w
  refine ((T.isLocalFrameOn k).toBasisAt hk).ext fun i => ?_
  have h5 : ((T.isLocalFrameOn k).toBasisAt hk) i = T.frame i y := by
    rw [IsLocalFrameOn.toBasisAt_coe]
    simp [(h1 y hk).2.1, Matrix.one_apply]
  have h6 := MetricBundle.turn_deriv hk hf.1.isDiffAt i
  rw [(h1 y hk).2.2.1, F.form_apply, (h1 y hk).2.2.2, h2.eq_of_nhds,
    show F.deriv i f y = 0 from congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) hf.2] at h6
  have h7 : Manifold.frameDeriv T.frame i (F.read k f) y =
      (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f y : TangentSpace I y →L[ℝ] ℍ[ℝ]) (T.frame i y) :=
    congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (T.frame i y)) h2.mfderiv_eq
  have h8 : radialForm A (p y) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y (T.frame i y)) =
      ∑ a, R (p y) i a • A a (p y) := by
    rw [h.mfderiv_frame i hy, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, radialForm_frame A a (h.norm_eq_one y)]
  rw [h5]
  show (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f y : TangentSpace I y →L[ℝ] ℍ[ℝ]) (T.frame i y) =
    C (radialForm A (p y) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y (T.frame i y)))
  rw [h8, hC, ← h7, ← neg_sub, ← Ring.lie_def]
  exact eq_neg_of_add_eq_zero_left h6.symm

omit [IsManifold I ∞ N] in
/-- Functions which carry one connection to another one. -/
private theorem isTwined_comp {u : ℍ[ℝ] → ℍ[ℝ]}
    (hu : IsIntertwiner (radialForm A) (radialForm A') W u) (hW : IsOpen W) (hy : p y ∈ W)
    (hp : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) p y) :
    IsTwined (fun w => radialForm A (p y) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y w))
      (fun w => radialForm A' (p y) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y w)) fun z => u (p z) :=
  ⟨_, ((hu.contDiffOn.contDiffAt (hW.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt.hasMFDerivAt.comp y hp.hasMFDerivAt, fun w => hu.fderiv_eq _ _ hy⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {T' : MetricFrame I' M 3} {V' : Set ℍ[ℝ]} {G' R' : Gram}
  {F' : QuaternionBundle T'}
  {p' : M → ℍ[ℝ]} {e : N → M} {f' : M → ℍ[ℝ]} {O : Set N} {u v : ℍ[ℝ] → ℍ[ℝ]} {x : N}

/-- **Parallel sections and intertwiners**: the scalar products are constant. -/
theorem IsReading.inner_eq (h : IsReading V G A R F p) (h' : IsReading V' G' A' R' F' p')
    (hre : ∀ a, ∀ x ∈ V, (A a x).re = 0) (hre' : ∀ a, ∀ x ∈ V', (A' a x).re = 0)
    (hu : IsIntertwiner (radialForm A) (radialForm A') W u)
    (hv : IsIntertwiner (radialForm A) (radialForm A') W v) (hW : IsOpen W) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hOV : ∀ z ∈ O, p z ∈ V ∩ V' ∩ W)
    (he : ∀ z ∈ O, MDifferentiableAt I I' e z) (hpe : ∀ z ∈ O, p' (e z) = p z)
    (hf : ∀ z ∈ O, F.IsParallelAt f z) (hf' : ∀ z ∈ O, F'.IsParallelAt f' (e z)) (hx : x ∈ O)
    (hy : y ∈ O) : ⟪star (u (p x)) * f x * v (p x), f' (e x)⟫ =
      ⟪star (u (p y)) * f y * v (p y), f' (e y)⟫ := by
  have h1 (z : N) (hz : z ∈ O) : HasMFDerivAt I 𝓘(ℝ)
      (fun z => ⟪star (u (p z)) * f z * v (p z), f' (e z)⟫) z 0 := by
    have hp : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) p z := h.contMDiff.mdifferentiable (by simp) z
    have hz1 : ‖p z‖⁻¹ • p z ∈ V ∩ V' := by
      rw [h.norm_eq_one, inv_one, one_smul]
      exact (hOV z hz).1
    have h2 (w : TangentSpace I z) : mfderiv I' 𝓘(ℝ, ℍ[ℝ]) p' (e z) (mfderiv I I' e z w) =
        mfderiv I 𝓘(ℝ, ℍ[ℝ]) p z w := by
      have h3 : p' ∘ e =ᶠ[𝓝 z] p := by
        filter_upwards [hO.mem_nhds hz] with y hy using hpe y hy
      rw [← h3.mfderiv_eq]
      exact (mfderiv_comp_apply z (h'.contMDiff.mdifferentiable (by simp) _) (he z hz) w).symm
    obtain ⟨L, hL, h3⟩ := h'.isTwined (hpe z hz ▸ (hOV z hz).1.2) (hf' z hz)
    refine IsTwined.inner (((isTwined_comp hu hW (hOV z hz).2 hp).star (fun w => re_radialForm hre
      hz1.1 _) fun w => re_radialForm hre' hz1.2 _).mul (h.isTwined (hOV z hz).1.1 (hf z hz)) |>.mul
        (isTwined_comp hv hW (hOV z hz).2 hp)) ⟨_, hL.comp z (he z hz).hasMFDerivAt, fun w => ?_⟩
          (fun w => re_radialForm hre' hz1.2 _) fun w => re_radialForm hre' hz1.2 _
    have h4 : radialForm A' (p' (e z)) (mfderiv I' 𝓘(ℝ, ℍ[ℝ]) p' (e z) (mfderiv I I' e z w)) =
        radialForm A' (p z) (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p z w) := by rw [h2, hpe z hz]
    exact (h3 _).trans (congrArg (fun a => f' (e z) * a - a * f' (e z)) h4)
  exact eq_of_mfderiv_eq_zero_of_isPreconnected hO hOc (fun z hz => (h1 z hz).mdifferentiableAt)
    (fun z hz => (h1 z hz).mfderiv) hx hy

end FurtherProofs.InstantonKnot
