/-
Smooth families of gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# Smooth families of gauge transformations

A smooth family of gauge transformations carries a smooth family of connections to a smooth family.
Its derivative in the parameter is the transform of that of the connections, up to the covariant
derivative of a section.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothFamily_gaugeTransform`: the family of the
  transforms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_gaugeTransform`: its derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {u : P → M → ℍ[ℝ]}
  {A : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {s : P}

/-- The derivative of a transform, at a point. -/
private theorem mul_fderiv_eq {g a d G : P → ℍ[ℝ]} {s : P} (hg : DifferentiableAt ℝ g s)
    (ha : DifferentiableAt ℝ a s) (hd : DifferentiableAt ℝ d s) (hG : DifferentiableAt ℝ G s)
    (h : ∀ᶠ q in 𝓝 s, g q * G q = a q * g q + d q) (v : P) :
    g s * fderiv ℝ G s v + fderiv ℝ g s v * G s =
      a s * fderiv ℝ g s v + fderiv ℝ a s v * g s + fderiv ℝ d s v := by
  have h1 := (hg.hasFDerivAt.mul' hG.hasFDerivAt).fderiv
  have h2 := ((ha.hasFDerivAt.mul' hg.hasFDerivAt).add hd.hasFDerivAt).fderiv
  have h3 := h1.symm.trans (Filter.EventuallyEq.fderiv_eq h |>.trans h2)
  exact congrArg (fun L : P →L[ℝ] ℍ[ℝ] => L v) h3

omit [FiniteDimensional ℝ E] in
/-- The inverses of a smooth family of gauge transformations. -/
theorem isSmoothFamily_inv (hu : F.IsSmoothFamily U u) (hu' : ∀ s ∈ U, u s ∈ F.gaugeGroup) :
    F.IsSmoothFamily U fun s x => (u s x)⁻¹ := by
  refine (F.isParallel_star.isSmoothFamily hu).congr fun s hs x => ?_
  show _ = star (u s x)
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, (hu' s hs).2 x, mul_one, inv_one,
    one_smul]

/-- **Smooth families of gauge transformations** act on smooth families of connections. -/
theorem isSmoothFamily_gaugeTransform (hU : IsOpen U) (hu : F.IsSmoothFamily U u)
    (hu' : ∀ s ∈ U, u s ∈ F.gaugeGroup) (hA : F.forms.IsSmoothFamily U A) :
    F.forms.IsSmoothFamily U fun s => F.gaugeTransform (u s) (A s) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine (F.isParallelPairing_mul.forms.isSmoothFamily (isSmoothFamily_inv hu hu')
    ((F.isParallelPairing_mul.flip.forms.isSmoothFamily hu hA).add (hu.gradient hU))).congr
      fun s _ x => PiLp.ext fun i => ?_
  refine (gaugeTransform_apply _ _ _ i).trans ?_
  rw [mul_assoc, ← mul_add]
  rfl

/-- **The derivative in the parameter** of a smooth family of transforms. -/
theorem fderiv_gaugeTransform [I.Boundaryless] (hU : IsOpen U) (hu : F.IsSmoothFamily U u)
    (hu' : ∀ s ∈ U, u s ∈ F.gaugeGroup) (hA : F.forms.IsSmoothFamily U A) (hs : s ∈ U) (v : P)
    (x : M) : fderiv ℝ (fun s => F.gaugeTransform (u s) (A s) x) s v =
      (WithLp.toLp 2 fun i => (u s x)⁻¹ * fderiv ℝ (fun s => A s x) s v i * u s x) +
        F.covForm (F.gaugeTransform (u s) (A s))
          (fun y => (u s y)⁻¹ * fderiv ℝ (fun s => u s y) s v) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd {f : P → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f s :=
    (hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have hp {f : P → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
      ContDiffOn ℝ ∞ (fun s => f s i) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).contDiff.comp_contDiffOn hf
  have hG := isSmoothFamily_gaugeTransform hU hu hu' hA
  have h0 {s} (hs : s ∈ U) (y : M) := ne_zero_of_mem_gaugeGroup (hu' s hs) y
  refine PiLp.ext fun i => ?_
  let φ (y : M) : ℍ[ℝ] := (u s y)⁻¹ * fderiv ℝ (fun s => u s y) s v
  have hφ : F.IsSmooth φ := isSmooth_mul (inv_mem_gaugeGroup (hu' s hs)).1
    ((hu.fderiv hU v).isSmooth hs)
  have hφu : (fun y => fderiv ℝ (fun s => u s y) s v) = fun y => u s y * φ y :=
    funext fun y => (mul_inv_cancel_left₀ (h0 hs y) _).symm
  have h1 := mul_fderiv_eq (g := fun s => u s x) (a := fun s => A s x i)
    (d := fun s => F.deriv i (u s) x) (G := fun s => F.gaugeTransform (u s) (A s) x i)
    (hd (hu.contDiffOn x)) (hd (hp (hA.contDiffOn x) i)) (hd (hp ((hu.gradient hU).contDiffOn x) i))
    (hd (hp (hG.contDiffOn x) i)) (Filter.eventually_of_mem (hU.mem_nhds hs) fun q hq => by
      rw [gaugeTransform_apply, mul_assoc, ← mul_add, mul_inv_cancel_left₀ (h0 hq x)]) v
  rw [hu.fderiv_deriv hU hs, hφu, deriv_mul ((hu.isSmooth hs).isDiffAt x) (hφ.isDiffAt x),
    congrFun hφu x] at h1
  have hc {f : P → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f U) :
      fderiv ℝ f s v i = fderiv ℝ (fun s => f s i) s v :=
    congrArg (fun L : P →L[ℝ] ℍ[ℝ] => L v) ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i
      |>.hasFDerivAt.comp s ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt
        (by simp)).hasFDerivAt).fderiv).symm
  have h2 : u s x * F.gaugeTransform (u s) (A s) x i = A s x i * u s x + F.deriv i (u s) x := by
    rw [gaugeTransform_apply, mul_assoc, ← mul_add, mul_inv_cancel_left₀ (h0 hs x)]
  refine (hc (hG.contDiffOn x)).trans (mul_left_cancel₀ (h0 hs x) ?_)
  show _ = u s x * ((u s x)⁻¹ * fderiv ℝ (fun s => A s x) s v i * u s x +
    (F.deriv i φ x + ⁅F.gaugeTransform (u s) (A s) x i, φ x⁆))
  rw [hc (hA.contDiffOn x), Ring.lie_def, mul_add, mul_assoc, mul_inv_cancel_left₀ (h0 hs x),
    mul_add, mul_sub, ← mul_assoc (u s x) (F.gaugeTransform _ _ x i), h2, eq_sub_of_add_eq h1]
  noncomm_ring

end FurtherProofs.InstantonKnot.QuaternionBundle
