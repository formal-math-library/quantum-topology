/-
The derivative of perturbations by the holonomies through discs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportFamily
import Canon.Lemmas.FurtherProofs.SplitCircles.Coordinates

/-!
# Holonomies of a line of connections

The transport along a path is differentiable in the connection, at each time.  So in split
coordinates the derivative of a perturbation by the holonomies through the discs, at a connection
whose holonomies are real, is given by integrals along the loops.

## Main results

* `FurtherProofs.PropertyP.IsImaginaryPath.hasDerivAt_transport_add_smul_apply`: the derivative of
  the transport.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.pullArea_deriv`: that of the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsImaginaryPath

variable {b a : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b) (ha : IsImaginaryPath a)
include hb ha

/-- The derivative of the transport at the time `t`. -/
theorem hasDerivAt_transport_add_smul_apply (t : ℝ) :
    HasDerivAt (fun r : ℝ => transport (b + r • a) t)
      (-(transport b t * ∫ s in 0..t, dressed b a s)) 0 := by
  have hc {f : ℝ → ℍ[ℝ]} (hf : IsImaginaryPath f) : IsImaginaryPath fun s => t • f (t * s) :=
    ⟨(hf.continuous.comp (continuous_const_mul t)).const_smul t, fun s => by
      rw [Quaternion.re_smul, hf.re, smul_zero]⟩
  have h1 {f : ℝ → ℍ[ℝ]} (hf : IsImaginaryPath f) (s : ℝ) :=
    InstantonKnot.PathSpace.transport_comp_mul hf t s
  have h2 (r : ℝ) : transport (b + r • a) t =
      transport ((fun s => t • b (t * s)) + r • fun s => t • a (t * s)) 1 := by
    rw [← mul_one t, ← h1 (hb.add (ha.smul r)) 1, mul_one]
    refine congrArg (fun f => transport f 1) (funext fun s => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm r t]
  simp only [h2]
  refine ((hc hb).hasDerivAt_transport_add_smul (hc ha)).congr_deriv ?_
  rw [transportDeriv, h1 hb 1, mul_one]
  have h3 : dressed (fun s => t • b (t * s)) (fun s => t • a (t * s)) =
      fun s => t • dressed b a (t * s) := funext fun s => by
    simp only [dressed, h1 hb s, mul_smul_comm, smul_mul_assoc]
  rw [h3, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
    mul_one]

/-- If the transport at the time `T` is real, this is the derivative of the imaginary part of its
conjugates. -/
theorem hasDerivAt_im_conj_transport {t T : ℝ} (h0 : (transport b T).im = 0) :
    HasDerivAt (fun r : ℝ => (transport (b + r • a) t * transport (b + r • a) T *
      star (transport (b + r • a) t)).im)
      (-(transport b t * (transport b T * ∫ s in 0..T, dressed b a s) * star (transport b t)))
        0 := by
  have h1 := hb.hasDerivAt_transport_add_smul_apply ha t
  have h2 := hb.hasDerivAt_transport_add_smul_apply ha T
  have h3 (t : ℝ) : star (∫ s in 0..t, dressed b a s) = -∫ s in 0..t, dressed b a s := by
    rw [← conjugation_apply, ← conjugation.intervalIntegral_comp_comm
      ((hb.dress ha).continuous.intervalIntegrable _ _), ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => Quaternion.star_eq_neg.2 ((hb.dress ha).re s)
  have hr : transport b T = ((transport b T).re : ℍ[ℝ]) := by
    conv_lhs => rw [← Quaternion.re_add_im (transport b T), h0, add_zero]
  have h4 (q : ℍ[ℝ]) : transport b T * q = q * transport b T := by
    rw [hr, Quaternion.coe_commutes]
  have h5 : (transport b t * (transport b T * ∫ s in 0..T, dressed b a s) *
      star (transport b t)).re = 0 := by
    refine Quaternion.star_eq_neg.1 ?_
    rw [star_mul, star_mul, star_mul, star_star, h3, Quaternion.star_eq_self.2 hr, neg_mul, ← h4]
    noncomm_ring
  refine (imaginaryPart.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((h1.mul h2).mul
    (conjugation.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1))).congr_deriv ?_
  refine (congrArg imaginaryPart ?_).trans ((map_neg imaginaryPart _).trans
    (congrArg (-·) (eq_im h5)))
  simp only [Function.comp_apply, zero_smul, add_zero, conjugation_apply, star_neg, star_mul, h3,
    Pi.mul_apply]
  have h6 := congrArg (transport b t * ·) (h4 (∫ s in 0..t, dressed b a s))
  linear_combination (norm := noncomm_ring) h6 * star (transport b t)

end FurtherProofs.PropertyP.IsImaginaryPath

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {K : Set ℝ} {r R : ℝ} {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [I.Boundaryless] in
/-- Forms along the sheet are linear in the form. -/
theorem pullForm_add_smul (s : ℝ) (p : ℝ × ℝ × ℝ) : T.onRegular.pullForm q U ((A + s • a) ∘ val) p =
    T.onRegular.pullForm q U (A ∘ val) p + s • T.onRegular.pullForm q U (a ∘ val) p := by
  refine ContinuousLinearMap.ext fun v => ?_
  show U p (T.onRegular.value _ _ _) = U p (T.onRegular.value _ _ _) +
    s • U p (T.onRegular.value _ _ _)
  rw [← map_smul, ← map_add]
  refine congrArg (U p) ?_
  simp only [InstantonKnot.MetricFrame.value_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ • (A _ i + s • a _ i) = _
  rw [smul_add, smul_comm s]
  rfl

variable [CompactSpace X] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {S : SliceTerm F} {ψ : ℝ × ℝ → ℝ}

/-- **The derivative of the holonomies through the discs.** -/
theorem QuaternionBundle.IsSplit.pullArea_deriv (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
    (hS : S.IsDiscTerm q U ψ) (hψD : tsupport ψ ⊆ discs K r) (hA : F.IsConnection A)
    (ha : F.IsConnection a) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) (x : ℝ × ℝ) :
    (∀ v, T.onRegular.pullArea q U (S.deriv A a ∘ val) (t, x) (1, 0) (0, v) = 0) ∧
      let u := angleTransport (T.onRegular.pullForm q U (A ∘ val)) x
      (x ∈ discs K r → (u (2 * Real.pi)).im = 0) →
      T.onRegular.pullArea q U (S.deriv A a ∘ val) (t, x) (0, 1, 0) (0, 0, 1) =
        ψ x • (u t * (u (2 * Real.pi) * ∫ s in 0..2 * Real.pi, star (u s) *
          T.onRegular.pullForm q U (a ∘ val) (s, x) (1, 0) * u s) * star (u t)) := by
  have hl (s : ℝ) : F.IsConnection (A + s • a) := (hA.line ha).isConnection s
  have h1 (v w : ℝ × ℝ × ℝ) : HasDerivAt
      (fun s : ℝ => T.onRegular.pullArea q U (S.toFun (A + s • a) ∘ val) (t, x) v w)
      (T.onRegular.pullArea q U (S.deriv A a ∘ val) (t, x) v w) 0 := by
    have h2 := S.hasDerivAt 0 (val (q (t, x))) (hA.line ha)
    have h3 : (fun y => deriv (fun s : ℝ => (A + s • a) y) 0) = a := funext fun y =>
      (((hasDerivAt_id (0 : ℝ)).smul_const (a y)).const_add (A y)).deriv.trans (one_smul ℝ _)
    rw [h3, zero_smul, add_zero] at h2
    have h4 (i : Fin 3) : HasDerivAt (fun s : ℝ => S.toFun (A + s • a) (val (q (t, x))) i)
        (S.deriv A a (val (q (t, x))) i) 0 := (PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i :
      (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    exact (U (t, x)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (HasDerivAt.fun_sum fun i _ => (h4 i).fun_const_smul _)
  refine ⟨fun v => ?_, fun h0 => ?_⟩
  · refine (h1 (1, 0) (0, v)).unique ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (.of_forall fun s => (hS _ (hl s) t ht x).1 v))
  refine (h1 (0, 1, 0) (0, 0, 1)).unique ?_
  by_cases hx : x ∈ discs K r
  · have hb {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) :=
      (h.isConnection (isOpen_discs K r) (fun y z => hK.add_mem_discs_iff) ha).isImaginaryPath
        (isOpen_discs K r) hx
    have h2 (s : ℝ) : angleTransport (T.onRegular.pullForm q U ((A + s • a) ∘ val)) x =
        PropertyP.transport ((fun s => T.onRegular.pullForm q U (A ∘ val) (s, x) (1, 0)) +
          s • fun s => T.onRegular.pullForm q U (a ∘ val) (s, x) (1, 0)) :=
      congrArg PropertyP.transport (funext fun z => by rw [pullForm_add_smul]; rfl)
    have h3 := (hb hA).hasDerivAt_im_conj_transport (hb ha) (t := t) (h0 hx)
    refine ((h3.fun_const_smul (ψ x)).fun_neg.congr_of_eventuallyEq
      (.of_forall fun s => (hS _ (hl s) t ht x).2.trans (by rw [h2]))).congr_deriv ?_
    rw [smul_neg, neg_neg]
    rfl
  · have h2 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hψD hx')
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (.of_forall fun s => (hS _ (hl s) t ht x).2.trans (by rw [h2, zero_smul, neg_zero]))
        ).congr_deriv ?_
    rw [h2, zero_smul]

end FurtherProofs.Orbifold
