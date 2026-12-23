/-
Cylinder functions over the trivial part of the sphere.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.FrameShift
import Canon.Lemmas.FurtherProofs.SingularForms.Part

/-!
# Cylinder functions over the trivial part

The complement of a link and an arc in the three-sphere is the trivial part of an orbifold, a
manifold with a frame.  Solid tori in it are solid tori in the sphere, and the cylinder functions of
its connections are those of the singular connections.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isCylinder_of_cylinderData`: the solid tori.
* `FurtherProofs.Orbifold.IsSphere.eval_eq_cylinderFunctional`: the cylinder functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton TopologicalSpace Manifold
open FarTopology.InstantonClosed (coeff_sum_frame)
open InstantonFloer.Closed (CylinderData OrientedFrame)
open FurtherProofs.InstantonKnot (readForm velocity)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}

/-- The map of the regular part to the sphere is an immersion over the open part. -/
private theorem injective_mfderiv (h : IsSphere V G A₀ R F r) {x : RegularPart (𝓡 3) X}
    (hx : r x.1 ∈ V) : Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (r ∘ val) x) := by
  obtain ⟨Ψ, hΨ, hΨ0, -⟩ := h.isReading_onRegular.exists_section (y := x) hx
  have h1 := mfderiv_comp x (hΨ.contMDiffAt.mdifferentiableAt (by simp))
    (h.isReading_onRegular.contMDiff.mdifferentiableAt (x := x) (by simp))
  have h2 := (isInvertible_mfderiv_extChartAt (I := 𝓡 3) (mem_extChartAt_source x)).injective
  rw [← Filter.EventuallyEq.mfderiv_eq (f₁ := Ψ ∘ r ∘ val) hΨ0, h1] at h2
  exact Function.Injective.of_comp h2

/-- The solid tori in the trivial part are solid tori in the sphere. -/
theorem isCylinder_of_cylinderData (h : IsSphere V G A₀ R F r) (hU : ∀ x, x ∈ U ↔ r x.1 ∈ V)
    (D : CylinderData U) : IsCylinder V (fun j t y => r (D.q j t y).1.1) D.h D.μ := by
  have h1 := h.isReading_onRegular.contMDiff
  refine ⟨fun j => contMDiff_iff_contDiff.1 (h1.comp (contMDiff_subtype_val.comp
    (D.contMDiff_q j))), fun j y t => congrArg (fun x : U => r x.1.1) (D.periodic_q j y t),
    fun j t y hy => ⟨(hU _).1 (D.q j t y).2, ?_⟩, fun j k y hy => ?_, D.contDiff_h, D.invariant_h,
    D.contDiff_μ, D.nonneg_μ, D.support_μ, D.integral_μ⟩
  · set q : ℝ × EuclideanSpace ℝ (Fin 2) → U := fun p => D.q j p.1 p.2
    have h2 := mfderiv_comp (t, y) (h1.mdifferentiableAt (x := (q (t, y)).1) (by simp))
      ((contMDiff_subtype_val.comp (D.contMDiff_q j)).mdifferentiableAt (x := (t, y)) (by simp))
    have h3 := mfderiv_comp (t, y) (contMDiff_subtype_val.mdifferentiableAt (x := q (t, y))
      one_ne_zero) ((D.contMDiff_q j).mdifferentiableAt (x := (t, y)) (by simp))
    rw [mfderiv_opens_subtype_val] at h3
    rw [mfderiv_eq_fderiv] at h2
    refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℍ[ℝ] => Function.Injective L)
      h2).mpr ((h.injective_mfderiv ((hU _).1 (q (t, y)).2)).comp ?_)
    exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      Function.Injective L) h3).mpr (D.immersion_q j t y hy)
  · obtain ⟨η, hη, h2⟩ := D.base_q
    simp only [h2 j k 0 y (by simpa using hη.le) hy]

/-- The value of a singular connection on the velocity of a curve in the trivial part. -/
private theorem alongCurve_eq (h : IsSphere V G A₀ R F r) (hU : ∀ x, x ∈ U ↔ r x.1 ∈ V)
    {A : InstantonFloer.Closed.Form U} (he : F.IsPart e A) {c : ℝ → U}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (B : Form) (t : ℝ) :
    InstantonFloer.Closed.alongCurve e ((fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) +
      onPart U (toForm V R r F (B - A₀))) c t = alongCurve B (fun t => r (c t).1.1) t := by
  have hV (x : U) : r x.1.1 ∈ V := (hU x.1).1 x.2
  set d : ℝ × ℝ → RegularPart (𝓡 3) X := fun z => (c z.1).1
  have hd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ d :=
    contMDiff_subtype_val.comp (hc.comp contDiff_fst.contMDiff)
  refine Eq.trans ?_ (h.isReading_onRegular.value_readForm hd (z := (t, 0)) (hV (c t)) B)
  rw [InstantonKnot.MetricFrame.value_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) ?_ ?_
  · set v : EuclideanSpace ℝ (Fin 3) := velocity (𝓡 3) d (t, 0)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) = v := by
      have h2 := ((contMDiff_subtype_val.mdifferentiableAt (x := c t) one_ne_zero).hasMFDerivAt.comp
        (t, (0 : ℝ)) ((hc.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt.comp (t, (0 : ℝ))
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).hasMFDerivAt)).mfderiv
      rw [mfderiv_opens_subtype_val] at h2
      exact (DFunLike.congr_fun h2 ((1 : ℝ), (0 : ℝ))).symm
    refine Eq.trans (congrArg (e.isFrame.coeff i (c t)) ?_) (coeff_sum_frame e (c t)
      (fun b => T.onRegular.coeff b (c t).1 v) i)
    simp only [he.toFun_eq]
    exact h1.trans (T.onRegular.sum_coeff_smul (c t).1 v).symm
  · show ∑ a, R (r (c t).1.1) i a • A₀ a (r (c t).1.1) + toForm V R r F (B - A₀) (c t).1.1 i =
      ∑ a, R (r (c t).1.1) i a • B a (r (c t).1.1)
    rw [toForm_apply _ (hV (c t))]
    simp [readForm, smul_sub, Finset.sum_sub_distrib]

/-- **Cylinder functions** over the trivial part are cylinder functions on the sphere. -/
theorem eval_eq_cylinderFunctional (h : IsSphere V G A₀ R F r) (hU : ∀ x, x ∈ U ↔ r x.1 ∈ V)
    (he : F.IsPart e fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) (D : CylinderData U)
    (B : Form) : D.eval e ((fun i x => ∑ a, R (r x.1.1) i a • A₀ a (r x.1.1)) +
      onPart U (toForm V R r F (B - A₀))) =
        cylinderFunctional (fun j t y => r (D.q j t y).1.1) D.h D.μ B := by
  classical
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => congrArg (D.h · * D.μ y)
    (funext fun j => ?_))
  have h1 (t : ℝ) := h.alongCurve_eq hU he (c := fun t => D.q j t y)
    ((D.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff) B t
  have h2 : InstantonFloer.Closed.IsTransport e ((fun i x => ∑ a, R (r x.1.1) i a •
      A₀ a (r x.1.1)) + onPart U (toForm V R r F (B - A₀))) (fun t => D.q j t y) =
        IsTransport B (fun t => r (D.q j t y).1.1) (2 * Real.pi) := funext fun u => by
    simp only [InstantonFloer.Closed.IsTransport, IsTransport, h1]
  exact congrArg (fun P : (ℝ → ℍ[ℝ]) → Prop =>
    if h : ∃! w, ∃ u, P u ∧ u (2 * Real.pi) = w then h.choose else 1) h2

end FurtherProofs.Orbifold.IsSphere
