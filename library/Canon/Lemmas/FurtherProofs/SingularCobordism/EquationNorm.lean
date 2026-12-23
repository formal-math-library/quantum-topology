/-
The norm of the left side of the perturbed equation of anti-self-duality over a cobordism of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces

/-!
# The norm of the equation over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  The
left side of the perturbed equation of anti-self-duality at a singular connection is, over the
complement of the surface and a sheet, that of the connection over the orbifold, so both have the
same norm in `L²`.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.equation_eq`: the left side over the complement.
* `FurtherProofs.Orbifold.IsCobordism.eLpNorm_equation_sq`: **its norm in `L²`.**
-/

open scoped Quaternion ENNReal
open SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath readValue)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ A : PairPath}
  {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]} {P : ℝ → Form → Form} {Q : Perturbation F}
  {a : X → FormSpace} (h : IsCobordism W G A₀ R F r) (ha : F.IsConnection a)
  (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x)
  (hs : ∀ μ, IsSmoothOver W (component (A - A₀) μ)) (hP : IsPathTermOf F W R A₀ r P Q.toFun)
include h ha hA hs hP

/-- The left side of the equation over the complement. -/
theorem equation_eq {x : X} (hx : (r x).2 ∈ W (r x).1) : Q.equation a x =
    readValue R r (fun t => (0, selfDualPart G (curvatureElectric A)
      (fun s => curvatureForm (A s).2) t + P t (A t).2)) x := by
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · exact (congrArg (0 + ·) (Q.apply_zero x ha)).trans (add_zero 0)
  · refine (congrArg₂ (· + ·) (h.selfDualCurvature_eq ha hA hs hx i)
      (congrArg (fun v : FormSpace => v i.succ) (hP A a ha hA x hx))).trans ?_
    simp [readValue, smul_add, Finset.sum_add_distrib]

/-- **The norm in `L²` of the left side of the equation** over the complement of surface and
sheet. -/
theorem eLpNorm_equation_sq : 2 * eLpNorm (Q.equation a) 2 T.volume ^ 2 =
    ∫⁻ p in {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ W p.1},
      ENNReal.ofReal (√(G p.1 (toQuaternion p.2)).det * selfDualNorm G (fun t =>
        (0, selfDualPart G (curvatureElectric A) (fun s => curvatureForm (A s).2) t +
          P t (A t).2)) p.1 (toQuaternion p.2) ^ 2) ∂cylinderMeasure := by
  set N : PairPath := fun t => (0, selfDualPart G (curvatureElectric A)
    (fun s => curvatureForm (A s).2) t + P t (A t).2)
  have h1 {x : X} (hx : (r x).2 ∈ W (r x).1) :
      ENNReal.ofReal (selfDualNorm G N (r x).1 (r x).2 ^ 2) = 2 * ‖Q.equation a x‖ₑ ^ 2 := by
    have h2 : readPath (valueFrame R) id N (r x) = √2 • readValue R r N x := by
      refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;>
        simp [readPath, readValue, valueFrame, Fin.sum_univ_succ (n := 3), component,
          Finset.smul_sum, mul_smul, N]
    rw [h.isNormFrame_selfDualNorm.norm_eq N hx, h2, ← h.equation_eq ha hA hs hP hx, norm_smul,
      mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_ofNat]
  have h2 (x : X) : toQuaternion (Quaternion.linearIsometryEquivTuple (r x).2) = (r x).2 :=
    Quaternion.linearIsometryEquivTuple.symm_apply_apply _
  have h3 : (fun x => ENNReal.ofReal (selfDualNorm G N (r x).1
      (toQuaternion (Quaternion.linearIsometryEquivTuple (r x).2)) ^ 2)) =ᵐ[T.volume]
        fun x => 2 * ‖Q.equation a x‖ₑ ^ 2 := by
    filter_upwards [h.ae_mem] with x hx
    rw [h2, h1 hx]
  have h4 : Measurable fun x => ‖Q.equation a x‖ₑ := by
    simpa only [ofReal_norm, Perturbation.equation, Pi.add_apply] using
      ((QuaternionBundle.isSmooth_selfDualCurvature ha.1).add
        (Q.isSmooth ha)).continuous_norm.measurable.ennreal_ofReal
  rw [show eLpNorm (Q.equation a) 2 T.volume ^ 2 = ∫⁻ x, ‖Q.equation a x‖ₑ ^ 2 ∂T.volume from
    PropertyP.eLpNorm_pow_eq_lintegral _ _ 2, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_congr_ae h3]
  refine (h.isVolume.setLIntegral_eq (g := fun p => ENNReal.ofReal (selfDualNorm G N p.1
    (toQuaternion p.2) ^ 2)) (((h4.pow_const 2).const_mul 2).aemeasurable.congr
      h3.symm)).symm.trans ?_
  refine lintegral_congr fun p => ?_
  exact (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

end FurtherProofs.Orbifold.IsCobordism
