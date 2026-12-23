/-
The derivative of a covariantly constant section in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameConnection
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.IrreducibleClass
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Unique
import Canon.Lemmas.QuantumRep.HitchinOperator

/-!
# Covariantly constant sections in homogeneous coordinates

In homogeneous coordinates of the moduli space a covariantly constant section of the projectivised
Verlinde bundle is a family of homogeneous polynomials.  Its derivative along a line of the
coordinate space of Teichmüller space is given by the differential operators of order two of
Hitchin's connection, up to a multiple of the section that depends continuously on the time.

## Main result

* `FurtherTheory.Faithful.IsHitchinFrame.exists_hasDerivAt_flat`
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn Filter Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.IsHitchinFrame

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}

/-- **The derivative of a covariantly constant section** in homogeneous coordinates. -/
theorem exists_hasDerivAt_flat (hF : IsHitchinFrame Q C W Z q) {k : ℕ+} (hR : IsRigid Q k)
    {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hU : IsCoordinateFamily Q C k U) {u : (SurfaceGroupExtension 2 →* SL(2, ℝ)) →
      (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : HasHeatLaws Q k u)
    {T : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsFlatSection k u T) (y v : EuclideanSpace ℝ (Fin N))
    (hTs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim 2 2 + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => T (C.lift (y + q.1 • v)) q.2) :
    ∃ s : ℝ → ℂ, ContinuousOn s {t | y + t • v ∈ W} ∧ ∀ t, y + t • v ∈ W →
      ∀ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous k →
        (∀ p, T (C.lift (y + t • v)) p = MvPolynomial.eval (Z (y + t • v) p.1) P) →
        ∀ p, HasDerivAt (fun t : ℝ => T (C.lift (y + t • v)) p)
          (∑ i, v i * (deriv (fun τ : ℝ => MvPolynomial.eval
                (Z (y + t • v + τ • EuclideanSpace.single i 1) p.1) P) 0 -
              MvPolynomial.eval (Z (y + t • v) p.1) (SecondOrder.operator (q (y + t • v) i) P) /
                (2 * (k : ℕ) + 4)) +
            s t * T (C.lift (y + t • v)) p) t := by
  have := nonempty_irrTotal Q
  have hD := differentiable_complexStructure_lift Q C
  obtain ⟨u₀, hu₀, hu₀U⟩ := exists_hasHeatLaws_of_isCoordinateFamily
    (fun h h' (e : SameMarkedStructure h h') => complexStructure_congr Q e) hD hU
  set c := fun t : ℝ => C.lift (y + t • v)
  have hc : IsSmoothMarkingCurve c := C.isSmoothMarkingCurve_line y v
  have hTV : ∀ t, T (c t) ∈ Q.verlindeFibre k (c t) (hc.1 t) := fun t => (hT.1 _ _).1
  have hv : ∀ t, C.dcoord (c t) (markingVelocity c t) = v := fun t => by
    have h1 := C.hasDerivAt_coord hc t
    simp only [c, C.coord_lift] at h1
    refine h1.unique ?_
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have h1 : ∀ t, y + t • v ∈ W → ∃ s : ℂ, ∀ p, HasDerivAt (fun t => T (c t) p)
      (∑ i, v i * frameOperator Z q k 2 (y + t • v) i (T (c t)) p + s * T (c t) p) t :=
    fun t ht => by
      obtain ⟨a, ha⟩ := hT.2.2 c hc t
      obtain ⟨b, hb⟩ := hR.isUniqueUpToScalars u₀ u hu₀ hu c hc t
      choose e he using fun i => (hU.isCoordinateOperator (y + t • v) i).exists_eq_add_smul hR
        (hF.isCoordinateOperator rfl hD ht k i)
      refine ⟨a + b - ∑ i, v i * e i, fun p => (ha p).congr_deriv ?_⟩
      have h2 : ∀ i, frameOperator Z q k 2 (y + t • v) i (T (c t)) p =
          U (y + t • v) i (T (c t)) p + e i * T (c t) p := fun i => congrFun (he i _ (hTV t)) p
      rw [hb _ (hTV t), hu₀U _ _ _ (hTV t).1, hv, Finset.sum_apply]
      simp only [h2, c, C.coord_lift, mul_add, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, sub_mul, Finset.sum_mul]
      ring
  choose! s hs using h1
  refine ⟨s, fun t₀ ht₀ => ?_, fun t ht P hP hTP p => (hs t ht p).congr_deriv ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 (hT.1 (c t₀) (hc.1 t₀)).2
    have hW : ∀ᶠ t in 𝓝 t₀, y + t • v ∈ W := by
      have h2 : Continuous fun t : ℝ => y + t • v := by fun_prop
      exact h2.continuousAt.eventually (hF.isOpen.mem_nhds ht₀)
    have h2 : ContDiff ℝ ∞ fun t => T (c t) p :=
      (hTs.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have h3 : ∀ i, ContinuousAt (fun t => frameOperator Z q k 2 (y + t • v) i (T (c t)) p) t₀ :=
      fun i => ContinuousAt.comp (f := fun t : ℝ => ((y + t • v, t), p))
        (hF.contMDiffAt_frameOperator ht₀ rfl (fun t => (hTV t).1) hTs 2 i t₀ p).continuousAt
          (by fun_prop)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr (f := fun t =>
      (deriv (fun t => T (c t) p) t - ∑ i, v i * frameOperator Z q k 2 (y + t • v) i (T (c t)) p) /
        T (c t) p) ?_ ?_)
    · exact ((h2.continuous_deriv (by simp)).continuousAt.sub (tendsto_finsetSum _ fun i _ =>
        (h3 i).const_mul _)).div h2.continuous.continuousAt hp
    · filter_upwards [hW, h2.continuous.continuousAt.eventually_ne hp] with t ht hp
      rw [(hs t ht p).deriv, add_sub_cancel_left, mul_div_cancel_right₀ _ hp]
  · refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    rw [hF.frameOperator_eval_eq_deriv ht rfl 2 i hP hTP p]
    norm_num [mul_add]

end FurtherTheory.Faithful.IsHitchinFrame
