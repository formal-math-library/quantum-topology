/-
The corrected series from a limit of the series of configuration space integrals.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Jacobi.ChordSubstitution.RealSeries
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.SupportReindex
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# The corrected series from a limit

Along a family of isotopic knots on which the series of configuration space integrals tends, in
each degree and against each linear form, to a series `X` with first term `e/2` times the chord,
the Gauss integral tends to `e`.  The corrected series is constant along the family, so times
`exp (e α / 2)` it is `X`.

## Main results

* `Jacobi.ofChordSpace_theta`: the closed diagram of one chord.
* `Jacobi.anomalyCorrectedSeries_mul_exp_eq_of_tendsto`
-/

open scoped Manifold Topology
open Filter GradedCompletion

noncomputable section

namespace Jacobi

/-- The image of the chord diagram with one chord is the class of the diagram with one chord. -/
theorem ofChordSpace_theta (k : Type*) [CommRing k] [Invertible (2 : k)]
    {h : ChordDiagram.IsCode (![[0, 0]] : Fin 1 → List ℕ)} :
    ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk ![[0, 0]] h)) =
      TangleSpace.of k _ (Diagram.singleChord.toTangleDiagram fun v => v.elim0) := by
  rw [ofChordSpace_of_mk]
  refine congrArg (TangleSpace.of k _) ?_
  unfold chordTangle Diagram.toTangleDiagram
  congr 1
  exact Diagram.eq_singleChord _

/-- The class of one chord on the circle is detected by a linear form. -/
theorem exists_dual_closedClass_singleChord :
    ∃ f : Module.Dual ℂ (ClosedSpace ℂ), f (Diagram.singleChord.closedClass ℂ) = 1 := by
  refine Module.Projective.exists_dual_eq_one ℂ fun hc => ?_
  have hl : Diagram.singleChord.IsLegLinked := fun v => v.elim0
  rw [Diagram.closedClass, dif_pos hl] at hc
  refine SupportSpace.of_ne_zero_of_isEmpty (k := ℂ) (closed := fun _ : Unit => true)
    (Diagram.singleChord.toTangleDiagram hl).toSupport (inferInstanceAs (IsEmpty (Fin 0))) ?_
  rw [← SupportSpace.ofClosedSpace_of]
  exact (congrArg (SupportSpace.ofClosedSpace ℂ) hc).trans (map_zero _)

/-- **The corrected series from a limit.**  If along knots isotopic to `K` the series of
configuration space integrals tends to `X`, with `e/2` times the chord in degree one, then the
corrected series of `K` times `exp (e α / 2)` is `X`. -/
theorem anomalyCorrectedSeries_mul_exp_eq_of_tendsto
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {L : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hiso : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K.IsotopicB (L ε))
    {X : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle)} {e : ℂ}
    (hX : component _ 1 X = (e / 2) • Diagram.singleChord.closedClass ℂ)
    (hlim : ∀ (d : ℕ) (f : Module.Dual ℂ (ClosedSpace ℂ)),
      Tendsto (fun ε => f (component _ d (knotConfigurationSeries ℂ (L ε)))) (𝓝[>] (0 : ℝ))
        (𝓝 (f (component _ d X)))) :
    anomalyCorrectedSeries ℂ K * exp ((e / 2) • bottTaubesAnomaly ℂ) = X := by
  set α := bottTaubesAnomaly ℂ with hα
  have : IsScalarTower ℂ (ClosedSpace ℂ) (ClosedSpace ℂ) := IsScalarTower.right
  -- the Gauss integral tends to `e`
  have hI : Tendsto (fun ε => (gaussSelfLinking (L ε) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 e) := by
    obtain ⟨f, hf⟩ := exists_dual_closedClass_singleChord
    have h := (hlim 1 f).const_mul (2 : ℂ)
    rw [hX, map_smul, hf, smul_eq_mul, mul_one, mul_div_cancel₀ e two_ne_zero] at h
    refine h.congr fun ε => ?_
    rw [component_apply, knotConfigurationSeries, PowerSeries.coeff_mk, knotConfigurationTerm_one,
      map_smul, hf, smul_eq_mul, mul_one, gaussSelfLinking, Complex.coe_algebraMap]
    push_cast
    ring
  -- the correction is continuous in the Gauss integral
  have hexp : ∀ (c : ℂ) (j : ℕ), component _ j (exp (c • α)) =
      ∑ i ∈ Finset.range (j + 1), (algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹) * c ^ i) •
        component _ j (α ^ i) := fun c j => by
    rw [component_exp]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, map_smul, smul_smul]
  have key : anomalyCorrectedSeries ℂ K = X * exp ((-e / 2) • α) := by
    refine GradedCompletion.ext fun d => Module.eval_apply_injective ℂ (LinearMap.ext fun f => ?_)
    change f (component _ d (anomalyCorrectedSeries ℂ K)) = f (component _ d _)
    have hlhs : Tendsto (fun ε => f (component _ d (anomalyCorrectedSeries ℂ (L ε))))
        (𝓝[>] (0 : ℝ)) (𝓝 (f (component _ d (anomalyCorrectedSeries ℂ K)))) :=
      tendsto_const_nhds.congr' <| hiso.mono fun ε hε => by
        rw [anomalyCorrectedSeries_congr_of_isotopicB ℂ hε]
    refine tendsto_nhds_unique hlhs ?_
    have hval : ∀ (Z : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle))
        (c : ℂ), f (component _ d (Z * exp (c • α))) = ∑ p ∈ Finset.antidiagonal d,
          ∑ i ∈ Finset.range (p.2 + 1), (algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹) * c ^ i) *
            (f ∘ₗ LinearMap.mulRight ℂ (A := ClosedSpace ℂ) (component _ p.2 (α ^ i)))
              (component _ p.1 Z) := fun Z c => by
      rw [component_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hexp, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      rfl
    rw [hval]
    refine Tendsto.congr (fun ε => ?_) (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _
      fun i _ => (((hI.neg.div_const 2).pow i).const_mul _).mul (hlim p.1 _))
    rw [← hval, anomalyCorrectedSeries, correctByAnomaly, hα, Complex.coe_algebraMap]
    push_cast
    rfl
  have h0 : component _ 0 α = 0 := by
    rw [hα, component_apply]
    exact (PowerSeries.coeff_mk _ _).trans (bottTaubesAnomalyTerm_zero ℂ)
  rw [key, mul_assoc, ← exp_add (by rw [map_smul, h0, smul_zero]) (by rw [map_smul, h0, smul_zero])
    (((Commute.refl α).smul_left _).smul_right _), ← add_smul, neg_div, neg_add_cancel, zero_smul,
    exp_zero, mul_one]

end Jacobi

end
