/-
Slices without perturbation which have a parallel one-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Differential
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CylinderForm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineParities
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ParallelForms

/-!
# Slices with a parallel one-form

A parallel one-form of length one on a closed three-orbifold gives a parallel self-dual two-form on
the cylinder.  The product with it is a complex structure of the one-forms, which commutes with the
linearised anti-self-dual equation.  So without a perturbation all critical connections have the
same degree modulo two, and the differential of the chains is zero.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.limitLine_comp_jetStructure`: complex linear equations.
* `FurtherProofs.Orbifold.SliceDatum.degree_eq`: the degrees are equal.
* `FurtherProofs.Orbifold.FloerSlice.differential_eq_zero`: **the differential is zero**.
-/

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I}

/-- **The linearised equation at a constant connection is complex linear** for a parallel one-form,
without a perturbation. -/
theorem SliceDatum.limitLine_comp_jetStructure (hN : N.term = 0) (B : {B // N.term.IsCritical B})
    {v : N.UnitForm} (hv : v.IsSmooth)
    (h0 : (MetricBundle.trivial N.frame ℝ).forms.gradient v.toFun = 0) :
    N.limitLine B ∘L v.jetStructure = v.lpStructure ∘L N.limitLine B := by
  obtain ⟨C, hC⟩ := N.frame.exists_isSobolevPiece_cylinder
  have h1 := (MetricBundle.trivial N.frame ℝ).isParallel_headForm
  rw [← MetricBundle.cylinder_values, MetricBundle.cylinder_trivial] at h1
  have h2 : (N.family Unit).term () = 0 := funext fun A =>
    (congrFun (N.perturbation.family_term ()) A).trans (N.perturbation_toFun_eq_zero hN A)
  have h3 (p : ℝ × N.Slice) (k : Fin 4) :
      (MetricBundle.trivial N.frame ℝ).forms.cylinder.deriv k (fun q => v.toFun q.2) p = 0 := by
    refine Fin.cases ?_ (fun i => ?_) k
    · exact (MetricBundle.cylinder_deriv_zero (hv.comp_snd.isDiffAt p)).trans
        (deriv_const p.1 (v.toFun p.2))
    · rw [MetricBundle.cylinder_deriv_succ (hv.comp_snd.isDiffAt p), ← MetricBundle.gradient_apply,
        h0]
      rfl
  rw [← N.operator_eq_limitLine (Λ := Unit) B ()]
  exact Family.operator_comp_jetStructure (w := v.twoForm) rfl h2 (isField_constant B.2.1)
    (N.bundle.cylinder.imaginaryForms.isEmbedded hC) (h1.isSmooth hv.comp_snd) <| funext fun p =>
      PiLp.ext fun k => (h1.deriv (hv.comp_snd.isDiffAt p) k).trans (by rw [h3, map_zero]; rfl)

/-- **All critical connections have the same degree** modulo two if there is a parallel one-form,
without a perturbation. -/
theorem SliceDatum.degree_eq (hN : N.term = 0) (hr : N.term.IsRegular) {v : N.UnitForm}
    (hv : v.IsSmooth) (h0 : (MetricBundle.trivial N.frame ℝ).forms.gradient v.toFun = 0)
    {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    (s t : N.CriticalClass) : d s = d t := by
  obtain ⟨B, rfl⟩ := Quotient.exists_rep s
  obtain ⟨C, rfl⟩ := Quotient.exists_rep t
  let β (B : {B // N.term.IsCritical B}) : ComplexTerm v :=
    ⟨N.term.limitTerm B.2.1, isInvertible_limitLine hr B, limitLine_comp_jetStructure hN B hv h0⟩
  have h1 : InstantonKnot.HasParity (N.limitLines 1 B C) 0 :=
    InstantonKnot.hasParity_of_isAlmostComplex (J' := v.lpStructure) v.jetStructure_comp_self
      (ContinuousLinearMap.ext v.valueTerm_valueTerm) fun _ =>
        isAlmostComplex_of_mem_lines (β := β B) (β' := β C) (one_mul 1)
  obtain ⟨_, h2⟩ := ((N.cylinder.hasCylinder (.inr 0) hr).isGlueing B B C).exists
  have h3 := (hasParity_limitLines hr hd B C).unique h1 h2.second
  linear_combination h3 - CharTwo.add_self_eq_zero (d ⟦C⟧)

/-- **The differential is zero** if there is a parallel one-form, without a perturbation. -/
theorem FloerSlice.differential_eq_zero {N : FloerSlice} (hN : N.datum.term = 0)
    {v : N.datum.UnitForm} (hv : v.IsSmooth)
    (h0 : (MetricBundle.trivial N.frame ℝ).forms.gradient v.toFun = 0) : N.differential = 0 := by
  ext s t
  by_contra h
  have h1 := degree_of_differential_ne_zero h
  rw [SliceDatum.degree_eq hN N.isRegular hv h0 N.hasParity_cylinder t s] at h1
  exact one_ne_zero (left_eq_add.1 h1)

end FurtherProofs.Orbifold
