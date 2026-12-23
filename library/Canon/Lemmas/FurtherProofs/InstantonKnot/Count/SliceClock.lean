/-
Functions which tell the generators of the instanton complex apart.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Separation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Nondegenerate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CylinderTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FormSize

/-!
# Clocks exist

For each generator of the instanton complex there is a cylinder function which is zero near it and
one near all other generators, since cylinder functions tell connections apart.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isSmoothTerm_isClock`,
  `FurtherProofs.InstantonKnot.FloerSlice.exists_isClock`: the functions.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace Matrix
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A connection near a critical class has a transform near each connection of the class. -/
theorem SliceDatum.IsNear.exists_gaugeTransform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : SliceDatum J} {δ : ℝ}
    {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.CriticalClass} (h : N.IsNear δ A s) {B}
    (hB : (⟦B⟧ : N.CriticalClass) = s) :
    ∃ u ∈ N.bundle.gaugeGroup, ∀ y, ‖N.bundle.gaugeTransform u A y - B.1 y‖ ≤ δ := by
  obtain ⟨B', hB', u, hu, h⟩ := h
  obtain ⟨v, hv, hvB⟩ := Quotient.exact (hB'.trans hB.symm)
  refine ⟨u * v, N.bundle.gaugeGroup.mul_mem hu hv, fun y => le_of_eq_of_le ?_ (h y)⟩
  rw [← hvB, QuaternionBundle.gaugeTransform_mul hu hv,
    QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hv.2 y)]

/-- **Smooth clocks exist**: for each generator there is a smooth function which is zero near it and
one near all others. -/
theorem FloerSlice.exists_isSmoothTerm_isClock (N : FloerSlice)
    (e : OrientedFrame N.marked.orientation) (s : N.datum.CriticalClass) :
    ∃ S : SliceTerm N.datum.bundle, S.IsSmoothTerm ∧ N.datum.IsClock S s := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have hA := fun i => (N.data.isPositive i).1
  have hS := N.exists_term.choose_spec.2
  have : Finite N.datum.CriticalClass := .of_equiv N.Generator N.classEquiv.symm
  -- one connection in each class
  let X (t : N.datum.CriticalClass) : N.data.toWebData.CriticalPoint :=
    Official.ofCritical N.data.toWebData hA N.reference hS t.out
  let Y (t : N.datum.CriticalClass) : FrameOneForm N.data.atlas := (X t).1.form
  have hX (t : N.datum.CriticalClass) (h : ∃ τ, (X s).1.IsIso (X t).1 τ) : t = s := by
    have h1 := (Official.ofCritical_eq_iff N.data.toWebData hA N.marked.isTransverseCurve
      N.reference hS s.out t.out).1 ((criticalClass_eq_iff _ _ _).2 h)
    rw [← Quotient.out_eq s, ← Quotient.out_eq t]
    exact (Quotient.sound h1).symm
  have hP : HasNoParallel N.reference.bundle (X s).1.form :=
    Detects.hasNoParallel (T := ∅) fun u hu h _ =>
      (Supplements.isGoodOver N.data.toWebData.isGood (X s).1 (X s).2).1 u hu.1 hu.2 h
  obtain ⟨D, δ, hδ, hD⟩ := exists_cylinderDatum_separating e N.data.metric
    N.marked.isTransverseCurve (L := N.reference.spin) (ι := {t // t ≠ s}) (B₀ := (X s).1.form)
    (B := fun t => (X t).1.form) (X s).1.isConnection hP (fun t => (X t).1.isConnection)
    fun t τ h1 h2 h3 => t.2 (hX t ⟨τ, h1, h3, h2⟩)
  obtain ⟨S, hS', hSD⟩ := Official.exists_sliceTerm_cylinder (I := 𝓡 3) N.data.metric
    N.data.isOriented hA N.reference.isConnection N.reference.spin D
  -- the values of the function at connections near a class
  let C : ℝ := 3 * ‖skewOf‖ + 1
  have hC : 0 < C := by positivity
  have key {a} (ha : N.bundle.IsConnection a) (t : N.datum.CriticalClass)
      (h : N.datum.IsNear (δ / C) a t) : ∃ B', N.reference.bundle.IsConnection B' ∧
        S.function a = D.eval N.reference.spin B' ∧ ∀ i, ∀ x ∈ N.data.atlas.domain i,
          ∀ c : EuclideanSpace ℝ (Fin 3), ∑ μ, ∑ ν, N.data.metric.gram i x μ ν * c μ * c ν ≤ 1 →
            ‖∑ μ, c μ • (B' i x μ - Y t i x μ)‖ ≤ δ := by
    obtain ⟨u, hu, h⟩ := h.exists_gaugeTransform (Quotient.out_eq t)
    have hw : N.bundle.IsConnection (N.bundle.gaugeTransform u a) := ha.gaugeTransform hu
    have hB' := isConnection_add N.reference.isConnection (Official.isOneForm_ofForm (I := 𝓡 3)
      N.data.metric N.data.isOriented hA N.reference.isConnection hw.1)
    refine ⟨_, hB', (S.function_gaugeTransform ha hu).symm.trans (hSD _ hw), fun i x hx c hc => ?_⟩
    refine (Official.norm_sum_smul_le (I := 𝓡 3) N.data.metric N.data.isOriented hA
      N.reference.isConnection (isOneForm_sub hB' (X t).1.isConnection) hx hc).trans ?_
    have h1 := Official.toForm_ofForm_sub (I := 𝓡 3) N.data.metric N.data.isOriented hA
      N.reference.bundle N.reference.form hw.2 t.out.2.1.2
    refine (mul_le_mul_of_nonneg_left ((congrArg norm (congrFun h1 _)).trans_le (h _))
      (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hC, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simp [C]) hδ.le
  refine ⟨S, hS'.1, δ / C, by positivity, fun a ha => ⟨fun h => ?_, fun t ht h => ?_⟩⟩
  · obtain ⟨B', hB', h1, h2⟩ := key ha s h
    exact h1.trans ((hD B' hB').1 h2)
  · obtain ⟨B', hB', h1, h2⟩ := key ha t h
    exact h1.trans ((hD B' hB').2 ⟨t, ht⟩ h2)

/-- **Clocks exist.** -/
theorem FloerSlice.exists_isClock (N : FloerSlice) (e : OrientedFrame N.marked.orientation)
    (s : N.datum.CriticalClass) : ∃ S : SliceTerm N.datum.bundle, N.datum.IsClock S s :=
  (N.exists_isSmoothTerm_isClock e s).imp fun _ h => h.2

end FurtherProofs.InstantonKnot
