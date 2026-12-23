/-
The slice terms of good data of instanton homology.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm

/-!
# Regular slice terms

The critical connections of good data of instanton homology are non-degenerate.  So on every marked
bundle the perturbation gives a regular slice term, and its critical classes are the generators of
the complex.

## Main results

* `exists_isRegular`: the slice term is regular.
* `exists_classEquiv_carriedForm`: isomorphisms of marked bundles keep the classes.
-/

open scoped ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
  (a : FloerData I (∅ : Set M) univ w) (hA : ∀ i, Convex ℝ (a.atlas.domain i))

/-- **The slice term of good data** is regular. -/
theorem exists_isRegular (c : MarkedConnection a.atlas univ w) :
    ∃ S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection),
      S.IsSmoothTerm ∧ S.IsRegular ∧
        IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S := by
  obtain ⟨S, ⟨h1, -⟩, hS⟩ := exists_isSmoothTerm a.metric a.isOriented hA a.perturbation c.spin
    c.isConnection
  refine ⟨S, h1, fun A hA' u hu => ?_, hS⟩
  have h2 := toForm_add_ofForm_sub a hA c hA'.1.2
  obtain ⟨B, hB, rfl⟩ : ∃ B, c.bundle.IsConnection B ∧
      toForm (I := I) a.metric a.isOriented hA (B - c.form) = A :=
    ⟨_, isConnection_add c.isConnection
      (isOneForm_ofForm a.metric a.isOriented hA c.isConnection hA'.1.1), h2⟩
  exact (isNondegenerate_iff a.metric a.isOriented hA c.isConnection hS hB).1
    (Supplements.isGoodOver a.isGood ⟨c.bundle, B, hB, c.spin, c.isMarking⟩
      ((isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS hB).1 hA')).1 u
        fun p => congrArg (fun v => (v p).1) hu

variable {θ : M → ℂ} (hw : IsTransverseCurve I θ w) {c : MarkedConnection a.atlas univ w}
  {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)

/-- **Isomorphisms of marked bundles** keep the classes of critical connections. -/
theorem exists_classEquiv_carriedForm (b : a.CriticalPoint) {τ : FrameZeroForm a.atlas}
    (hτ : b.1.bundle.IsBundleIso c.bundle τ)
    (hL : b.1.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ) :
    ∃ h, classEquiv a hA hw c hS ⟦⟨toForm (I := I) a.metric a.isOriented hA
      (carriedForm τ b.1.form - c.form), h⟩⟧ = Quot.mk _ b := by
  have hB := isConnection_carriedForm hτ b.1.isConnection
  have h1 := mem_criticalSet_of_isIso (c := b.1) (c' := ⟨c.bundle, _, hB, c.spin, c.isMarking⟩)
    a.metric a.perturbation ⟨hτ, carries_carriedForm hτ, hL⟩ b.2
  let b' : {b // S.IsCritical b} :=
    ⟨_, (isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS hB).2 h1⟩
  have h2 : (ofCritical a hA c hS b').1.form = carriedForm τ b.1.form := by
    show c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle _ = _
    rw [ofForm_toForm a.metric a.isOriented hA c.isConnection (isOneForm_sub hB c.isConnection),
      add_sub_cancel]
  have h3 : b.1.IsIso (ofCritical a hA c hS b').1 τ := ⟨hτ, h2 ▸ carries_carriedForm hτ, hL⟩
  exact ⟨b'.2, (Quot.sound ⟨τ, h3⟩).symm⟩

end FurtherProofs.InstantonKnot.Official
