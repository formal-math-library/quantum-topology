/-
The generators of the instanton complex of a marked three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Critical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique

/-!
# Critical classes

All marked bundles over a curve are isomorphic, so the generators of the instanton complex are the
classes of critical connections of one quaternion bundle.

## Main definitions

* `ofCritical`: a critical connection of the quaternion bundle as a marked connection.
* `classEquiv`: the generators of the complex.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
  (a : FloerData I (∅ : Set M) univ w) (hA : ∀ i, Convex ℝ (a.atlas.domain i))
  {θ : M → ℂ} (hw : InstantonFloer.Admissible.IsTransverseCurve I θ w)
  (c : MarkedConnection a.atlas univ w)
  {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)

omit [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] in
/-- A form with imaginary values is the difference of two connections. -/
theorem toForm_add_ofForm_sub {b : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : ∀ x i, (b x i).re = 0) :
    toForm (I := I) a.metric a.isOriented hA
      (c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle b - c.form) = b := by
  rw [add_sub_cancel_left, toForm_ofForm _ _ _ _ hb]

/-- A critical connection of the quaternion bundle as a connection of the marked bundle. -/
def ofCritical (b : {b // S.IsCritical b}) : a.CriticalPoint :=
  have h := isConnection_add c.isConnection
    (isOneForm_ofForm a.metric a.isOriented hA c.isConnection b.2.1.1)
  ⟨⟨c.bundle, c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle b.1, h, c.spin,
    c.isMarking⟩, (isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS h).1
      ((toForm_add_ofForm_sub a hA c b.2.1.2).symm ▸ b.2)⟩

include hw in
/-- Gauge equivalent critical connections are isomorphic, and conversely. -/
theorem ofCritical_eq_iff (b b' : {b // S.IsCritical b}) :
    (Quot.mk _ (ofCritical a hA c hS b) : a.CriticalClass) = Quot.mk _ (ofCritical a hA c hS b') ↔
      (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).IsGaugeEquivalent
        b.1 b'.1 := by
  have h := isGaugeEquivalent_iff (J := I) a.metric a.isOriented hA hw c
    (ofCritical a hA c hS b').1.isConnection (ofCritical a hA c hS b).1.isConnection
  rw [eq_comm, criticalClass_eq_iff]
  refine Iff.trans h.symm ?_
  exact iff_of_eq (congrArg₂ _ (toForm_add_ofForm_sub a hA c b.2.1.2)
    (toForm_add_ofForm_sub a hA c b'.2.1.2))

/-- **The generators of the complex** are the classes of critical connections of the quaternion
bundle. -/
def classEquiv : S.CriticalClass ≃ a.CriticalClass :=
  Equiv.ofBijective (Quotient.lift (fun b => Quot.mk _ (ofCritical a hA c hS b)) fun b b' h =>
    (ofCritical_eq_iff a hA hw c hS b b').2 h) <| by
    refine ⟨fun x y => Quotient.inductionOn₂ x y fun b b' h =>
      Quotient.sound ((ofCritical_eq_iff a hA hw c hS b b').1 h), fun x => ?_⟩
    obtain ⟨c', rfl⟩ := Quot.exists_rep x
    obtain ⟨τ, hτ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hw c'.1.isMarking c.isMarking
    have hB := isConnection_carriedForm hτ c'.1.isConnection
    have h1 := mem_criticalSet_of_isIso (c := c'.1) (c' := ⟨c.bundle, _, hB, c.spin, c.isMarking⟩)
      a.metric a.perturbation ⟨hτ, carries_carriedForm hτ, hL⟩ c'.2
    let b : {b // S.IsCritical b} :=
      ⟨_, (isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS hB).2 h1⟩
    refine ⟨⟦b⟧, (Quot.sound ⟨τ, hτ, ?_, hL⟩).symm⟩
    have h2 : (ofCritical a hA c hS b).1.form = carriedForm τ c'.1.form := by
      show c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle _ = _
      rw [ofForm_toForm a.metric a.isOriented hA c.isConnection (isOneForm_sub hB c.isConnection),
        add_sub_cancel]
    exact h2 ▸ carries_carriedForm hτ

end FurtherProofs.InstantonKnot.Official
