/-
The generators of instanton homology are non-degenerate.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian

/-!
# The generators

The data of the instanton homology of a closed three-manifold are good, so the critical connections
on its slice are non-degenerate.  There are finitely many of them up to gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.isRegular`: critical connections are non-degenerate.
* `FurtherProofs.InstantonKnot.FloerSlice.finite_criticalClass`: there are finitely many classes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Critical connections** are non-degenerate for good data. -/
theorem Official.isRegular {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
    (a : FloerData I (∅ : Set M) univ w) (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (c : MarkedConnection a.atlas univ w)
    {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
    (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S) :
    S.IsRegular := by
  intro b hb u hu
  set c' := ofCritical a hA c hS ⟨b, hb⟩
  refine (isNondegenerate_iff a.metric a.isOriented hA c.isConnection hS c'.1.isConnection).1
    (Supplements.isGoodOver a.isGood c'.1 c'.2).1 u fun p => ?_
  have h {b' : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb' : b' = b)
      (hs : (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).forms.IsSmooth b') :
      ((quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).hessian hs u p).1 +
        WithLp.toLp 2 (0, S.deriv b' (fun y => (u y).1.snd) p) = 0 := by
    subst hb'
    exact congrArg (fun v : SmoothSection _ => (v p).1) hu
  exact h (toForm_add_ofForm_sub a hA c hb.1.2) _

end FurtherProofs.InstantonKnot

namespace FurtherProofs.InstantonKnot.FloerSlice

variable (N : FloerSlice)

instance : ConnectedSpace N.datum.Slice := N.marked.connectedSpace

/-- **The critical connections** are non-degenerate. -/
theorem isRegular : N.datum.term.IsRegular :=
  letI := borel N.Space
  haveI : BorelSpace N.Space := ⟨rfl⟩
  Official.isRegular N.data.toWebData (fun i => (N.data.isPositive i).1) N.reference
    N.exists_term.choose_spec.2

/-- **The critical classes** are finitely many. -/
theorem finite_criticalClass : Finite N.datum.CriticalClass :=
  N.datum.term.finite_criticalClass N.isRegular

end FurtherProofs.InstantonKnot.FloerSlice
