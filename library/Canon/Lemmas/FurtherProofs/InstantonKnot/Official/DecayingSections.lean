/-
The linearised flow equation on weighted paths of smooth pairs.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator

/-!
# The linearised flow equation on paths of smooth pairs

The sections over the cylinder which decay at both ends are the paths of smooth pairs which decay
with all derivatives.  On them the linearised flow equation along a path of connections is the
derivative in time and the perturbed Hessians.

## Main definition

* `FurtherProofs.InstantonKnot.Official.decayingPath`: decaying sections as paths.

## Main results

* `FurtherProofs.InstantonKnot.Official.isPathSpace_cylinderSections`: the space of paths.
* `FurtherProofs.InstantonKnot.Official.isPathOperator_linearizedOperator`: the equation on it.
-/

open scoped Manifold ContDiff
open Set Manifold InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (restrictPair)
open FarTopology.InstantonClosed.Cylinder (weightExponent)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B)

/-- A decaying section as a path of smooth sections. -/
def decayingPath : decayingSections P →ₗ[ℝ]
    ℝ → SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs :=
  LinearMap.pi fun t => (pairEquiv g ho hA hB).toLinearMap ∘ₗ
    (LinearMap.proj t ∘ₗ (decayingSections P).subtype).codRestrict (pairForms P) fun u => u.2.1 t

/-- The pair of forms at a time of a decaying section. -/
theorem symm_decayingPath (u : decayingSections P) (t : ℝ) :
    ((pairEquiv g ho hA hB).symm (decayingPath g ho hA hB u t)).1 = u.1 t :=
  congrArg Subtype.val ((pairEquiv g ho hA hB).symm_apply_apply _)

/-- **The decaying sections are a space of weighted paths.** -/
theorem isPathSpace_cylinderSections {ι : Type*} [Fintype ι]
    {v : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))}
    {T : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
    {a b} (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac v T a b) :
    IsPathSpace h.solvableOperator (decayingPath g ho hA hB)
      (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ) where
  injective u u' e := Subtype.ext <| funext fun t => by
    rw [← symm_decayingPath g ho hA hB u t, e, symm_decayingPath]
  mem_range_iff p := by
    have key (q : ℝ → pairForms P) {r s : ℝ} :
        (fun t => pairEquiv g ho hA hB (q t)) ∈ weightedPaths h.solvableOperator r s ↔
          IsWeightedPair (fun t => Real.exp (-weightExponent r s t)) fun t => (q t).1 :=
      (mem_weightedPaths_iff h).trans
        (isReadingPath_pairEquiv_iff g ho hA hB fun t => (Real.exp_pos _).le)
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨δ, hδ, hu⟩ := (mem_cylinderSections_iff u.2.1).1 u.2
      exact ⟨⟨δ, hδ⟩, fun _ => (key fun t => ⟨u.1 t, u.2.1 t⟩).2 hu⟩
    · rintro ⟨i, hi⟩
      let q : ℝ → pairForms P := fun t => (pairEquiv g ho hA hB).symm (p t)
      have hq : (fun t => pairEquiv g ho hA hB (q t)) = p :=
        funext fun t => (pairEquiv g ho hA hB).apply_symm_apply (p t)
      exact ⟨⟨fun t => (q t).1, (mem_cylinderSections_iff fun t => (q t).2).2
        ⟨i, i.2, (key q).1 (hq ▸ hi ())⟩⟩, hq⟩

variable [MeasurableSpace M] [BorelSpace M] {w : Set M} (π : InstantonWeb.Perturbation A univ w)
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S)

include hS

/-- **The linearised equation** along a path of connections on paths of smooth pairs. -/
theorem isPathOperator_linearizedOperator {ι : Type*} [Fintype ι]
    {bas : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))} {C : ℝ → FrameOneForm A}
    {T : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)} {a b}
    (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac bas T a b)
    (hC : (quaternionBundle (I := I) g ho hA hB).IsConnectionPath fun t =>
      toForm (I := I) g ho hA (C t - B)) (hC' : ∀ t, P.IsConnection (C t)) :
    IsPathOperator T (fun t => S.hessian (hC.isConnection t) + T) (decayingPath g ho hA hB)
      fun u t => restrictPair (linearizedOperator g π L C u t) := fun u w hs => by
  funext t
  obtain ⟨i, hi⟩ := ((isPathSpace_cylinderSections g ho hA hB h).mem_range_iff _).1 ⟨u, rfl⟩
  have h1 := restrictPair_timeDeriv ho hA hB (u := u.1) (fun s => u.2.1 s) (t := t)
    fun x => hasDerivAt_apply h (hi ()) (hs t) x
  have h2 := restrictPair_extendedHessian ho hA hB π hS (hC' t)
    (T := T) (Q := S.hessian (hC.isConnection t) + T) (fun v x => by
      rw [add_sub_cancel_right]
      rfl) (decayingPath g ho hA hB u t)
  rw [symm_decayingPath] at h2
  refine (isLinearMap_restrictPair.map_add _ _).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
  rw [← symm_decayingPath g ho hA hB w t]
  refine (congrArg Subtype.val (map_add (pairEquiv g ho hA hB).symm _ _)).symm.trans
    (congrArg (fun v => ((pairEquiv g ho hA hB).symm v).1) ?_)
  rw [LinearMap.sub_apply]
  abel

end FurtherProofs.InstantonKnot.Official
