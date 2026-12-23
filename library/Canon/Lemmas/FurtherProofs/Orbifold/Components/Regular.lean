/-
Regular perturbations and the components of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Hessian
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Smooth
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound

/-!
# Regular perturbations and components

The restrictions of a smooth or regular local perturbation to the components of a closed
three-orbifold are smooth or regular.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.gluePairs u`: pairs of functions and one-forms which are
  given on the components.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.hessian_gluePairs`: the extended Hessian.
* `FurtherProofs.Orbifold.SliceDatum.isSmoothTerm_component`,
  `FurtherProofs.Orbifold.SliceDatum.isRegular_component`: the perturbations of the components.
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The perturbations of the components are smooth. -/
theorem isSmoothTerm_component (h : N.term.IsSmoothTerm) (k : ConnectedComponents N.Slice) :
    (N.component k).term.IsSmoothTerm := (N.isClopenPart_component k).isSmoothTerm_restrictField h

/-- Pairs which are given on the components. -/
def gluePairs (u : ∀ k, SmoothSection (N.component k).bundle.imaginaryPairs) :
    SmoothSection N.bundle.imaginaryPairs :=
  .mk _ (glue fun k => u k) <| (MetricBundle.IsClopenPart.isSmooth_iff_forall
    (fun k => (N.isClopenPart_component k).imaginaryPairs) N.exists_inclusion_eq).2 fun k => by
      rw [glue_comp_inclusion]
      exact (u k).isSmooth

theorem gluePairs_inclusion (u : ∀ k, SmoothSection (N.component k).bundle.imaginaryPairs)
    (k : ConnectedComponents N.Slice) (y : (N.component k).Slice) :
    gluePairs u (N.inclusion k y) = u k y := congrFun (glue_comp_inclusion (fun k => u k) k) y

/-- **The extended Hessian** of pairs which are given on the components. -/
theorem hessian_gluePairs (hN : N.term.IsLocal) {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : N.bundle.IsConnection A)
    (u : ∀ k, SmoothSection (N.component k).bundle.imaginaryPairs) :
    N.term.hessian hA (gluePairs u) = gluePairs fun k =>
      (N.component k).term.hessian (isConnection_iff_component.1 hA k) (u k) :=
  DFunLike.ext _ _ fun x => by
    obtain ⟨k, y, rfl⟩ := N.exists_inclusion_eq x
    rw [gluePairs_inclusion]
    exact ((N.isClopenPart_component k).hessian_comp hN hA
      (fun y => (gluePairs_inclusion u k y).symm) y).symm

/-- Pairs are given on the components. -/
theorem exists_gluePairs_eq (v : SmoothSection N.bundle.imaginaryPairs) :
    ∃ u, gluePairs (N := N) u = v :=
  ⟨fun k => .mk _ (v ∘ N.inclusion k) ((N.isClopenPart_component k).imaginaryPairs.isSmooth_comp
    v.isSmooth), DFunLike.coe_injective (eq_of_forall_comp_inclusion fun k =>
      funext (gluePairs_inclusion _ k))⟩

/-- **Regular perturbations** are regular over each component. -/
theorem isRegular_component [Nonempty N.CriticalClass] (hN : N.term.IsLocal)
    (h : N.term.IsRegular) (k : ConnectedComponents N.Slice) : (N.component k).term.IsRegular := by
  classical
  intro B hB u hu
  -- a critical connection which is the given one on the component
  obtain ⟨A₀, hA₀⟩ := (Classical.arbitrary N.CriticalClass).out
  set a := Function.update (fun l => A₀ ∘ N.inclusion l) k B
  have ha : a k = B := Function.update_self ..
  have hA : N.term.IsCritical (glue a) := (isCritical_iff_component hN).2 fun l => by
    rw [glue_comp_inclusion]
    rcases eq_or_ne l k with rfl | hl
    · rwa [ha]
    · have h1 : a l = A₀ ∘ N.inclusion l := Function.update_of_ne hl ..
      rw [h1]
      exact (isCritical_iff_component hN).1 hA₀ l
  -- the pair which vanishes on the other components
  have h1 : gluePairs (Pi.single k u) = 0 := by
    refine h _ hA _ ((hessian_gluePairs hN hA.1 _).trans ?_)
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨l, y, rfl⟩ := N.exists_inclusion_eq x
    rw [gluePairs_inclusion]
    rcases eq_or_ne l k with rfl | hl
    · have h2 : ∀ (B' : _) (hB' : (N.component l).bundle.IsConnection B'), B' = B →
          (N.component l).term.hessian hB' u = 0 := by
        rintro _ hB' rfl
        exact hu
      rw [Pi.single_eq_same, h2 _ _ ((glue_comp_inclusion a l).trans ha)]
      rfl
    · rw [Pi.single_eq_of_ne hl, map_zero]
      rfl
  refine DFunLike.ext _ _ fun y => ?_
  have h2 := gluePairs_inclusion (Pi.single k u) k y
  rw [h1, Pi.single_eq_same] at h2
  exact h2.symm

end FurtherProofs.Orbifold.SliceDatum
