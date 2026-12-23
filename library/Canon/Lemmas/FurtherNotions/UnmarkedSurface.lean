/-
Extended surfaces as extended surfaces without marked points.
-/
import Canon.Bordism.ExtendedMorphism

/-!
# Extended surfaces without marked points

The extended surfaces of the theories of Gilmer and Masbaum have a finite set of coloured marked
points, which may be empty.  With an empty set they are the extended surfaces of Walker, and the
isotopy classes of their marked diffeomorphisms are those of the orientation-preserving
diffeomorphisms.

## Main results

* `FurtherNotions.MarkedExtendedSurface.points_eq_empty_iff`: the surfaces without marked points.
* `FurtherNotions.MarkedExtendedSurface.exists_markedClass_unmarked_equiv`: their isotopy classes.
-/

open BordismB BordismB.ClosedOrientedManifold

noncomputable section

namespace FurtherNotions.MarkedExtendedSurface

/-- **Surfaces without marked points are extended surfaces.**  The set of marked points of `Y` is
empty exactly when `Y` is the extended surface `X`, with no marked points, for exactly one `X`. -/
theorem points_eq_empty_iff (Y : MarkedExtendedSurface) :
    Y.points = ∅ ↔ ∃! X : ExtendedSurface, unmarked X = Y := by
  constructor
  · intro h
    refine ⟨Y.toExtendedSurface, ?_, fun X hX => congrArg toExtendedSurface hX⟩
    obtain ⟨Y, P, r, c⟩ := Y
    obtain rfl : P = ∅ := h
    simp only [unmarked, mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun p => absurd p.2 (Finset.notMem_empty _),
      funext fun p => absurd p.2 (Finset.notMem_empty _)⟩
  · rintro ⟨X, rfl, -⟩
    rfl

/-- **Isotopy classes without marked points.**  The isotopy classes of the marked diffeomorphisms
between extended surfaces `X` and `Y` without marked points are the isotopy classes of the
orientation-preserving diffeomorphisms from `X` to `Y`. -/
theorem exists_markedClass_unmarked_equiv (X Y : ExtendedSurface) :
    ∃ e : MarkedClass (unmarked X) (unmarked Y) ≃ IsotopyClass X.surface Y.surface,
      ∀ f : MarkedDiffeo (unmarked X) (unmarked Y),
        e (MarkedClass.mk f) = IsotopyClass.mk f.forget := by
  let g : OrientedDiffeo X.surface Y.surface → MarkedDiffeo (unmarked X) (unmarked Y) := fun f =>
    ⟨f.1, isMarkedDiffeo_iff.2 ⟨f.2, fun q hq => absurd hq (Finset.notMem_empty _),
      fun p => absurd p.2 (Finset.notMem_empty _)⟩⟩
  have hg : ∀ f f', f.Isotopic f' → (g f).Isotopic (g f') := by
    rintro _ _ ⟨F, hF, rfl, rfl⟩
    exact ⟨fun t => g (F t), hF, rfl, rfl⟩
  refine ⟨⟨Quot.map MarkedDiffeo.forget fun _ _ h => h.forget, Quot.map g hg, ?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨f⟩
    rfl
  · rintro ⟨f⟩
    rfl

end FurtherNotions.MarkedExtendedSurface
