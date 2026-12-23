/-
Layered data with a given metric on a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LayeredData

/-!
# Data with a given metric on walls

When a family of metrics and terms of equations on a four-orbifold is changed, the metric near some
hypersurfaces is to stay the given one. The layered data with this condition contain paths and
regular families.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.wallData W R C`: the layered data whose metric is
  the given one on `C`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isPathClosed_wallData`: paths.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isContinuationClass_wallData`: unique
  continuation.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ} {C : Set M} {Q : Perturbation F}

/-- The layered data whose metric is the given one on the set `C`. -/
def wallData (W : F.Ends N ε) (R : ℝ) (C : Set M) :
    Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z ∈ W.layeredData R | ∀ x ∈ C, z.1.toFun x = 1}

/-- **Paths** of data with a given metric on a set. -/
theorem isPathClosed_wallData [∀ k, PreconnectedSpace (N k).Slice] (hR : 0 < R)
    (hQ : (1, Q.toFun) ∈ W.lateData R) : Q.IsPathClosed (W.wallData R C) where
  switch_mem {_ _ _ c} hz _ hτ := ⟨layeredData_add_mem (a := c) (b := 1 - c) hz.1 hQ fun A x =>
    (hτ A x).trans (by module), hz.2⟩
  shrink_mem hz _ hG := ⟨lateData_subset_layeredData hR ⟨fun x hx => by
      rw [hG, eq_one_of_mem_layeredData hz.1 hx, ← add_smul, sub_add_cancel, one_smul], hQ.2⟩,
    fun x hx => by rw [hG, hz.2 x hx, ← add_smul, sub_add_cancel, one_smul]⟩

/-- **Unique continuation** for data with a given metric on a set. -/
theorem isContinuationClass_wallData [T2Space M] (hR : 0 < R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    W.IsContinuationClass (W.wallData R C) R where
  subset _ hz := layeredData_subset hR hM hz.1
  add_mem {_ _ q} hz hq hq' := ⟨layeredData_add_mem (a := 1) (b := 1) hz.1
    ⟨fun _ _ => rfl, fun _ _ hx => q.eq_zero fun h' => (hq _ h').not_gt hx, hq'⟩
      fun _ _ => by rw [one_smul, one_smul, Pi.add_apply], hz.2⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
