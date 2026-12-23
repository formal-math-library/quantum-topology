/-
Numbers of solutions modulo two for data which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism

/-!
# Numbers of solutions which automorphisms keep

The solutions on a bordism are counted modulo two, for all limits at the ends.  The data may be kept
by automorphisms of the bundle which do not depend on the time on the ends.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsKeptCount X U c`: the values of `c` are the numbers of
  solutions on the bordism `X` for data which the automorphisms `U` keep.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsKeptCount.comp`: fewer automorphisms.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open ModTwoSlice

variable {ι κ : Type} {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice} {X : Bordism N N'} {Γ : Type*}
  {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : EndFunction (Sum.elim N N')}

/-- The automorphisms `U` of the bundle of the model `m` do not depend on the time on the ends, and
the perturbation `Q` commutes with them. -/
structure Model.IsKept (m : X.Model) (U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (Q : (X.Space → PropertyP.FormSpace) → X.Space → PropertyP.FormSpace) : Prop where
  exists_keeps (g : Γ) : ∃ b, ∃ h : m.bundle.IsTurn m.bundle (U g) b, h.Keeps Q
  apply_map (g : Γ) (e : ι ⊕ κ) {s t : ℝ} (y : (slice N N' e).Slice) : 0 < endSign ι κ e * s →
    0 < endSign ι κ e * t →
      U g ((m.ends.endAt e).map (s, y)) = U g ((m.ends.endAt e).map (t, y))

variable (X U c) in
/-- The values of `c` are the numbers modulo two of the solutions on the bordism `X` for regular
data which the automorphisms `U` keep. -/
def IsKeptCount : Prop :=
  ∃ (m : X.Model) (P : Family m.bundle Unit), P.metric () = 1 ∧
    (∃ R > 0, P.IsSlicedAfter m.ends 0 R) ∧ P.IsRegularOver m.ends (fun _ _ => ()) univ 0 ∧
      m.IsKept U (P.term ()) ∧
        c = fun x => (P.problem fun _ _ => ()).parity {z | z.2 ∈ m.ends.withLimits x}

/-- Fewer automorphisms. -/
theorem IsKeptCount.comp (h : X.IsKeptCount U c) {Γ' : Type*} (f : Γ' → Γ) :
    X.IsKeptCount (fun g => U (f g)) c := by
  obtain ⟨m, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨m, P, h1, h2, h3, ⟨fun g => h4.exists_keeps (f g), fun g => h4.apply_map (f g)⟩, h5⟩

end FurtherProofs.Orbifold.Bordism
