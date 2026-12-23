/-
Connections over the slices of a cube of resolutions have no parallel sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Paths
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice
import Canon.Lemmas.FurtherProofs.SingularForms.FlatSections

/-!
# Parallel sections at a vertex

The bundle of a slice of a cube of resolutions is isomorphic to that of the singular connections of
a link with an arc, and these are irreducible.

## Main result

* `FurtherProofs.SingularCube.VertexSlice.eq_zero_of_covForm`: there are no parallel sections.
-/

open SingularInstanton
open scoped Quaternion

namespace FurtherProofs.SingularCube.VertexSlice

open Orbifold

/-- **Connections over the slice** of a vertex have no parallel sections. -/
theorem eq_zero_of_covForm {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
    {K : FloerSlice} {s : P.Crossing → Fin 2} (S : VertexSlice X K s)
    {A : K.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : K.bundle.IsConnection A)
    {f : K.Space → ℍ[ℝ]} (hf : K.bundle.IsSmooth f) (h0 : ∀ x, (f x).re = 0)
    (hp : K.bundle.covForm A f = 0) : f = 0 := by
  have := S.compactSpace
  obtain ⟨-, -, hG, -, -, hm, -⟩ := (X.aux s).isAdmissible
  have h := S.isTurn.symm
  have hf : K.bundle.IsTest f := ⟨hf, .of_compactSpace _, h0⟩
  have h1 := h.isTest_symm_apply hf
  have h2 := S.isCarriedFrom.isSphere.eq_zero_of_covForm hG hm (h.isConnection_carry.2 hA)
    h1.isSmooth h1.re_eq_zero (by
      rw [h.covForm_carry_eq hf, hp]
      exact funext fun x => map_zero _)
  exact funext fun x => (map_eq_zero_iff _ (S.turn x).injective).1 (congrFun h2 x)

end FurtherProofs.SingularCube.VertexSlice
