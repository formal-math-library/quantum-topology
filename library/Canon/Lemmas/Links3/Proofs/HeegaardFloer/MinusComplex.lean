import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain

/-!
# The minus complex of a doubly pointed diagram

The proof that the minus complex is invariant gives names to the differential and to the gradings
of the complex of a diagram with one pair of basepoints, and to the classes of Whitney disks
between two generators.  They are the official notions for one pair of basepoints on a knot: the
curves are the images of the circles of the diagram, the pair lies on the only component, and the
classes are those of the disks between the two tori of the diagram.

## Main results

* `Published3.Links.MinusComplex.isKnotGrading_iff`: the gradings of a knot diagram.
* `Published3.Links.MinusComplex.knotDifferential_eq`: the differential of a knot diagram.
* `Published3.Links.MinusComplex.differential_eq`: the differential of a doubly pointed diagram.
* `Published3.Links.MinusComplex.cls_eq`: the classes of disks between two generators.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Published3.Links.MinusComplex

section SphereDiagram

variable (D : MinusLaws.SphereDiagram) (J : D.StructurePath)

/-- The gradings of the minus complex of a diagram of the three-sphere with a second basepoint `z`
are the official gradings for the one pair of basepoints `(D.basepoint, z)` on one component. -/
theorem isKnotGrading_iff (z : D.Surface) (M : D.Generator → ℤ) (A : D.Generator → Fin 1 → ℚ) :
    MinusLaws.IsKnotGrading D z J M A ↔
      IsGrading (range ∘ D.lower) (range ∘ D.upper) ![D.basepoint] ![z] J ![0] M A := by
  rw [show ![D.basepoint] = fun _ : Fin 1 => D.basepoint from Matrix.cons_fin_one _ _,
    show ![z] = fun _ : Fin 1 => z from Matrix.cons_fin_one _ _,
    show (![0] : Fin 1 → Fin 1) = id from Subsingleton.elim _ _]

/-- The differential of the minus complex of a diagram of the three-sphere is the official one for
its single basepoint. -/
theorem knotDifferential_eq :
    MinusLaws.knotDifferential D J =
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) ![D.basepoint] J := by
  rw [show ![D.basepoint] = fun _ : Fin 1 => D.basepoint from Matrix.cons_fin_one _ _]

end SphereDiagram

/-- The differential of the minus complex of a doubly pointed diagram is the official one for all
the basepoints of the diagram, of which there is one. -/
theorem differential_eq (P : DoublyPointed) (J : P.Path) :
    P.differential J =
      minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper)
        (fun i : Fin 1 => P.D.w (i.cast P.k_eq_one.symm)) J := by
  rw [show (fun i : Fin 1 => P.D.w (i.cast P.k_eq_one.symm)) = fun _ => P.D.w P.m from
    funext fun i => congrArg P.D.w (Fin.ext (by have := P.m.2; have := P.k_eq_one; simp; omega))]

/-- The classes between two generators in the proof are the official classes of Whitney disks from
the first to the second, for the tori of the two families of circles. -/
theorem cls_eq {S : Type*} [TopologicalSpace S] {d : ℕ} (α β : Fin d → Circle → S)
    (x y : Degeneration.Gen α β) :
    Degeneration.Cls α β x y =
      WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) (x : SymmetricProductSpace S d) y :=
  rfl

end Published3.Links.MinusComplex
