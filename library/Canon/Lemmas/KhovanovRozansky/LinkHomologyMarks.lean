/-
The link homology of Khovanov and Rozansky does not depend on the marks.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.Lemmas.KhovanovRozansky.ComplexCohomology
import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.Marks

/-!
# Independence of the marks

The complex of factorizations of a marked oriented link diagram is equivalent to the complex of
the dart wiring of the diagram, whatever the marks.  So the complexes of one oriented link
diagram with two markings are isomorphic in the homotopy category of complexes over the homotopy
category of graded factorizations, and the cohomology of their factorizations gives complexes of
rational vector spaces with isomorphic homology.

## Main results

* `KhovanovRozansky.nonempty_homology_linearEquiv_of_marking`: the homology of the complex of
  rational vector spaces of an oriented link diagram, in one parity and one degree, is the same
  for any two markings.
* `KhovanovRozansky.nonempty_homology_linearEquiv_linkComplex`: with any marking it is the
  homology of `linkComplex`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable (n : ℕ) (D : Diagram.PD) (o : D.Orientation)

/-- The homology of the complex of rational vector spaces of an oriented link diagram, in the
parity `e` and the degree `j`, does not depend on the marking. -/
theorem nonempty_homology_linearEquiv_of_marking (m m' : Marking (TangleB.PD.ofLinkCode D))
    (e : ZMod 2) (i j : ℤ) :
    Nonempty
      ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (complex n (TangleB.PD.ofLinkCode D) (linkOrientation D o) m (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).homology i ≃ₗ[ℚ]
        (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (complex n (TangleB.PD.ofLinkCode D) (linkOrientation D o) m' (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).homology i) := by
  have C := wiringCalculus n
  obtain ⟨φ⟩ := (C.complexEquiv_strict_dartComplex (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) m (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).trans
    (C.complexEquiv_strict_dartComplex (TangleB.PD.ofLinkCode D) (linkOrientation D o) m'
      (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).symm
  obtain ⟨e₁⟩ := nonempty_complexCohomology_linearEquiv (Iso.refl _) e i j
    (K := hmfComplex (complex.strict n (TangleB.PD.ofLinkCode D) (linkOrientation D o) m
      (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)))
  obtain ⟨e₂⟩ := nonempty_complexCohomology_linearEquiv φ e i j
  exact ⟨e₁.symm.trans e₂⟩

/-- The homology of the complex of rational vector spaces of an oriented link diagram with any
marking is the homology of `linkComplex`, the complex of the diagram marked once on every arc
between two crossings. -/
theorem nonempty_homology_linearEquiv_linkComplex (m : Marking (TangleB.PD.ofLinkCode D))
    (e : ZMod 2) (i j : ℤ) :
    Nonempty
      ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (complex n (TangleB.PD.ofLinkCode D) (linkOrientation D o) m (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).homology i ≃ₗ[ℚ]
        (linkComplex n D o e j).homology i) :=
  nonempty_homology_linearEquiv_of_marking n D o m _ e i j

end KhovanovRozansky
