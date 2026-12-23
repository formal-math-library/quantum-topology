/-
For `n = 2` the complex of factorizations of a link diagram computes Khovanov homology.
-/
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMarks
import Canon.Lemmas.KhovanovRozansky.SlTwoKhovanov

/-!
# The complex of factorizations for `n = 2`

The source says that its link homology for `n = 2` is Khovanov homology, up to the mirror image and
the sign of the second degree. This is proved here for the complex of factorizations of an oriented
link diagram with any marks, and decides which crossings are the positive ones.

## Main result

* `KhovanovRozansky.nonempty_homology_complex_two_linearEquiv`
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- **For `n = 2` the complex `C(D)` computes Khovanov homology**: `H₂^{i,j}(D) ≅ H^{i,-j}(D!)` for
every planar oriented link diagram `D` with any marks, where `D!` is the mirror image.  The
cohomology of a factorization is the sum of its two parities. -/
theorem nonempty_homology_complex_two_linearEquiv (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsPlanar) (m : Marking (TangleB.PD.ofLinkCode D)) (i j : ℤ) :
    Nonempty ((∀ e : ZMod 2,
        (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (complex 2 (TangleB.PD.ofLinkCode D) (linkOrientation D o) m (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).homology i) ≃ₗ[ℚ]
      KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i (-j)) := by
  obtain ⟨φ⟩ := nonempty_linkHomology_linearEquiv_homology_mirror D o hD i j
  have h := fun e => nonempty_homology_linearEquiv_linkComplex 2 D o m e i j
  exact ⟨(LinearEquiv.piCongrRight fun e => (h e).some).trans
    ((LinearEquiv.piFinTwo ℚ fun e => (linkComplex 2 D o e j).homology i).trans φ)⟩

end KhovanovRozansky
