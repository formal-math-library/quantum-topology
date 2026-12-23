import Canon.KacMoody.StandardDatum
import Canon.Lemmas.KacMoody.Lauda.Family

/-!
# The candidates for the indecomposable 1-morphisms of the 2-category of `sl₂`

The proof of Lauda's theorem on the indecomposable 1-morphisms of the 2-category for `sl₂` names
the matrix `Q` and the 1-morphisms `E^(a) F^(b) 1_n {s}` and `F^(b) E^(a) 1_n {s}`.  The matrix is
that of Khovanov and Lauda for the Cartan matrix `(2)`, and the 1-morphisms are the official
divided powers of the sequences with the letters `E`, `F` and `F`, `E`, shifted by `s`.

## Main results

* `Published3.Links.SlCandidates.qmat_eq`: the matrix `Q`.
* `Published3.Links.SlCandidates.candEF_eq`, `Published3.Links.SlCandidates.candFE_eq`: the
  candidates are the shifts of divided powers.
-/

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace Published3.Links.SlCandidates

open KacMoody

/-- The matrix `Q` of `sl₂` is the one that Khovanov and Lauda attach to the Cartan matrix
`(2)`. -/
theorem qmat_eq : Sl2.qmat = standardDatum ℤ Sl2.cartan := by
  funext i j
  rw [standardDatum, if_pos (Subsingleton.elim i j)]

attribute [local instance] Sl2.grading

/-- The candidate `E^(a) F^(b) 1_n {s}` is the divided power of the sequence `E^(a), F^(b)` at the
weight `n`, shifted by `s`. -/
theorem candEF_eq (n m : ℤ) (p : Sl2.Idx n m) :
    Sl2.candEF n m p =
      (U.completedShift ℤ Sl2.root Sl2.coroot Sl2.qmat Sl2.bubble Sl2.cartan Sl2.coroot_root
        Sl2.qmat_self Sl2.qmat_homogeneous n m p.1.2.2).obj
        (U.dividedPower ℤ Sl2.root Sl2.coroot Sl2.qmat Sl2.bubble Sl2.cartan Sl2.coroot_root
          Sl2.qmat_self Sl2.qmat_homogeneous [(1, 0, p.1.1), (-1, 0, p.1.2.1)] n m
          ((Sl2.wtDiv_EF p.1.1 p.1.2.1 n).trans p.2)) :=
  (U.translate_dividedPower Sl2.cartan Sl2.coroot_root Sl2.qmat_self Sl2.qmat_homogeneous _ n m _
    _).symm

/-- The candidate `F^(b) E^(a) 1_n {s}` is the divided power of the sequence `F^(b), E^(a)` at the
weight `n`, shifted by `s`. -/
theorem candFE_eq (n m : ℤ) (p : Sl2.Idx n m) :
    Sl2.candFE n m p =
      (U.completedShift ℤ Sl2.root Sl2.coroot Sl2.qmat Sl2.bubble Sl2.cartan Sl2.coroot_root
        Sl2.qmat_self Sl2.qmat_homogeneous n m p.1.2.2).obj
        (U.dividedPower ℤ Sl2.root Sl2.coroot Sl2.qmat Sl2.bubble Sl2.cartan Sl2.coroot_root
          Sl2.qmat_self Sl2.qmat_homogeneous [(-1, 0, p.1.2.1), (1, 0, p.1.1)] n m
          ((Sl2.wtDiv_FE p.1.1 p.1.2.1 n).trans p.2)) :=
  (U.translate_dividedPower Sl2.cartan Sl2.coroot_root Sl2.qmat_self Sl2.qmat_homogeneous _ n m _
    _).symm

end Published3.Links.SlCandidates
