/-
The cells of the system of cusp vectors, as cells of the canonical decomposition.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells
import Canon.Lemmas.SpineCalculus.Filling.CellSets
import Canon.Published2.CanonicalDecomposition.TwoCell

/-!
# The cells of the canonical decomposition as finite sets of sites

The proofs define cells and two-dimensional cells for a system of vectors in Minkowski space.  The
light cone vectors of the horoballs at the cusps of an oriented hyperbolic structure form such a
system.  Its cells are the official 3-cells of the canonical decomposition, and its two-dimensional
cells are the official 2-cells: a finite set of vectors corresponds to the set of their points at
infinity.

## Main results

* `Published2.Links.CanonicalDecomposition.isCellSet_iff`: the 3-cells.
* `Published2.Links.CanonicalDecomposition.isTwoCell_iff`: the 2-cells.
-/

open Set Hyperbolic Hyperbolic.CompleteStructure SpineCalculus SpineCalculus.EpsteinPenner
open scoped MatrixGroups

namespace Published2.Links.CanonicalDecomposition

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- **3-cells.**  Let `g` be lifts of neighbourhoods of equal volume of the cusps of an oriented
structure.  A finite set of cusp vectors is a cell in the sense of the proofs exactly when their
points at infinity are the vertices of a 3-cell of the canonical decomposition. -/
theorem isCellSet_iff (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    (hg : S.IsEqualVolumeSystem g) (A : Finset (CuspSite hΓ g)) :
    Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A ↔
      S.IsCanonicalCell g (cuspPoint hΓ g '' A) := by
  rw [isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [cellPoints, (cuspPoint_injective h).image_injective.eq_iff, eq_comm]

/-- **2-cells.**  Under the same assumptions, a finite set of cusp vectors is a two-dimensional cell
in the sense of the proofs exactly when their points at infinity are the vertices of a 2-cell of the
canonical decomposition. -/
theorem isTwoCell_iff [DecidableEq (CuspSite hΓ g)] (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    (hg : S.IsEqualVolumeSystem g) (F : Finset (CuspSite hΓ g)) :
    Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F ↔
      Published2.CanonicalDecomposition.IsTwoCell S g (cuspPoint hΓ g '' F) := by
  have hinj := cuspPoint_injective (hΓ := hΓ) h
  have key (P) (hP : S.IsCanonicalCell g P) :
      ∃ A : Finset (CuspSite hΓ g), cuspPoint hΓ g '' A = P := by
    obtain ⟨x, hx, rfl⟩ := (isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg P).1 hP
    exact ⟨hx.1.finite_contact.toFinset, by rw [Finite.coe_toFinset, cellPoints]⟩
  constructor
  · rintro ⟨A, B, hA, hB, hne, rfl, h3⟩
    refine ⟨?_, _, _, (isCellSet_iff h hk hg A).1 hA, (isCellSet_iff h hk hg B).1 hB,
      fun e => hne (Finset.coe_injective (hinj.image_injective e)), ?_⟩
    · rwa [ncard_image_of_injective _ hinj, ncard_coe_finset]
    · rw [Finset.coe_inter, image_inter hinj]
  · rintro ⟨h3, P, P', hP, hP', hne, hF⟩
    obtain ⟨A, rfl⟩ := key P hP
    obtain ⟨B, rfl⟩ := key P' hP'
    refine ⟨A, B, (isCellSet_iff h hk hg A).2 hP, (isCellSet_iff h hk hg B).2 hP',
      fun e => hne (by rw [e]), ?_, ?_⟩
    · rw [← image_inter hinj, hinj.image_injective.eq_iff] at hF
      exact Finset.coe_injective (by rw [Finset.coe_inter, hF])
    · rwa [ncard_image_of_injective _ hinj, ncard_coe_finset] at h3

end Published2.Links.CanonicalDecomposition
