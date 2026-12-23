import Canon.Lemmas.FurtherTheory.LogTreeChange
import Canon.Published3.Jacobi.SymmetrizationEquiv

/-!
# The symmetrization isomorphism for diagrams on strands

A proof about the tree part of the Kontsevich integral uses the symmetrization isomorphism from the
diagrams with legs of `m` colours onto the diagrams on `m` strands, and its extension to series of
diagrams.  Both are the official isomorphisms over the complex numbers, for the list of all colours.
The series are power series in the proof and sequences of terms in the official version.

## Main results

* `Published3.Links.LogTree.symmEquiv_eq`: the isomorphism of diagrams.
* `Published3.Links.LogTree.terms_seriesSymm`: the isomorphism of series.
-/

noncomputable section

namespace Published3.Links.LogTree

open Jacobi

/-- The formal sums of the graded completion of a graded algebra, as sequences of terms. -/
def terms {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [SetLike.GradedMonoid 𝒜] : GradedCompletion 𝒜 ≃ₗ[R] GradedCompletion.space 𝒜 where
  toFun x := ⟨fun d => GradedCompletion.component 𝒜 d x, x.2⟩
  invFun y := ⟨PowerSeries.mk y.1, fun d => by rw [PowerSeries.coeff_mk]; exact y.2 d⟩
  map_add' x y := Subtype.ext (funext fun d => map_add _ x y)
  map_smul' r x := Subtype.ext (funext fun d => map_smul _ r x)
  left_inv x := Subtype.ext (PowerSeries.ext fun d =>
    PowerSeries.coeff_mk d fun d => GradedCompletion.component 𝒜 d x)
  right_inv y := Subtype.ext (funext fun d => PowerSeries.coeff_mk d y.1)

/-- **The symmetrization isomorphism** from the diagrams with legs of `m` colours onto the diagrams
on `m` strands is the official one for the list of all colours. -/
theorem symmEquiv_eq (m : ℕ) : FurtherTheory.LogTree.symmEquiv m =
    Published3.symmetrizationEquiv ℂ (List.finRange m) (fun _ => SiteKind.asterisk)
      (fun _ => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (fun _ e => by cases e) :=
  LinearEquiv.ext fun _ => rfl

/-- **The symmetrization isomorphism of series** is the official one for the list of all colours. -/
theorem terms_seriesSymm (m : ℕ)
    (x : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Fin m => SiteKind.asterisk)) :
    terms _ (FurtherTheory.LogTree.seriesSymm m x) =
      seriesSymmetrization ℂ (List.finRange m) (fun _ => SiteKind.asterisk)
        (fun _ => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) (fun _ e => by cases e) (terms _ x) :=
  Subtype.ext (funext fun d => (FurtherTheory.LogTree.component_seriesSymm d x).trans (by
    rw [seriesSymmetrization, LinearEquiv.ofSubmodules_apply]
    rfl))

end Published3.Links.LogTree
