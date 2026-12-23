/-
Surfaces with a sheet in space-time that a map to the Hopf link describes.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.FurtherProofs.SingularModel.PullDisc

/-!
# Maps to the Hopf link, in space-time

A smooth map of `ℝ × S³` to the pairs of complex numbers other than zero describes a surface with a
sheet: on the surface one of the two numbers vanishes, and on the sheet both are real and not
negative.  The pullback of the flat connection of the Hopf link is a connection off the two.

## Main definitions

* `FurtherProofs.SingularModel.pathModel`: the pullback of the flat connection.
* `FurtherProofs.SingularModel.IsHopfMapAlong`: maps that describe a surface with a sheet.
-/

open scoped Quaternion ContDiff Real ComplexOrder
open SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

/-- The pullback of the flat connection of the Hopf link along the map `Ψ`. -/
def pathModel (Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ) : PairPath := fun t =>
  (fun x => (π / 2 * potentialForm (Ψ (t, x)) (fderiv ℝ Ψ (t, x) (1, 0))) • imUnit 1 +
    (π / 2 * potentialForm (Ψ (t, x)).swap (fderiv ℝ Ψ (t, x) (1, 0)).swap) • imUnit 0,
  pullModel fun x => Ψ (t, x))

/-- The map `Ψ` describes the surface `S` with the sheet `R`: they are the preimages of the pairs in
which one of the numbers is `0`, and of those in which both are real and not negative,
transversely. -/
structure IsHopfMapAlong (S R : Set (ℝ × ℍ[ℝ])) (Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ Ψ
  ne_zero : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → Ψ p ≠ 0
  mem_surface_iff : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → (p ∈ S ↔ (Ψ p).1 = 0 ∨ (Ψ p).2 = 0)
  mem_sheet_iff : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → (p ∈ R ↔ 0 ≤ (Ψ p).1 ∧ 0 ≤ (Ψ p).2)
  surjective_fst : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → (Ψ p).1 = 0 →
    Function.Surjective (surfaceDeriv (fun t x => (Ψ (t, x)).1) p)
  surjective_snd : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → (Ψ p).2 = 0 →
    Function.Surjective (surfaceDeriv (fun t x => (Ψ (t, x)).2) p)
  surjective_im : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → p ∈ R → p ∉ S →
    Function.Surjective (surfaceDeriv (fun t x => imPair (Ψ (t, x))) p)

/-- Off the surface and the sheet the map takes values in the domain of the flat connection. -/
theorem IsHopfMapAlong.mem_twoCone {S R : Set (ℝ × ℍ[ℝ])} {Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ}
    (h : IsHopfMapAlong S R Ψ) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ sliceComplement S R t) :
    Ψ (t, x) ∈ twoCone := by
  obtain ⟨hx1, hS, hR⟩ := hx
  rw [h.mem_surface_iff _ hx1, not_or] at hS
  rw [h.mem_sheet_iff _ hx1, Complex.nonneg_iff, Complex.nonneg_iff] at hR
  refine ⟨hS.1, hS.2, ?_⟩
  by_contra! h3
  exact hR ⟨⟨h3.2.1, h3.1.symm⟩, h3.2.2.2, h3.2.2.1.symm⟩

end FurtherProofs.SingularModel
