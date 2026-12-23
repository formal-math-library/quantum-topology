/-
The copy of the hat complex given by gradings, and the official copies of the hat complex.
-/
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint

/-!
# The graded hat complex of a diagram with one basepoint

For a pointed Heegaard diagram with one basepoint the proofs make a filtered complex,
`FloerAnalysis.Grid.gradedHatComplex`, from the generators, the hat differential, a Maslov grading
and a function on the generators that the differential does not raise.  Officially a filtered
complex is a copy of the hat complex, filtered by the points `z`, when it satisfies
`FloerAnalysis.IsHatComplex`.  Up to isomorphism these are the complexes of the proofs whose
function gives the filtration levels for `z`.

## Main definition

* `Published2.Links.GradedHatComplex.IsIsomorphic`: isomorphic filtered complexes.

## Main results

* `Published2.Links.GradedHatComplex.isHatComplex_iff`: the official copies are those of the proofs.
-/

open Set HeegaardFloer FloerAnalysis GridConcordance
open scoped Manifold ContDiff

namespace Published2.Links.GradedHatComplex

/-- Two filtered complexes are isomorphic when a bijection of their generators keeps the Maslov
grading, the level and the differential. -/
def IsIsomorphic (C C' : FilteredComplex) : Prop :=
  ∃ e : C.Generator ≃ C'.Generator, (∀ x, C'.maslov (e x) = C.maslov x) ∧
    (∀ x, C'.level (e x) = C.level x) ∧
      ∀ x y, C'.d (Finsupp.single (e x) 1) (e y) = C.d (Finsupp.single x 1) y

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- For a diagram with one basepoint, a filtered complex is a copy of the hat complex filtered by
the points `z` in the official sense exactly when it is isomorphic to a complex that the proofs make
from the generators, the hat differential, a Maslov grading `M` and levels `L` for `z`. -/
theorem isHatComplex_iff {z : Finset D.Surface} {C : FilteredComplex} :
    IsHatComplex D J z C ↔ ∃ (M L : D.Generator → ℤ)
      (hM : ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y) (μ : ℤ) (nw : Fin 1 → ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) → M x - M y = maslovDifference μ nw)
      (hsq : D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
      (hmono : ∀ x, ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x),
      D.IsLevel z L ∧ IsIsomorphic C (Grid.gradedHatComplex i₀ hM L hsq hmono) := by
  constructor
  · rintro ⟨e, hm, hl, hd⟩
    have hd' : ∀ x y, D.hatDifferential J (Finsupp.single x 1) y =
        C.d (Finsupp.single (e.symm x) 1) (e.symm y) := fun x y => by
      rw [hd, e.apply_symm_apply, e.apply_symm_apply]
    refine ⟨C.maslov ∘ e.symm, C.level ∘ e.symm, fun x y φ μ nw hμ hn => hm _ _ _ ?_, ?_,
      fun x y hy => ?_, hl, e, fun x => by simp, fun x => by simp, fun x y => (hd x y).symm⟩
    · rw [e.apply_symm_apply, e.apply_symm_apply]
      refine ⟨φ, μ, fun _ => nw 0, hμ, fun i => Subsingleton.elim i₀ i ▸ hn 0, ?_⟩
      simp [maslovDifference, Fintype.sum_subsingleton _ i₀]
    · let E : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (D.Generator →₀ ZMod 2) := Finsupp.domLCongr e
      have hD : D.hatDifferential J = E.toLinearMap ∘ₗ C.d ∘ₗ E.symm.toLinearMap := by
        refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
        simpa [E, Finsupp.domLCongr] using hd' x y
      rw [hD]
      refine LinearMap.ext fun v => ?_
      simpa using congrArg E (LinearMap.congr_fun C.d_comp_d (E.symm v))
    · refine C.level_le_of_mem_support (e.symm x) (e.symm y) ?_
      rwa [Finsupp.mem_support_iff, ← hd', ← Finsupp.mem_support_iff]
  · rintro ⟨M, L, hM, hsq, hmono, hL, e, h₁, h₂, h₃⟩
    refine ⟨e, fun x y m h => ?_, ?_, fun x y => (h₃ x y).symm⟩
    · rw [← h₁, ← h₁]
      exact Grid.maslov_sub_eq i₀ hM h
    · rwa [show C.level ∘ e.symm = L from funext fun x => by
        rw [Function.comp_apply, ← h₂, e.apply_symm_apply]]

end Published2.Links.GradedHatComplex
