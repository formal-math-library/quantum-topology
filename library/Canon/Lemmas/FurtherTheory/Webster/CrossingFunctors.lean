import Canon.FoamCategories.Webster.Crossing

/-!
# Functors of crossings for degrees in units of `1 / D`

For `D` the determinant of the Cartan matrix the bimodule `B_w` of the exchange of two neighbouring
red strands is `FoamCat.Webster.crossingBimodule`, so the functors of crossings are those of that
bimodule.

## Main results

* `FurtherTheory.Webster.braidingBimodule_crossingPerm`: the bimodules agree.
* `FurtherTheory.Webster.isPositiveCrossing_iff`: the functors of positive crossings agree.
* `FurtherTheory.Webster.isNegativeCrossing_iff`: so do those of negative crossings, once those
  of positive crossings are equivalences.
-/

universe u v

open CategoryTheory

namespace FurtherTheory.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  (hD : (D : ℤ) = C.index) {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} {i : Fin (l - 1)}

/-- The bimodule `B_s` of the exchange `s` of two neighbouring red strands is the bimodule of their
crossing with degrees in units of `1 / D`. -/
theorem braidingBimodule_crossingPerm (ν : Multiset I) :
    braidingBimodule C hD Q lam (crossingPerm i) ν =
      FoamCat.Webster.crossingBimodule C D Q lam i ν := by
  have h : (fun z : ℤ => (braidingPiece C Q lam (crossingPerm i) ν (z / D)).toAddSubgroup) =
      fun z => (crossingPiece C D Q lam i ν z).toAddSubgroup :=
    funext fun z => congrArg Submodule.toAddSubgroup (braidingPiece_eq hD Q z)
  unfold braidingBimodule FoamCat.Webster.crossingBimodule
  congr 1

/-- A functor is that of a positive crossing in either sense. -/
theorem isPositiveCrossing_iff {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)} :
    IsPositiveCrossing C hD Q lam i Φ ↔ FoamCat.Webster.IsPositiveCrossing C D Q lam i Φ := by
  simp only [IsPositiveCrossing, FoamCat.Webster.IsPositiveCrossing, braidingBimodule_crossingPerm]

/-- A functor is that of a negative crossing in either sense if the functors of positive crossings
are equivalences. -/
theorem isNegativeCrossing_iff
    (h : ∀ Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹),
      FoamCat.Webster.IsPositiveCrossing C D Q lam i Φ → Φ.IsEquivalence)
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam} :
    IsNegativeCrossing C hD Q lam i Ψ ↔ FoamCat.Webster.IsNegativeCrossing C D Q lam i Ψ := by
  refine exists_congr fun Φ => ?_
  rw [isPositiveCrossing_iff]
  exact ⟨fun ⟨h₁, _, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h Φ h₁, h₂⟩⟩

end FurtherTheory.Webster
