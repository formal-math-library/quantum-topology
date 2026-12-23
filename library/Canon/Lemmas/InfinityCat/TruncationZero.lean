import Canon.Lemmas.InfinityCat.HeartSimple
import Canon.Lemmas.SatakeTheory.MainEquivalence.StableEquivalence

/-!
# Objects with a zero connective part

A t-structure gives a triangle on every object `x`, from its connective part `N` to an object `w`
whose suspension is coconnective.  There are only zero maps from the suspension of `N` to `w`, so if
`N` has only one map to `x`, it is zero.

## Main results

* `AdditionalLemmas.isZeroVertex_corner_of_subsingleton`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory SatakeTheory

noncomputable section

namespace AdditionalLemmas

/-- In the triangle of a t-structure on an object the connective part is zero if it has only one map
to the object. -/
theorem isZeroVertex_corner_of_subsingleton {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}
    (hT : IsTStructure C P Q) {F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌}
    (hF : IsCoexactTriangle C F) (hP : squareCorner C F 0 0 ∈ P) {y : C _⦋0⦌} (hy : y ∈ Q)
    (hs : InfinityCat.IsSuspension C (squareCorner C F 1 1) y)
    (h : Subsingleton (hoObj (squareCorner C F 0 0) ⟶ hoObj (squareCorner C F 1 0))) :
    IsZeroVertex C (squareCorner C F 0 0) := by
  have hC := hT.isStableCategory
  have := hC.quasicategory
  obtain ⟨T, hD, e₁, e₂, e₃⟩ := StableHomotopy.exists_distTriang (hC := hC) (homOfVertex F) hF.1
    ((isPullbackSquare_iff_isPushoutSquare hC _ hF.1).2 hF.2)
  obtain ⟨s, hs'⟩ := exists_isSuspension hC (squareCorner C F 0 0)
  obtain ⟨i⟩ := nonempty_stableObj_iso hC hs'
  have h₁ : Subsingleton (stableObj hC s ⟶ stableObj hC (squareCorner C F 1 1)) :=
    hT.hom_subsingleton (hT.connective_suspension hs' hP) hy hs
  have hf : Subsingleton (T.obj₁ ⟶ T.obj₂) := by
    rw [e₁, e₂]
    exact h
  have hg : Subsingleton (T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃) := by
    rw [e₁, e₃]
    exact ⟨fun f g => (cancel_epi i.inv).1 (h₁.elim _ _)⟩
  obtain ⟨g, hg'⟩ := Pretriangulated.Triangle.coyoneda_exact₁ T hD (𝟙 _)
    (by rw [hf.elim T.mor₁ 0, Functor.map_zero, Limits.comp_zero])
  have h₀ : Limits.IsZero (T.obj₁⟦(1 : ℤ)⟧) :=
    (Limits.IsZero.iff_id_eq_zero _).2 (by rw [hg', hg.elim g 0, Limits.zero_comp])
  have h₀' := ((shiftFunctor _ (-1 : ℤ)).map_isZero h₀).of_iso
    ((shiftFunctorCompIsoId (StableHomotopy hC) (1 : ℤ) (-1) (by omega)).app T.obj₁).symm
  rw [e₁] at h₀'
  exact (FurtherTheory.isZeroVertex_iff_isZero hC).2 h₀'

end AdditionalLemmas
