/-
The values of cobordisms through regular levels.
-/
import Canon.Bridge.Proofs.KhRTwo.TrackOutside
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Return

/-!
# Cobordisms through regular levels

A cobordism that consists of the levels of a family along a path of regular parameters is an
isotopy, as the path may be drawn back.  So if it rests outside a disc, its value is an equivalence
that keeps what lies outside.

## Main results

* `Lasagna.GlTwo.LevelFamily.exists_isOutsideEquiv_of_isRegular`.
-/

open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open FoamCat (DrawnLink planeProj)
open KhRTwo
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)
open Set

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}

/-- **Cobordisms through regular levels** that rest outside a disc have values that agree on
homology with equivalences that keep what lies outside a larger disc. -/
theorem exists_isOutsideEquiv_of_isRegular (hγ : W.IsTransversal γ) (hreg : ∀ t, W.IsRegular (γ t))
    {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
    (hE : W.IsPathCobordism γ (L := ⟨_, X.link⟩) (M := ⟨_, Y.link⟩) E) {c : ℝ × ℝ} {r₀ r₁ : ℝ}
    (h₀ : 0 ≤ r₀) (h : r₀ < r₁)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    ∃ ψ F F', (mirrorCobordism E).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
        (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      EqOnHomology ℤ F (formalChains ℤ ψ) ∧
      IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) (Canon.roundDisc c r₁)ᶜ
        F F' := by
  have hr := (hE.reverse hγ.1).isotopicB_stack_reverse hγ.reverse fun t => hreg _
  rw [Knot.LinkCobordism.reverse_reverse] at hr
  exact exists_isOutsideEquiv_of_isotopicB (hE.isotopicB_stack_reverse hγ hreg) hr h₀ h hrest

end Lasagna.GlTwo.LevelFamily

end
