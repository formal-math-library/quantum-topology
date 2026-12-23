/-
The weight of a point of a moduli space of punctured discs.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.Points
import Canon.Lemmas.KnotContact.DualField.SameDisc

/-!
# Weights of points of moduli spaces

A point of a moduli space is a class of discs, and its weight is that of any of them.

* `KnotContact.PuncturedDisc.hasWeight_iff`: the weight in terms of one disc.
-/

open Supplements
open scoped Manifold

namespace KnotContact.PuncturedDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {hN : IsSeifertNormal K N}
  {b : unitConormal K} {path : ∀ c : ReebChord K, CappingPath b c} {D : ConeDisc K J}
  {q₀ : ReebChord K} {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)} {w : Space → Space}

/-- **The weight of a point** is determined by each disc `D` that represents it: the class of the
boundary and the intersection number of `D` with the rays of `w`. -/
theorem hasWeight_iff {x : PuncturedDisc J hN path q₀ q A} (hD : D ∈ discs x)
    (hw : IsDualField K w) {m : Fin 3 → ℤ} : x.HasWeight hw m ↔ A.sum = ![m 0, m 1] ∧
      Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) D.interior (rays w) ∧
      Manifold.intersectionNumber
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (-(lineOrientation.prod lineOrientation)))
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineOrientation.prod spaceOrientation))
        (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (-(spaceOrientation.prod spaceOrientation)))
        D.interior (rays w) = m 2 := by
  refine and_congr_right fun _ => ⟨fun h => h D hD, fun h E hE => ?_⟩
  have hs := (mem_discs_iff hD).1 hE
  exact ⟨hs.transverse_rays hw.1 h.1, (hs.intersectionNumber_rays hw.1 _ _ _).trans h.2⟩

end KnotContact.PuncturedDisc
