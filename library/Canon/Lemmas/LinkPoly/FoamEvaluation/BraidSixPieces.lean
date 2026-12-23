/-
The six-valent maps are realised on the frames of resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixExists
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorBraid

/-!
# The six-valent pieces

Below any letters the six-valent maps are realised between the resolutions at the two ends of a
six-valent frame by the matrix of its foam.

* `GlFoam.BraidDrawing.hasRealisation_sixBraid`, `GlFoam.BraidDrawing.hasRealisation_sixBraidBack`.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

attribute [local instance 2000] OreLocalization.instAlgebra

namespace BraidSix

/-- The letters of the two ends. -/
theorem map_labelled (a : ℕ) : (labelled false).map (fun x => a + x.1) = [a, a + 1, a] ∧
    (labelled true).map (fun x => a + x.1) = [a + 1, a, a + 1] := by
  rw [show labelled false = [(0, 0), (1, 1), (0, 2)] by decide,
    show labelled true = [(1, 1), (0, 2), (1, 3)] by decide]
  simp

end BraidSix

namespace BraidDrawing

open Vinyl

variable {m N : ℕ}

/-- **The six-valent piece.** -/
theorem hasRealisation_sixBraid {a : ℕ} (h : a + 1 + 1 < m) (v : List ℕ)
    {v₁ v₂ : List ℕ} {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv₃ v h (by omega) h).symm.toLinearMap.comp
        ((braidMap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson m v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a) (b := a + 1) v (by omega) h (by omega)).toLinearMap)) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  refine hasRealisation_braid h v hg fun u hu => ?_
  subst hu
  obtain ⟨w, c, r, r', hF, hbefore, hw, hw'⟩ := exists_sixFrame false h
    (u := u) (v := v) (fun x hx => hv₁ x (List.mem_append_left _ hx))
    fun x hx => hv₁ x (by simp [hx])
  obtain ⟨r'', hg', W, hW⟩ := hF.exists_sixFoam
  rw [(BraidSix.map_labelled a).1] at hw
  rw [show (!false) = true from rfl, (BraidSix.map_labelled a).2] at hw'
  refine ⟨w, w, r, r', SlabFoam.colourMatrix N W, hw, hw', hF.isMatrixOfDegree_sixFoam hW,
    fun x y => ?_⟩
  have := hF.entries_braid hW h x y
  rwa [hbefore] at this

/-- **The six-valent piece back.** -/
theorem hasRealisation_sixBraidBack {a : ℕ} (h : a + 1 + 1 < m) (v : List ℕ)
    {v₁ v₂ : List ℕ} {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv₃ v (by omega) h (by omega)).symm.toLinearMap.comp
        ((braidMapBack ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson m v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a + 1) (b := a) v h (by omega) h).toLinearMap)) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  refine hasRealisation_braidBack h v hg fun u hu => ?_
  subst hu
  obtain ⟨w, c, r, r', hF, hbefore, hw, hw'⟩ := exists_sixFrame true h
    (u := u) (v := v) (fun x hx => hv₁ x (List.mem_append_left _ hx))
    fun x hx => hv₁ x (by simp [hx])
  obtain ⟨r'', hg', W, hW⟩ := hF.exists_sixFoam
  rw [(BraidSix.map_labelled a).2] at hw
  rw [show (!true) = false from rfl, (BraidSix.map_labelled a).1] at hw'
  refine ⟨w, w, r, r', SlabFoam.colourMatrix N W, hw, hw', hF.isMatrixOfDegree_sixFoam hW,
    fun x y => ?_⟩
  have := hF.entries_braidBack hW h x y
  rwa [hbefore] at this

end BraidDrawing

end GlFoam
