/-
Decorations of slopes in terms of loops on the torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Lines
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.WordLoop
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Decorations of slopes

A decoration of a slope is the image of the decoration of the first axis under the mapping class,
and the first power sum on the slope `(p, q)` is the line of that slope.

## Main results

* `Homfly.TorusLoop.decorate_eq_map`, `Homfly.TorusLoop.decorate_powerSum_one`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set TorusAlgebra
open scoped Manifold ContDiff

section Ring

variable {R : Type*} [CommRing R] {a z δ : R}

/-- A decoration is the image of a decoration of the first axis. -/
theorem decorate_eq_map (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ x = mappingClassMap a z δ γ (decorate a z δ 1 x) := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (g := (mappingClassMap a z δ γ).comp (decorate a z δ 1)) fun n b hb => ?_) x
  rw [LinearMap.comp_apply, decorate, decorate, FramedSkein.map_mk, FramedSkein.map_mk,
    map_thickMatrix_mk]
  congr 1
  funext i p
  show TorusPlacement.slopeEmbedding γ (b i p) =
    TorusPlacement.thickMatrix γ (TorusPlacement.slopeEmbedding 1 (b i p))
  simp [TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix]

/-- A loop at one height gives one element whatever the height. -/
theorem element_line_height {p : ℕ} [NeZero p] (q : ℤ) (c c' : ℝ) :
    element a z δ (isLoop_line p q c) = element a z δ (isLoop_line p q c') :=
  element_congr (loopClass_eq_of_homotopic (Homotopic.of_heights (σ := 0) (isLoop_line p q c)
    (isLoop_line p q c') fun _ _ _ _ _ _ hlt => absurd hlt (lt_irrefl c)) _ _)

/-- The closed braid of one strand is the first axis. -/
theorem decorate_closure_one :
    decorate a z δ 1 (FramedAnnulus.closure a z δ (FramedAnnulus.crossingWord 1 0)) =
      element a z δ (isLoop_line 1 0 0) := by
  rw [element_word]
  have hπ : strandPerm (FramedAnnulus.crossingWord 1 0) = linePerm 1 0 := Subsingleton.elim _ _
  refine element_congr ?_
  obtain ⟨H, hH⟩ : ∃ H : IsLoop (linePerm 1 0) (wordY (FramedAnnulus.crossingWord 1 0))
      (wordH (FramedAnnulus.crossingWord 1 0)),
      loopClass (isLoop_word (FramedAnnulus.crossingWord 1 0)) = loopClass H :=
    ⟨hπ ▸ isLoop_word _, (loopClass_relabel _ (Equiv.refl _) _ (fun _ _ => rfl) fun _ _ =>
        rfl).symm⟩
  rw [hH]
  refine loopClass_eq_of_homotopic (Homotopic.of_pattern H (isLoop_line 1 0 0).contDiff_y
    (fun _ => contDiff_const) (fun c θ => ?_) (fun _ _ => rfl)
    fun θ c c' h => absurd (Subsingleton.elim c c') h) _ _
  rw [wordY_add_two_pi, Subsingleton.elim (strandPerm (FramedAnnulus.crossingWord 1 0) c) c,
    Subsingleton.elim (linePerm 1 0 c) c]
  simp [lineY]

end Ring

variable {K : Type*} [Field K] {v s : Kˣ}

/-- **The first power sum of a slope** is the line of that slope. -/
theorem decorate_powerSum_one {p : ℕ} [NeZero p] {q : ℤ}
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hp : γ 0 0 = p) (hq : γ 1 0 = q) (c : ℝ) :
    decorate _ _ _ γ (FramedAnnulus.powerSum v s 1) =
      element (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
        (isLoop_line p q c) := by
  rw [FramedAnnulus.powerSum, Finset.sum_range_one, Nat.cast_one, QuantumGroup.qInt_one, inv_one,
    one_smul, decorate_eq_map, decorate_closure_one, mappingClassMap_element_axis γ hp hq,
    element_line_height]

end Homfly.TorusLoop
