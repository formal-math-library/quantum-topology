import Canon.Lemmas.FurtherTheory.DefectColours.Holes

/-!
# The picture of a ball at a line of a sphere in one of its holes

A sphere that fills a hole of a ball has its lines where the picture of the ball shows lines. Here
the sphere is any object with a picture on the boundary of the cube, so the statement also serves
diagrams with folds.

## Main results

* `FurtherTheory.DefectColours.low_holePlace_first`, `low_holePlace_second`: for the two holes.
* `FurtherTheory.DefectColours.exists_low_outerPlace`: for the outer boundary.
* `FurtherTheory.DefectColours.drawing_single`: where a diagram of one step has its line.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.ColourModel

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {S T N : DefectObj D} {B : Set (Fin 3 → ℝ)}
  {μ ν : (Fin 3 → ℝ) → Mark D.Label} {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {o q : Fin 3 → ℝ}

/-- Where the picture of the first sphere has a line, the picture of the ball has one at the
corresponding point around the first hole. -/
theorem low_holePlace_first {V : DefectBordism (S.tensor T) N} (φ : V.complex.PictureIso B μ n)
    (ψ : S.complex.PictureIso cubeBoundary ν n')
    (h : φ.FillsHole ψ (fun v => V.inMap (firstSummand v)) o) (hq : q ∈ cubeBoundary)
    (hν : ((ν q).stratum.1 : ℕ) ≤ 1) : ((μ (holePlace o q)).stratum.1 : ℕ) ≤ 1 := by
  have hm : ∀ v, IsLow S.complex {v} → IsLow V.complex {V.inMap (firstSummand v)} := fun v hv => by
    have hl : IsLow (S.tensor T).complex {firstSummand v} :=
      image_singleton (fun x => 2 * x) v ▸
        (hv.map (injOn_two_mul _)).of_sub (Sub.union_left _ _)
    rw [← image_singleton]
    exact (isLow_congr (V.label_in _ hl.mem_faces)).2 hl
  have hx := ψ.toHomeomorph.apply_symm_apply ⟨q, hq⟩
  have hr := h (ψ.toHomeomorph.symm ⟨q, hq⟩)
  rw [hx] at hr
  exact low_of_sitsAt φ hm ((isLow_iff ψ _).2 (by rw [hx]; exact ⟨hq, hν⟩)) hr

/-- So it has around the second hole for the second sphere. -/
theorem low_holePlace_second {V : DefectBordism (T.tensor S) N} (φ : V.complex.PictureIso B μ n)
    (ψ : S.complex.PictureIso cubeBoundary ν n')
    (h : φ.FillsHole ψ (fun v => V.inMap (secondSummand v)) o) (hq : q ∈ cubeBoundary)
    (hν : ((ν q).stratum.1 : ℕ) ≤ 1) : ((μ (holePlace o q)).stratum.1 : ℕ) ≤ 1 := by
  have hm : ∀ v, IsLow S.complex {v} → IsLow V.complex {V.inMap (secondSummand v)} := fun v hv => by
    have hl : IsLow (T.tensor S).complex {secondSummand v} :=
      image_singleton (fun x => 2 * x + 1) v ▸
        (hv.map (injOn_two_mul_add_one _)).of_sub
          (Sub.union_right_of_disjoint (disjoint_map_two _ _))
    rw [← image_singleton]
    exact (isLow_congr (V.label_in _ hl.mem_faces)).2 hl
  have hx := ψ.toHomeomorph.apply_symm_apply ⟨q, hq⟩
  have hr := h (ψ.toHomeomorph.symm ⟨q, hq⟩)
  rw [hx] at hr
  exact low_of_sitsAt φ hm ((isLow_iff ψ _).2 (by rw [hx]; exact ⟨hq, hν⟩)) hr

/-- Where the picture of the outer sphere has a line, the picture of the ball has one somewhere. -/
theorem exists_low_outerPlace {M : DefectObj D} {V : DefectBordism M N} {size : Fin 3 → ℝ}
    (φ : V.complex.PictureIso B μ n) (ψ : N.complex.PictureIso cubeBoundary ν n')
    (h : φ.IsOuterBoundary ψ V.outMap size) (hq : q ∈ cubeBoundary)
    (hν : ((ν q).stratum.1 : ℕ) ≤ 1) : ∃ r, ((μ r).stratum.1 : ℕ) ≤ 1 := by
  obtain ⟨r, hr, -⟩ := h.exists_sitsAt (ψ.toHomeomorph.symm ⟨q, hq⟩)
  refine ⟨r, low_of_sitsAt φ (fun v hv => ?_) ((isLow_iff ψ _).2 ?_) hr⟩
  · rw [← image_singleton]
    exact (isLow_congr (V.label_out _ hv.mem_faces)).2 hv
  · rw [ψ.toHomeomorph.apply_symm_apply]
    exact ⟨hq, hν⟩

/-- Halfway a diagram of one step shows its generator, at the place of the step. -/
theorem drawing_single {A : AdjacencyReading D} {a b : A.data.D3}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (glyph : Glyph A G) {f g : SurfaceWord A.data a b} (s : Step G f g) :
    (StepSequence.single s).drawing glyph
      (slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length) (1 / 2) =
      glyph s.gen := by
  have h : ¬ ((1 : ℝ) - 1 / 2) * 1 ≤ 0 := by norm_num
  simp only [StepSequence.drawing, StepSequence.single, StepSequence.gens, List.nil_append,
    List.length_singleton, Nat.cast_one, StepSequence.drawingAt, List.length_nil, Nat.cast_zero]
  rw [if_neg h]
  simp only [Step.drawing]
  rw [if_pos ⟨by norm_num, trivial⟩]

end FurtherTheory.DefectColours
