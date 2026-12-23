/-
Points of the triangles of an ideal triangulation given on the closed surface.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Points of the triangles of an ideal triangulation

Which points of the closed triangles of an ideal triangulation have the same image in the surface.

* `exists_faceMap_eq`: every point of the surface lies in a triangle.
* `isOpen_iff`: a subset of the surface is open when its trace on every triangle is.
* `trichotomy`: a point of a triangle is an interior point, an interior point of a side, or a
  corner.
* `faceMap_eq_iff`, `eq_of_faceMap_eq`: off the corners only glued points have the same image, and
  an interior point of a triangle is the image of no other point.
-/

open Surface Set

namespace Published2.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S P F E}

/-- Every point of the surface lies in a triangle. -/
theorem exists_faceMap_eq (T : PuncturedIdealTriangulation S P F E) (s : S) :
    ∃ f x, T.faceMap f x = s := by
  obtain ⟨f, x, h⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm s)
  exact ⟨f, x, by rw [PuncturedIdealTriangulation.faceMap, h, T.toHomeomorph.apply_symm_apply]⟩

/-- A subset of the surface is open exactly when its trace on every triangle is open. -/
theorem isOpen_iff (T : PuncturedIdealTriangulation S P F E) {s : Set S} :
    IsOpen s ↔ ∀ f, IsOpen (T.faceMap f ⁻¹' s) := by
  rw [← T.toHomeomorph.isOpen_preimage, ← ClosedRealization.isQuotientMap_mk.isOpen_preimage,
    isOpen_sigma_iff]
  rfl

/-- Two points of the triangles off the corners have the same image in the surface exactly when
they are the same point of the same triangle or are glued. -/
theorem faceMap_eq_iff {f g : F} {x y : stdSimplex ℝ (Fin 3)} (hx : ¬ ∃ i, x i = 1) :
    T.faceMap f x = T.faceMap g y ↔ (f = g ∧ x = y) ∨ ClosedSideGlued T.side ⟨f, x⟩ ⟨g, y⟩ := by
  constructor
  · intro h
    have hy : ¬ ∃ i, y i = 1 := fun hy => hx
      ((T.faceMap_mem_iff f x).1 (h ▸ (T.faceMap_mem_iff g y).2 hy))
    rcases (T.toIdealTriangulation.faceMap_eq_faceMap_iff (x := ofSimplex x hx)
      (x' := ofSimplex y hy)).1 (Subtype.ext h) with ⟨hf, hxy⟩ | h'
    · exact Or.inl ⟨hf, congrArg toSimplex hxy⟩
    · exact Or.inr h'
  · rintro (⟨rfl, rfl⟩ | h)
    · rfl
    · exact congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued h)

/-- A point with positive coordinates is no corner. -/
theorem not_exists_eq_one {x : stdSimplex ℝ (Fin 3)} (hx : ∀ i, 0 < x i) : ¬ ∃ i, x i = 1 := by
  rintro ⟨i, hi⟩
  rw [eq_triangleCorner hi] at hx
  have := hx (i + 1)
  rw [triangleCorner_apply, if_neg (by fin_cases i <;> decide)] at this
  exact lt_irrefl _ this

/-- A point in the interior of a triangle is the image of no other point of the triangles. -/
theorem eq_of_faceMap_eq {f g : F} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ i, 0 < x i)
    (h : T.faceMap f x = T.faceMap g y) : f = g ∧ x = y := by
  rcases (faceMap_eq_iff (not_exists_eq_one hx)).1 h with h | ⟨k, -, -, -, h0, -⟩
  · exact h
  · exact absurd h0 (hx (k + 2)).ne'

/-- A point in the interior of a side is no corner. -/
theorem not_exists_eq_one_of_side {x : stdSimplex ℝ (Fin 3)} {k : Fin 3}
    (hx : ∀ i, x i = 0 ↔ i = k + 2) : ¬ ∃ i, x i = 1 := by
  rintro ⟨i, hi⟩
  have h : ∀ j, j ≠ i → j = k + 2 := fun j hj => (hx j).1 (by
    rw [eq_triangleCorner hi, triangleCorner_apply, if_neg hj])
  have h1 := h (i + 1) (by fin_cases i <;> decide)
  have h2 := h (i + 2) (by fin_cases i <;> decide)
  exact absurd (h1.trans h2.symm) (by fin_cases i <;> decide)

/-- A point of a triangle lies in the interior of the triangle, in the interior of a side, or is a
corner. -/
theorem trichotomy (x : stdSimplex ℝ (Fin 3)) :
    (∀ i, 0 < x i) ∨ (∃ k : Fin 3, ∀ i, x i = 0 ↔ i = k + 2) ∨ ∃ i, x i = 1 := by
  by_cases hc : ∃ i, x i = 1
  · exact Or.inr (Or.inr hc)
  by_cases hp : ∀ i, 0 < x i
  · exact Or.inl hp
  refine Or.inr (Or.inl ?_)
  push Not at hp
  obtain ⟨j, hj⟩ := hp
  have hj0 : x j = 0 := le_antisymm hj (x.2.1 j)
  refine ⟨j + 1, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · by_contra hne
    have hij : i ≠ j := fun h => hne (by rw [h]; fin_cases j <;> rfl)
    have third : ∀ i j : Fin 3, i ≠ j → ∃ l, ∀ m, m ≠ l → m = i ∨ m = j := by decide
    obtain ⟨l, hl⟩ := third i j hij
    refine hc ⟨l, ?_⟩
    rw [← x.2.2]
    exact (Fintype.sum_eq_single l fun m hm => by rcases hl m hm with rfl | rfl <;> assumption).symm
  · rintro rfl
    rw [show j + 1 + 2 = j by fin_cases j <;> rfl]
    exact hj0

end Published2.IdealTriangulation
