/-
The half-braiding of the coend of graded vector spaces.
-/
import Canon.Lemmas.Links3.Category.DualCoendCentre
import Canon.Lemmas.Links3.Category.VecGCoendCoordinate

/-!
# The half-braiding of the coend of graded vector spaces

* `Published3.slide_comp_coendCoord_eq_zero`: the one-dimensional object of degree `x` carries the
  basis vector of the coend that belongs to `b` to a multiple of the one that belongs to `x b`.
* `Published3.comp_repHalfBraiding_one_comp_coendCoord_ne_zero`: the half-braiding of the trivial
  representation on the same object fixes the basis vectors, up to scalars.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

universe u

variable {k : Type u} [CommRing k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  [Fintype G] [DecidableEq G]

/-- The one-dimensional object of degree `x` carries the basis vector of the coend that belongs to
`b` to a multiple of the one that belongs to `x b`. -/
theorem slide_comp_coendCoord_eq_zero {x b g : G} (hg : x * b ≠ g) :
    dualCoendSlide coendι (single k ω x) (single k ω b) ≫ coendCoord g ▷ _ = 0 := by
  have h : coendι (single k ω x ⊗ single k ω b) ≫ coendCoord g = 0 :=
    coendι_comp_coendCoord_eq_zero fun _ => hg
  dsimp only [dualCoendSlide]
  simp only [Category.assoc, ← comp_whiskerRight, h]
  simp

/-- The half-braiding of the trivial representation fixes the basis vectors, up to scalars. -/
theorem comp_repHalfBraiding_one_comp_coendCoord_ne_zero [Nontrivial k] (x b : G) :
    single k ω x ◁ coendι (single k ω b) ≫
      ((repHalfBraiding (1 : G →* Matrix G G k)).β (single k ω x)).inv ≫ coendCoord b ▷ _ ≠ 0 := by
  intro h
  have h0 : ∀ c d : G, mat ((repHalfBraiding (1 : G →* Matrix G G k)).β (single k ω x)).inv
      (PUnit.unit, c) (d, PUnit.unit) = (lineNorm ω x : k) * if c = d then 1 else 0 := fun c d => by
    change (if PUnit.unit.{1} = PUnit.unit then (lineNorm ω x : k) * (1 : Matrix G G k) c d else 0) = _
    rw [if_pos rfl, Matrix.one_apply]
  have h0' : ∀ d : G, mat (coendCoord b ▷ single k ω x) (d, PUnit.unit) (PUnit.unit, PUnit.unit) =
      if d = b then 1 else 0 := fun d => by
    refine (mat_whiskerRight_apply (coendCoord b) (single k ω x) d PUnit.unit PUnit.unit
      PUnit.unit).trans ?_
    rw [if_pos rfl, mul_one, mat_coendCoord]
  have h1 : ∀ c : G, mat (((repHalfBraiding (1 : G →* Matrix G G k)).β (single k ω x)).inv ≫
      coendCoord b ▷ single k ω x) (PUnit.unit, c) (PUnit.unit, PUnit.unit) =
        (lineNorm ω x : k) * if c = b then 1 else 0 := fun c => by
    refine (mat_comp_tensor_apply (coendObj k ω) (single k ω x) _ _ _ _).trans ?_
    change ∑ d : G, ∑ u : PUnit, _ * _ = _
    simp_rw [Fintype.sum_unique]
    refine (Finset.sum_congr rfl fun d _ => congrArg₂ (· * ·) (h0 c d) (h0' d)).trans ?_
    simp
  have h2' : ∀ c : G, mat (single k ω x ◁ coendι (single k ω b))
      (PUnit.unit, (PUnit.unit, PUnit.unit)) (PUnit.unit, c) = if b = c then 1 else 0 := fun c => by
    refine (mat_whiskerLeft_apply (single k ω x) (coendι (single k ω b)) PUnit.unit PUnit.unit
      (PUnit.unit, PUnit.unit) c).trans ?_
    rw [if_pos rfl, one_mul]
    refine (mat_coendι (single k ω b) (PUnit.unit, PUnit.unit) c).trans ?_
    exact if_congr (and_iff_right rfl) rfl rfl
  have h2 : mat (single k ω x ◁ coendι (single k ω b) ≫
      ((repHalfBraiding (1 : G →* Matrix G G k)).β (single k ω x)).inv ≫ coendCoord b ▷ _)
        (PUnit.unit, (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit) = (lineNorm ω x : k) := by
    refine (mat_comp_tensor_apply (single k ω x) (coendObj k ω) _ _ _ _).trans ?_
    change ∑ u : PUnit, ∑ c : G, _ * _ = _
    rw [Fintype.sum_unique]
    refine (Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (h2' c) (h1 c)).trans ?_
    simp
  rw [h] at h2
  exact (lineNorm ω x).ne_zero h2.symm

end Published3

end
