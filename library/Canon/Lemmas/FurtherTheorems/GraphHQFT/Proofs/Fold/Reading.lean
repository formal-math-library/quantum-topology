/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Border
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.FlipSum

/-!
# Labels and states on the triangles of a region

Weights of labels and states are functions of the labels on the sides of the triangles and of the
states on the triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.sides`: the labels on the sides.
* `FurtherTheorems.GraphHQFT.Region.middles`: the states on the triangles.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.update_flat`: labels after an exchange of triangles.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.TetraSystem FieldTheoryResults.DeltaSurface
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem tetraSide_sideMiddlePoint (i : Fin 4) (m : Fin 3) : tetraSide i (sideMiddlePoint m) =
    edgeMiddle (i.succAbove (m.succAbove 0)) (i.succAbove (m.succAbove 1)) :=
  (congrArg (tetraSide i) (edgeMiddle_succAbove m).symm).trans (map_edgeMiddle ..)

theorem faceMiddle_injective : Function.Injective faceMiddle := fun m m' e =>
  (faceMiddle_eq_zero_iff m' m).1 (e ▸ (faceMiddle_eq_zero_iff m m).2 rfl)

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

/-- The labels on the sides of the triangles. -/
def sides {A : Type*} (χ : P.around.W → A) (i : P.Index) (m : Fin 3) : A :=
  χ (P.face i (sideMiddlePoint m))

/-- The states on the triangles. -/
def middles {A : Type*} (s : P.around.W → A) (i : P.Index) : A :=
  s (P.face i stdSimplex.barycenter)

theorem isWeight_read {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
    (Ψ : (P.Index → Fin 3 → R.Label) → (P.Index → ℕ) → k) :
    P.IsWeight R fun χ s => Ψ (P.sides χ) (P.middles s) := fun _ _ _ _ hχ hs =>
  congrArg₂ Ψ (funext₂ hχ) (funext hs)

namespace Fold

variable {P} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} (h : P.Fold f)

omit h in
theorem _root_.FurtherTheorems.GraphHQFT.Slant.length_ne_zero {w : Slant} {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ i, w.coord i < 0 → y i ≠ 0) : w.length y ≠ 0 := fun h => by
  obtain ⟨i, hi, h₀⟩ := Slant.height_eq_zero_iff.1
    ((add_eq_zero_iff_of_nonneg Slant.height_nonneg Slant.height_nonneg).1 h).2
  exact hy i (neg_pos.1 hi) h₀

/-- The other triangles do not meet the open segments. -/
theorem face_ne_flat {j : P.Index} (hj : j ∉ range h.index) {y : stdSimplex ℝ (Fin 4)}
    (hy : h.slant.length y ≠ 0) (q : stdSimplex ℝ (Fin 3)) : P.face j q ≠ h.flat y := fun e => by
  obtain ⟨i, q', e', hl⟩ := h.exists_face_eq y
  exact hy (hl.symm.trans (h.length_eq i q' j q hj (e'.trans e.symm)))

/-- New values on the new triangles. -/
theorem update_flat {A : Type*} (χ : P.around.W → A) (z : A) {y y' : stdSimplex ℝ (Fin 4)}
    (hy : h.slant.height y = 0) (hy' : h.slant.height y' = 0) :
    update χ (h.flat y) z (h.flat y') = update (χ ∘ h.flat) y z y' := by
  by_cases e : y' = y
  · rw [e, update_self, update_self]
  · rw [update_of_ne e, update_of_ne fun e' => e (h.eq_of_flat_eq e' (hy'.trans hy.symm))]
    rfl

end Fold

end Region

end FurtherTheorems.GraphHQFT

end
