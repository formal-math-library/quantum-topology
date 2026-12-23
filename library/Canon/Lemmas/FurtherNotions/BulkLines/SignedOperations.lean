import Canon.DefectTQFT.Gray.Evaluation
import Canon.Lemmas.FurtherNotions.BulkLines.SignedTheory
import Canon.Lemmas.FurtherNotions.BulkLines.SpherePoints

/-!
# A theory that is not braided gives no Gray category

Let two lines `x` and `y` lie alone in a bulk. For the constant theory with the sign of `x` and `y`
the exchange law fails: ending the line `x` before the line `y` begins or after it gives values of
opposite sign.

## Main results

* `FurtherNotions.BulkLines.hcomp₃_eq_comp₃`: the exchange law of operations that are those of a Gray
  category.
* `FurtherNotions.BulkLines.not_isLinearGrayCategory_signedTheory`: the operations of the theory with
  signs are not those of a linear Gray category.
-/

noncomputable section

universe v u

open CategoryTheory DefectTQFT Bicategory

namespace FurtherNotions.BulkLines

/-- The exchange law for operations that are those of a Gray category. -/
theorem hcomp₃_eq_comp₃ {k : Type*} [Field k] {O : GrayOperations k False} (r : O.Realisation)
    {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h} (φ : O.Hom₃ X X')
    (ψ : O.Hom₃ Y Y') :
    O.hcomp₃ φ ψ = O.comp₃ (O.hcomp₃ (O.id₃ X) ψ) (O.hcomp₃ φ (O.id₃ Y')) := by
  have h₁ : r.e₃ (O.hcomp₃ (O.id₃ X) ψ) ≍ r.e₂ X ◁ r.e₃ ψ :=
    (r.map_hcomp₃ _ _).trans (heq_of_eq (by rw [r.map_id₃, id_whiskerRight, Category.id_comp]))
  have h₂ : r.e₃ (O.hcomp₃ φ (O.id₃ Y')) ≍ r.e₃ φ ▷ r.e₂ Y' :=
    (r.map_hcomp₃ _ _).trans (heq_of_eq (by rw [r.map_id₃, whiskerLeft_id, Category.comp_id]))
  refine r.e₃.injective (eq_of_heq ((r.map_hcomp₃ φ ψ).trans ?_))
  rw [← whisker_exchange, r.map_comp₃]
  exact (heq_comp (r.map_comp₂ _ _) (r.map_comp₂ _ _) (r.map_comp₂ _ _) h₁ h₂).symm

variable {D : DefectTQFT.DefectData.{u} 3} [IsEmpty (D.Label 0)] {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {k : Type v} [Field k] {x y : D.Label 1} (P : Presentation glyph)

/-- The sphere of a diagram and itself has an even number of points on each line. -/
theorem lineSign_sphere_self_left {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (X : StepSequence G f g) (N : DefectObj D) : lineSign x y (P.sphere X X) N = 1 := by
  rw [← lineSign_congr_left x y (P.idBall X).toHom, lineSign_empty_left]

theorem lineSign_sphere_self_right {a b : A.data.D3} {f g : SurfaceWord A.data a b}
    (X : StepSequence G f g) (N : DefectObj D) : lineSign x y N (P.sphere X X) = 1 := by
  rw [← lineSign_congr_right x y N (P.idBall X).toHom, lineSign_empty_right]

/-- When a line `x` and a line `y` lie alone in a bulk, the operations of the theory with their sign
are not those of a linear Gray category. -/
theorem not_isLinearGrayCategory_signedTheory (hxy : x ≠ y) (hk : (2 : k) ≠ 0) {a : A.data.D3}
    {l m : G (SurfaceWord.id a) (SurfaceWord.id a)} (hl : (glyph l).stratum = ⟨1, x⟩)
    (hm : (glyph m).stratum = ⟨1, y⟩) :
    ¬ (P.cellOperations (signedTheory k x y)).IsLinearGrayCategory := by
  rintro ⟨r⟩
  set X := StepSequence.ofList [l]
  set Y := StepSequence.ofList [m]
  let N : StepSequence G (SurfaceWord.id a) (SurfaceWord.id a) := .nil
  have key : (lineSign x y (P.sphere X N) (P.sphere N Y) • (1 * 1) : k) =
      lineSign x y (P.sphere (X.comp N) (X.comp Y)) (P.sphere (X.comp Y) (N.comp Y)) •
        (lineSign x y (P.sphere X X) (P.sphere N Y) • (1 * 1) *
          lineSign x y (P.sphere X N) (P.sphere Y Y) • (1 * 1)) :=
    hcomp₃_eq_comp₃ r (X := X) (X' := N) (Y := N) (Y' := Y) (1 : k) (1 : k)
  have h : lineSign x y (P.sphere (X.comp N) (X.comp Y)) (P.sphere (X.comp Y) (N.comp Y)) =
      lineSign x y (P.sphere N Y) (P.sphere X N) := by
    rw [← lineSign_congr_left x y (P.hcomp X X N Y).toHom, lineSign_tensor_left,
      lineSign_sphere_self_left, one_mul, ← lineSign_congr_right x y _ (P.hcomp X N Y Y).toHom,
      lineSign_tensor_right, lineSign_sphere_self_right, mul_one]
  have hneg : lineSign x y (P.sphere X N) (P.sphere N Y) = -1 := by
    rw [lineSign, pointCount_sphere_nil, pointCount_nil_sphere, if_pos hl, if_pos hm]
    rfl
  have hpos : lineSign x y (P.sphere N Y) (P.sphere X N) = 1 := by
    rw [lineSign, pointCount_nil_sphere, if_neg, zero_mul, pow_zero]
    rw [hm]
    simpa using hxy.symm
  rw [h, hpos, hneg, lineSign_sphere_self_left, lineSign_sphere_self_right] at key
  simp only [mul_one, one_smul, Units.neg_smul] at key
  exact hk (by linear_combination -key)

end FurtherNotions.BulkLines

end
