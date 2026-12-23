/-
The composites of lifted tetrahedra at labels of a fusion theory.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LiftTrace
import Canon.Lemmas.LatticeConjectures.CraneYetter.PositionOne
import Canon.Lemmas.LatticeConjectures.CraneYetter.PositionThree
import Canon.Lemmas.LatticeConjectures.CraneYetter.PositionTwo
import Canon.Lemmas.LatticeConjectures.CraneYetter.PositionZero
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel
import Canon.Lemmas.LatticeConjectures.Modular.Ring

/-!
# The composites of lifted tetrahedra are the local models

At labels of a fusion theory the composite of the five coupons of a lifted tetrahedron has the
quantum trace of the model of `StageModel`; for the third and the last vertex up to the spin of
the middle strand.

## Main results

* `LatticeConjectures.qtrace_lift₀_eq_modelTrace₀` and the same for the other positions.
-/

open CategoryTheory MonoidalCategory FusionTheory LatticeConjectures.Modular

universe u

namespace LatticeConjectures

open LocalModel

attribute [local instance] labelPairing labelPairingReverse

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {x y z a₃ a₁ a₂ a₀ c₃ c₁ c₂ c₀ : M}
  (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)

/-- The spin of `y` as an automorphism of a simple object. -/
private noncomputable def spinIso (y c : M) : simpleObj T c ≅ simpleObj T c where
  hom := T.topologicalSpin B y • 𝟙 _
  inv := star (T.topologicalSpin B y) • 𝟙 _
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm,
      B.star_topologicalSpin_mul, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      B.star_topologicalSpin_mul, one_smul]

/-- **The composite at the lift of the first vertex is the first model.** -/
theorem qtrace_lift₀_eq_modelTrace₀
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (h : simpleObj T c₂ ⊗ simpleObj T a₀ ⟶ simpleObj T c₃ ⊗ simpleObj T c₁) :
    letI := B.braidedCategory
    qtrace (networkComposite (bendFirst f₃ : simpleObj T x ⊗ simpleObj T c₃ ⟶ _) (bendFirst f₁) u
        (bendFirstBack g₂) h) = modelTrace₀ B x y z u f₃ f₁ g₂ h := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [qtrace_lift₀, leftPartialTrace_lift₀]
  simp only [Category.assoc]
  rfl

/-- **The composite at the lift of the second vertex is the second model.** -/
theorem qtrace_lift₁_eq_modelTrace₁
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a₃)
    (g₂ : (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T c₂ ⊗ simpleObj T c₀ ⟶ simpleObj T c₃ ⊗ simpleObj T a₁) :
    letI := B.braidedCategory
    qtrace (networkMirrorComposite u (bendMiddle g₂) (bendFirstBack g₀) h
        (bendMiddleBack f₃ : simpleObj T c₃ ⊗ simpleObj T y ⟶ _)) =
      modelTrace₁ B x y z u f₃ g₂ g₀ h := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [qtrace_lift₁, rightPartialTrace_lift₁ (spinIso B y (T.dual y))]
  · simp only [modelTrace₁, spinIso, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
      Linear.comp_smul, Linear.smul_comp, Category.id_comp, qtrace_smul, Category.assoc,
      inv_eq_of_mul_eq_one_left (B.star_topologicalSpin_mul y)]
  · refine (braiding_comp_adjointHom_labelCoevaluation B y).trans ?_
    simp only [spinIso, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp]
    rfl

/-- **The composite at the lift of the third vertex**: the model times the spin of the middle
strand. -/
theorem qtrace_lift₂_eq_modelTrace₂
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₁)
    (g₀ : (simpleObj T y ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T a₂ ⊗ simpleObj T c₀ ⟶ simpleObj T c₃ ⊗ simpleObj T c₁) :
    letI := B.braidedCategory
    qtrace (networkComposite (bendLast f₃) u (bendMiddle g₀) h
        (bendMiddleBack f₁ : simpleObj T c₁ ⊗ simpleObj T z ⟶ _)) =
      T.topologicalSpin B y * modelTrace₂ B x y z u f₃ f₁ g₀ h := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [qtrace_lift₂, rightPartialTrace_lift₂, modelTrace₂,
    inv_eq_of_mul_eq_one_left (B.star_topologicalSpin_mul y), ← mul_assoc,
    mul_comm (T.topologicalSpin B y), B.star_topologicalSpin_mul, one_mul]
  simp only [Category.assoc]

/-- **The composite at the lift of the last vertex**: the model times the inverse spin of the
middle strand. -/
theorem qtrace_lift₃_eq_modelTrace₃
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T c₂ ⊗ simpleObj T c₀ ⟶ simpleObj T a₃ ⊗ simpleObj T c₁) :
    letI := B.braidedCategory
    qtrace (networkMirrorComposite
        (bendLast f₁ : simpleObj T c₁ ⊗ simpleObj T x ⟶ _) u
        (bendLastBack g₀) (bendLastBack g₂) h) =
      (T.topologicalSpin B y)⁻¹ * modelTrace₃ B x y z u f₁ g₂ g₀ h := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [qtrace_lift₃, rightPartialTrace_lift₃ (spinIso B y y)]
  · rw [inv_eq_of_mul_eq_one_left (B.star_topologicalSpin_mul y), modelTrace₃, ← qtrace_smul]
    simp only [spinIso, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, tensorHom_def, Category.assoc]
  · refine (adjointHom_labelEvaluation_comp_braiding B y).trans ?_
    simp only [spinIso, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
      Category.comp_id]
    rfl

end LatticeConjectures
