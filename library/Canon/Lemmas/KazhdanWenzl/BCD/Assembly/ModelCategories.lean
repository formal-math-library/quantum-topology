/-
Labelled categories with generated nondegenerate towers: the models of the parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Realisable
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Layers
import Canon.Lemmas.KazhdanWenzl.BCD.TowerGenerated

/-!
# Models of a parameter on a label set

* `TubaWenzl.HasModel S P`: a category labelled by `S`, with a nondegenerate power tower with the
  parameters `P` on its one-box object that is reached by its generators, and with the eigenvalues
  `q`, `-q⁻¹`, `r⁻¹`.
* `TubaWenzl.hasModel_of_tower`: a category with such a tower is one if there is a walk rule with
  the parameters `P` on the diagrams of `S`.
* `TubaWenzl.HasModel.hasReference`: a model is a reference category.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

namespace TubaWenzl

universe w' w v u

/-- Some category in the universes `v`, `u` has its simple objects labelled by `S`, a
nondegenerate generated power tower with the parameters `P` on the one-box object, and the
eigenvalues of `P` at the diagrams of two boxes and at the empty diagram. -/
def HasModel (S : Set YoungDiagram) (P : Param ℂ) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
    (_ : BraidedCategory C) (_ : IsSemisimple C) (_ : IsTensor ℂ C) (X : C)
    (p : ExactPairing X X) (T : Tower P fun n => End (lpow X n)) (Y : YoungDiagram → C),
    T.IsPowerTower p 1 ∧ T.IsNondegenerate ∧ (∀ n, Function.Surjective (T.genHom n)) ∧
      IsBoxRuleLabelling S Y ∧ Nonempty (Y oneBox ≅ X) ∧
      HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (P.q : ℂ) (-(P.q : ℂ)⁻¹) (P.r : ℂ)⁻¹

/-- A walk rule on the diagrams of `S`, which contains those of one and of two boxes, with the
steps `q` and `-q⁻¹` from one box to two in a row and in a column. -/
structure WalkRule.IsMarkedBoxRule {P : Param ℂ} (Γ : WalkRule P) (S : Set YoungDiagram)
    (f : Γ.V → YoungDiagram) : Prop where
  /-- The vertices are the diagrams of `S`. -/
  isBoxRule : Γ.IsBoxRule S f
  /-- The diagrams of one and of two boxes are labels. -/
  mem : oneBox ∈ S ∧ twoRow ∈ S ∧ twoCol ∈ S
  /-- The step to the row has the eigenvalue `q`. -/
  row : ∀ b c, f b = oneBox → f c = twoRow → Γ.val b c = (P.q : ℂ)
  /-- The step to the column has the eigenvalue `-q⁻¹`. -/
  col : ∀ b c, f b = oneBox → f c = twoCol → Γ.val b c = -(P.q : ℂ)⁻¹

variable {S : Set YoungDiagram} {P : Param ℂ}

/-- A category with a generated nondegenerate power tower on a generating object is a model, if
there is a walk rule on the diagrams of `S`: the tower has a corner rule along it. -/
theorem hasModel_of_tower {Γ : WalkRule P} {f : Γ.V → YoungDiagram}
    (hΓ : Γ.IsMarkedBoxRule S f) {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsSemisimple C] [IsTensor ℂ C] {X : C}
    {p : ExactPairing X X} {T : Tower P fun n => End (lpow X n)} (hT : T.IsPowerTower p 1)
    (hnd : T.IsNondegenerate) (hgen : ∀ n, Function.Surjective (T.genHom n))
    (hret : ∀ Z : C, Simple Z → ∃ m, Nonempty (Retract Z (lpow X m)))
    (hpar : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ φ : lpow X m ⟶ lpow X m', φ = 0) :
    HasModel.{v, u} S P := by
  have := ‹IsTensor ℂ C›.toIsMultitensor
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  obtain ⟨K⟩ := T.exists_cornerRule (T.isGenerated_of_surjective hgen) hnd Γ
  obtain ⟨Y, hY, hX, hev⟩ :=
    K.exists_model hT hret hpar hΓ.isBoxRule hΓ.mem.1 hΓ.mem.2.1 hΓ.mem.2.2 hΓ.row hΓ.col
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, X, p, T, Y, hT, hnd, hgen, hY, hX, hev⟩

/-- A model gives, in any universe of rings, a labelled categorification with the eigenvalues of
the parameters. -/
theorem HasModel.exists_categorification (h : HasModel.{v, u} S P) :
    ∃ (A : Type w) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
      (Y : YoungDiagram → 𝒞.C), IsBoxRuleLabelling S Y ∧
        HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (P.q : ℂ) (-(P.q : ℂ)⁻¹) (P.r : ℂ)⁻¹ := by
  obtain ⟨C, _, _, _, _, _, _, _, X, p, T, Y, -, -, -, hY, -, hev⟩ := h
  have : Small.{w} (GrothendieckRing C) := small_grothendieckRing hY
  let e : Shrink.{w} (GrothendieckRing C) ≃+* GrothendieckRing C := Shrink.ringEquiv _
  exact ⟨_, _, _, (BraidedCategorification.self ℂ C).changeRing e, Y, hY, hev⟩

/-- A model is a reference category for its parameters. -/
theorem HasModel.hasReference (h : HasModel.{v, u} S P) : HasReference.{w', v, u} S P := by
  classical
  obtain ⟨C, _, _, _, _, _, _, _, X, p, T, Y, -, hnd, hgen, hY, ⟨eY⟩, -⟩ := h
  have : Small.{w'} (GrothendieckRing C) := small_grothendieckRing hY
  let e : Shrink.{w'} (GrothendieckRing C) ≃+* GrothendieckRing C := Shrink.ringEquiv _
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  let Y' : YoungDiagram → C := fun μ => if μ = oneBox then X else Y μ
  have hY' : IsBoxRuleLabelling S Y' := hY.congr_iso fun μ => by
    by_cases hμ : μ = oneBox
    · subst hμ
      exact ⟨eY ≪≫ eqToIso (if_pos rfl).symm⟩
    · exact ⟨eqToIso (if_neg hμ).symm⟩
  obtain ⟨T', hnd', hgen'⟩ : ∃ T' : Tower P fun n => End (lpow (Y' oneBox) n),
      T'.IsNondegenerate ∧ ∀ n, Function.Surjective (T'.genHom n) := by
    rw [show Y' oneBox = X from if_pos rfl]
    exact ⟨T, hnd, hgen⟩
  exact ⟨_, _, _, (BraidedCategorification.self ℂ C).changeRing e, Y', T', hY', hnd', hgen'⟩

end TubaWenzl
