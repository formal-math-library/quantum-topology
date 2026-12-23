import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairTwist
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Operators
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Presentations by polynomial values

Universal arrows pass to coproducts, and a left adjoint carries a presentation of a sheaf on the
chart to the presentation of its universal object.  On a chart with polynomial values the
cokernel of an injective operator has classes in degree zero only, and those of the cokernel of
`t - T` are constants.

## Main results

* `LanglandsTheory.LineStep.isUniversalArrowTo_sigma`: coproducts of universal arrows.
* `LanglandsTheory.LineStep.exists_iso_of_presentation`: left adjoints carry presentations.
* `LanglandsTheory.LineStep.exists_eq_map_comp_of_triangle`: the cokernel of `t - T`.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated CompactThick
open scoped ZeroObject

section Sigma

variable {A B : Type*} [Category* A] [Category* B] (Φ : A ⥤ B) {J : Type w} {Y : J → A}
  [HasCoproduct Y] [PreservesColimitsOfShape (Discrete J) Φ]

/-- Morphisms out of the image of a coproduct are prescribed on the summands. -/
theorem exists_map_ι_comp {Z : B} (f : ∀ j, Φ.obj (Y j) ⟶ Z) :
    ∃ γ : Φ.obj (∐ Y) ⟶ Z, ∀ j, Φ.map (Sigma.ι Y j) ≫ γ = f j :=
  ⟨(isColimitOfPreserves Φ (colimit.isColimit (Discrete.functor Y))).desc
      ⟨Z, ⟨fun j => f j.as, fun ⟨i⟩ ⟨j⟩ ⟨⟨e⟩⟩ => by cases e; simp⟩⟩,
    fun j => (isColimitOfPreserves Φ (colimit.isColimit (Discrete.functor Y))).fac _ ⟨j⟩⟩

/-- Morphisms out of the image of a coproduct are equal when they are so on the summands. -/
theorem hom_ext_map_ι {Z : B} {f g : Φ.obj (∐ Y) ⟶ Z}
    (h : ∀ j, Φ.map (Sigma.ι Y j) ≫ f = Φ.map (Sigma.ι Y j) ≫ g) : f = g :=
  (isColimitOfPreserves Φ (colimit.isColimit (Discrete.functor Y))).hom_ext fun ⟨j⟩ => h j

end Sigma

/-- Coproducts of universal arrows are universal. -/
theorem isUniversalArrowTo_sigma {D C C₀ E : Type*} [Category* D] [Category* C] [Category* C₀]
    [Category* E] {Φ : D ⥤ E} {R : C ⥤ C₀} {Q : C₀ ⥤ E} {J : Type w} {U : J → D} {G : J → C}
    [HasCoproduct U] [HasCoproduct G] [PreservesColimitsOfShape (Discrete J) Φ]
    [PreservesColimitsOfShape (Discrete J) R] {g : ∀ j, Φ.obj (U j) ⟶ Q.obj (R.obj (G j))}
    (hg : ∀ j, Q.IsUniversalArrowTo (g j)) {γ : Φ.obj (∐ U) ⟶ Q.obj (R.obj (∐ G))}
    (hγ : ∀ j, Φ.map (Sigma.ι U j) ≫ γ = g j ≫ Q.map (R.map (Sigma.ι G j))) :
    Q.IsUniversalArrowTo γ := fun Z => by
  refine ⟨fun f f' h => hom_ext_map_ι R fun j => (hg j Z).1 ?_, fun x => ?_⟩
  · simp only [Q.map_comp, ← assoc, ← hγ]
    simpa only [assoc] using congrArg (Φ.map (Sigma.ι U j) ≫ ·) h
  · choose f hf using fun j => (hg j Z).2 (Φ.map (Sigma.ι U j) ≫ x)
    obtain ⟨u, hu⟩ := exists_map_ι_comp R f
    refine ⟨u, hom_ext_map_ι Φ fun j => ?_⟩
    rw [← assoc, hγ, assoc, ← Q.map_comp, hu]
    exact hf j

/-- **A left adjoint carries presentations.** -/
theorem exists_iso_of_presentation {C C₀ E : Type*} [Category* C] [Category* C₀] [Category* E]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Preadditive C₀] [HasZeroObject C₀] [HasShift C₀ ℤ]
    [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀] [Preadditive E] [HasZeroObject E]
    [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] {R : C ⥤ C₀}
    [R.CommShift ℤ] [R.IsTriangulated] {L : E ⥤ C₀} {Q : C₀ ⥤ E} (adj : L ⊣ Q) [L.CommShift ℤ]
    [L.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C) {T' : Triangle E}
    (hT' : T' ∈ distTriang E) {γ₁ : T'.obj₁ ⟶ Q.obj (R.obj T.obj₁)}
    (h₁ : Q.IsUniversalArrowTo γ₁) {γ₂ : T'.obj₂ ⟶ Q.obj (R.obj T.obj₂)}
    (h₂ : Q.IsUniversalArrowTo γ₂) (h : γ₁ ≫ Q.map (R.map T.mor₁) = T'.mor₁ ≫ γ₂) :
    Nonempty (L.obj T'.obj₃ ≅ R.obj T.obj₃) := by
  obtain ⟨e₁, he₁⟩ := GluedPair.exists_iso_of_isUniversalArrowTo
    (adj.isUniversalArrowTo_unit T'.obj₁) h₁ (𝟙 _)
  obtain ⟨e₂, he₂⟩ := GluedPair.exists_iso_of_isUniversalArrowTo
    (adj.isUniversalArrowTo_unit T'.obj₂) h₂ (𝟙 _)
  rw [id_comp] at he₁ he₂
  refine ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (L.map_distinguished _ hT')
    (R.map_distinguished _ hT) e₁ e₂ ((adj.isUniversalArrowTo_unit _ _).1 ?_))⟩
  change adj.unit.app T'.obj₁ ≫ Q.map (L.map T'.mor₁ ≫ e₂.hom) =
    adj.unit.app T'.obj₁ ≫ Q.map (e₁.hom ≫ R.map T.mor₁)
  rw [Q.map_comp, Q.map_comp, ← assoc (adj.unit.app _) (Q.map e₁.hom), he₁, h,
    ← assoc (adj.unit.app _)]
  exact ((congrArg (· ≫ _) (adj.unit.naturality T'.mor₁).symm).trans (assoc _ _ _)).trans
    (congrArg (T'.mor₁ ≫ ·) he₂)

section Cokernel

variable {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] {O A N : E} {a : A ⟶ A} {p : A ⟶ N}
  {δ : N ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk a p δ ∈ distTriang E)
  (hv : ∀ m : ℤ, m ≠ 0 → ∀ x : O ⟶ A⟦m⟧, x = 0)

include hT hv

/-- Every class in degree zero of the cokernel is the image of one of the object. -/
theorem exists_eq_comp (x : O ⟶ N) : ∃ y, x = y ≫ p :=
  Triangle.coyoneda_exact₃ _ hT x (hv 1 (by omega) _)

/-- The cokernel of an injective operator has classes in degree zero only. -/
theorem eq_zero_of_triangle (hinj : ∀ x : O ⟶ A, x ≫ a = 0 → x = 0) {n : ℤ} (hn : n ≠ 0)
    (x : O ⟶ N⟦n⟧) : x = 0 := by
  rcases eq_or_ne n (-1) with rfl | hn'
  · have hT' := inv_rot_of_distTriang _ hT
    let m₁ : N⟦(-1 : ℤ)⟧ ⟶ A := (Triangle.mk a p δ).invRotate.mor₁
    have hm : m₁ ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT') x
      (hinj (x ≫ m₁) (by rw [assoc, hm, comp_zero]))
    have hy₀ : y = 0 := hv (-1) (by omega) y
    rw [hy, hy₀]
    exact zero_comp
  · have hS := Triangle.shift_distinguished _ hT n
    let δ' : N⟦n⟧ ⟶ (A⟦n⟧)⟦(1 : ℤ)⟧ :=
      ((Triangle.shiftFunctor E n).obj (Triangle.mk a p δ)).mor₃
    have hx : x ≫ δ' = 0 := by
      rw [← cancel_mono ((shiftFunctorAdd E n 1).inv.app A), zero_comp]
      exact hv (n + 1) (by omega) _
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hS x hx
    have hy₀ : y = 0 := hv n hn y
    rw [hy, hy₀]
    exact zero_comp

end Cokernel

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
  [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  {G : D ⥤ E} [G.Additive] {U W : D} {t : End (G.obj U)} (h : G.PolynomialAt t) (T : W ⟶ W)
  {τ : G.obj W ⟶ G.obj W} (hτ : ∀ f : U ⟶ W, G.map f ≫ τ = t ≫ G.map f)
  (hv : ∀ m : ℤ, m ≠ 0 → ∀ x : G.obj U ⟶ (G.obj W)⟦m⟧, x = 0) {N : E} {p : G.obj W ⟶ N}
  {δ : N ⟶ (G.obj W)⟦(1 : ℤ)⟧}

include h hτ hv

/-- **Classes of the cokernel are constants.** -/
theorem exists_eq_map_comp_of_triangle
    (hT : Triangle.mk (τ - G.map T) p δ ∈ distTriang E) (x : G.obj U ⟶ N) :
    ∃ v : U ⟶ W, x = G.map v ≫ p := by
  obtain ⟨y, rfl⟩ := exists_eq_comp hT hv x
  obtain ⟨v, z, rfl⟩ := exists_map_add_comp h T hτ y
  have hz : (τ - G.map T) ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  exact ⟨v, by rw [Preadditive.add_comp, assoc, hz, comp_zero, add_zero]⟩

end LanglandsTheory.LineStep
