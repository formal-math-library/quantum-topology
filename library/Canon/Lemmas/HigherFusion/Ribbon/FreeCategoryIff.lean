import Canon.Lemmas.HigherFusion.Ribbon.FreeTangles
import Canon.Lemmas.HigherFusion.Ribbon.FreeTransport

/-!
# The universal ribbon category

A ribbon category is free on an object exactly when it is the category of framed tangles, up to a
braided equivalence that preserves the twists and takes the strand to that object.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- **The free ribbon category on an object is the category of framed tangles.**  A ribbon category
is free on the object `P` if and only if a braided equivalence from the category of framed tangles,
which preserves the twists, takes the strand to `P`. -/
theorem isFreeRibbonOn_iff_exists_isEquivalence {θ : 𝟭 C ≅ 𝟭 C} {P : C} :
    IsFreeRibbonOn.{v, u} θ P ↔ ∃ (F : TangleB.FT ⥤ C) (_ : F.Braided), F.IsEquivalence ∧
      (∀ X, F.map (TangleB.FT.twist.hom.app X) = θ.hom.app (F.obj X)) ∧
        Nonempty (F.obj (TangleB.FT.of [true]) ≅ P) := by
  refine ⟨fun hC => ?_, fun ⟨F, _, _, hF, ⟨e⟩⟩ =>
    isFreeRibbonOn_strand_true.of_equivalence F hF e⟩
  obtain ⟨_, _, _, θ', _, F₀, _, _, hθ', -, hF₀, -⟩ :=
    exists_ribbon_transport (D := ULiftHom.{v} (ULift.{u} TangleB.FT)) TangleB.FT.twist
      isFreeRibbonOn_strand_true.{0, 0}.1
      (ULiftHomULiftCategory.equiv.{v, u} TangleB.FT).inverse
  have hD : IsFreeRibbonOn.{v, u} θ' (F₀.obj (TangleB.FT.of [true])) :=
    isFreeRibbonOn_strand_true.of_equivalence F₀ hF₀ (Iso.refl _)
  obtain ⟨F, _, hF, ⟨e⟩⟩ := (hD.2 C θ hC.1).1 P
  obtain ⟨K, _, hK, ⟨e'⟩⟩ := (hC.2 _ θ' hD.1).1 (F₀.obj (TangleB.FT.of [true]))
  obtain ⟨η, -, -⟩ := (hD.2 _ θ' hD.1).2 (𝟭 _) (F ⋙ K) ⟨hD.1, hD.1, fun _ => rfl⟩
    ⟨hD.1, hD.1, fun X => (congrArg K.map (hF.2.2 X)).trans (hK.2.2 _)⟩ (e'.symm ≪≫ K.mapIso e.symm)
  obtain ⟨ε, -, -⟩ := (hC.2 C θ hC.1).2 (K ⋙ F) (𝟭 C)
    ⟨hC.1, hC.1, fun X => (congrArg F.map (hK.2.2 X)).trans (hF.2.2 _)⟩
    ⟨hC.1, hC.1, fun _ => rfl⟩ (F.mapIso e' ≪≫ e)
  have : F.IsEquivalence := (CategoryTheory.Equivalence.mk F K η ε).isEquivalence_functor
  exact ⟨F₀ ⋙ F, inferInstance, inferInstance,
    fun X => (congrArg F.map (hF₀ X)).trans (hF.2.2 _), ⟨e⟩⟩

end HigherFusion
