import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictedValues

/-!
# Composites of edges with universal values

In a triangle of a family on correspondences the long edge has universal values when the last
edge has them and, for each output, the value at the part over the middle level is universal over
the map that the second operator induces on positions.

## Main results

* `LanglandsTheory.IsUniversalEdge`: edges with universal values at their outputs.
* `LanglandsTheory.isUniversalEdge_composite`: the long edge of a triangle.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- An edge has at each output a value that is universal over the identity of its position. -/
abbrev IsUniversalEdge (e : (correspondenceFamily ω β p) _⦋1⦌) : Prop :=
  ∀ c : Fin (π.obj (e.1.obj 1)).card, IsUniversalValue e.2.2 (pushHom c) (𝟙 _)

section Parts

variable {σ : ComposableArrows O 2}

/-- The part of an output of the last level with its level at the start. -/
abbrev initialPart (c : Fin (π.obj (σ.obj 2)).card) : SubOperation π σ :=
  ⟨0, 0, 2, le_rfl, Fin.zero_le _, c⟩

/-- The part of an output of the last level over the middle level. -/
abbrev middlePart (c : Fin (π.obj (σ.obj 2)).card) : SubOperation π σ :=
  ⟨1, 1, 2, le_rfl, Fin.le_last _, c⟩

/-- The map from the part at the start to the part over the middle level. -/
def initialPush (c : Fin (π.obj (σ.obj 2)).card) : initialPart c ⟶ middlePart c :=
  ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _ _⟩

/-- The map from the part over the middle level to the part at the end. -/
def finalPush (c : Fin (π.obj (σ.obj 2)).card) :
    middlePart c ⟶ (⟨2, 2, 2, le_rfl, le_rfl, c⟩ : SubOperation π σ) :=
  ⟨Fin.le_last _, Fin.le_last _, le_rfl, positionMap_map_self _ _⟩

end Parts

variable {ω β p}

/-- **Composites of edges with universal values.** The long edge of a triangle has universal
values when the last edge has them and the values from the start to the middle level are universal
over the maps to the outputs. -/
theorem isUniversalEdge_composite (hW : leftFibrations (lift ω β))
    (t : (correspondenceFamily ω β p) _⦋2⦌)
    (h₀ : IsUniversalEdge ω β p ((correspondenceFamily ω β p).δ 0 t))
    (hmid : ∀ c : Fin (π.obj (t.1.obj 2)).card, IsUniversalValue t.2.2 (initialPush c)
      ((SubOperation.toFinPtd t.1).map (finalPush c))) :
    IsUniversalEdge ω β p ((correspondenceFamily ω β p).δ 1 t) := by
  intro (c : Fin (π.obj (t.1.obj 2)).card)
  refine (isUniversalValue_restrict_iff (SimplexCategory.δ (n := 1) 1).toOrderHom t.2.2 _).2 ?_
  have hf : IsUniversalValue t.2.2 (finalPush c) (𝟙 _) :=
    (isUniversalValue_restrict_iff (SimplexCategory.δ (n := 1) 0).toOrderHom t.2.2 _).1 (h₀ c)
  have hc : IsUniversalValue t.2.2 (initialPush c ≫ finalPush c) (𝟙 _) :=
    IsUniversalValue.comp t.2.2 hW (by rw [Category.comp_id]; exact hmid c) hf
  exact hc

end LanglandsTheory
