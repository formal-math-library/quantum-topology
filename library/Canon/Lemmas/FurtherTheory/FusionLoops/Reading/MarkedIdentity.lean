import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Bicategory
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Identities and naturality in the homotopy bicategory of a pinned space

* `nonempty_iso_id_of_idempotent`: an invertible 1-morphism isomorphic to its square is an
  identity.
* `bracket_horCell_eq_face`: a cell between two triangles whose short sides carry `φ` and `ψ`
  carries their horizontal composite on the long side.
* `bracket_whisker_eq_face`: the same, with the horizontal composite as two whiskerings.
* `bracket_whisker_eq_face_two`: a cell between whole triangles whose short sides carry `φ` and `ψ`
  carries their horizontal composite, written as two whiskerings, on the long side.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge

open _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

noncomputable section

namespace BraidedDualizability.Reading

/-- An invertible 1-morphism isomorphic to its square is an identity. -/
theorem nonempty_iso_id_of_idempotent {B : Type*} [Bicategory B] {a : B} {e : a ⟶ a}
    (he : IsInvertible e) (i : e ≫ e ≅ e) : Nonempty (e ≅ 𝟙 a) := by
  obtain ⟨g, -, ⟨j⟩⟩ := he
  exact ⟨(Bicategory.leftUnitor e).symm ≪≫ Bicategory.whiskerRightIso j.symm e ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso g i ≪≫ j⟩

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}

section Bracket

variable {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}

/-- A cell between two triangles whose short sides carry `φ` and `ψ` carries their horizontal
composite on the long side. -/
theorem bracket_horCell_eq_face {f f' : MarkedArr h a b} {g g' : MarkedArr h b c}
    (Θ : h.isPinned.Cell (triangleOf W ω i j k) (triangleOf W ω' i' j' k'))
    {α : h.isPinned.Cell (edgeOf W ω i j) f.edge} {β : h.isPinned.Cell (edgeOf W ω j k) g.edge}
    {α' : h.isPinned.Cell (edgeOf W ω' i' j') f'.edge}
    {β' : h.isPinned.Cell (edgeOf W ω' j' k') g'.edge}
    {φ : f.point ⟶ f'.point} {ψ : g.point ⟶ g'.point}
    (h₂ : h.isPinned.face _ (IsPinned.levelMap_δ_two ω i j k)
      (IsPinned.levelMap_δ_two ω' i' j' k') Θ ≫ α' = α ≫ φ)
    (h₀ : h.isPinned.face _ (IsPinned.levelMap_δ_zero ω hij hjk)
      (IsPinned.levelMap_δ_zero ω' hij' hjk') Θ ≫ β' = β ≫ ψ) :
    bracket hij hjk α β ≫ horCell φ ψ =
      h.isPinned.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω' hij' hjk')
        Θ ≫ bracket hij' hjk' α' β' := by
  rw [bracket_horCell, ← h₂, ← h₀, ← paste_bracket (hij' := hij') (hjk' := hjk'),
    paste_eq_face h.isPinned Θ rfl rfl]

/-- The same, with the horizontal composite as two whiskerings. -/
theorem bracket_whisker_eq_face {f f' : a ⟶ b} {g g' : b ⟶ c}
    (Θ : h.isPinned.Cell (triangleOf W ω i j k) (triangleOf W ω' i' j' k'))
    {α : h.isPinned.Cell (edgeOf W ω i j) f.edge} {β : h.isPinned.Cell (edgeOf W ω j k) g.edge}
    {α' : h.isPinned.Cell (edgeOf W ω' i' j') f'.edge}
    {β' : h.isPinned.Cell (edgeOf W ω' j' k') g'.edge}
    {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (h₂ : h.isPinned.face _ (IsPinned.levelMap_δ_two ω i j k)
      (IsPinned.levelMap_δ_two ω' i' j' k') Θ ≫ α' = α ≫ φ)
    (h₀ : h.isPinned.face _ (IsPinned.levelMap_δ_zero ω hij hjk)
      (IsPinned.levelMap_δ_zero ω' hij' hjk') Θ ≫ β' = β ≫ ψ) :
    bracket hij hjk α β ≫ (φ ▷ g ≫ f' ◁ ψ) =
      h.isPinned.face _ (IsPinned.levelMap_δ_one ω hij hjk) (IsPinned.levelMap_δ_one ω' hij' hjk')
        Θ ≫ bracket hij' hjk' α' β' := by
  refine Eq.trans (congrArg (bracket hij hjk α β ≫ ·) ?_) (bracket_horCell_eq_face Θ h₂ h₀)
  refine (horCell_comp φ (𝟙 f'.point) (𝟙 g.point) ψ).trans (congrArg₂ horCell ?_ ?_)
  · exact Category.comp_id _
  · exact Category.id_comp _

end Bracket

/-- The first side of a triangle. -/
theorem levelMap_δ_two_self (ω : levelPoint W 2) :
    levelMap (SimplexCategory.δ (2 : Fin 3)) ω = edgeOf W ω 0 1 :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ ω) (by decide)

/-- The second side of a triangle. -/
theorem levelMap_δ_zero_self (ω : levelPoint W 2) :
    levelMap (SimplexCategory.δ (0 : Fin 3)) ω = edgeOf W ω 1 2 :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ ω) (by decide)

/-- The long side of a triangle. -/
theorem levelMap_δ_one_self (ω : levelPoint W 2) :
    levelMap (SimplexCategory.δ (1 : Fin 3)) ω = edgeOf W ω 0 2 :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ ω) (by decide)

/-- A triangle under the operator of its three vertices. -/
theorem levelMap_mkOfLeComp_self (ω : levelPoint W 2) :
    levelMap (SimplexCategory.mkOfLeComp (0 : Fin 3) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left)
        ω = triangleOf W ω 0 1 2 :=
  rfl

section Triangle

variable {ω ω' : levelPoint W 2}

/-- The sides of a cell between triangles, read between the triangles on their three vertices. -/
theorem face_face_triangleOf (Θ : h.isPinned.Cell ω ω') {v : Fin 3} {x y : levelPoint W 1}
    (hx : levelMap (SimplexCategory.δ v) (triangleOf W ω 0 1 2) = x)
    (hy : levelMap (SimplexCategory.δ v) (triangleOf W ω' 0 1 2) = y)
    (hx' : levelMap (SimplexCategory.δ v) ω = x) (hy' : levelMap (SimplexCategory.δ v) ω' = y) :
    h.isPinned.face (SimplexCategory.δ v) hx hy
        (h.isPinned.face _ (levelMap_mkOfLeComp_self ω) (levelMap_mkOfLeComp_self ω') Θ) =
      h.isPinned.face (SimplexCategory.δ v) hx' hy' Θ := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_face, IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map,
    ← Functor.map_comp, ← op_comp]
  congr 3
  exact (by decide : ∀ u : Fin 3, SimplexCategory.δ u ≫
    SimplexCategory.mkOfLeComp (0 : Fin 3) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left =
      SimplexCategory.δ u) v

/-- A cell between whole triangles whose short sides carry `φ` and `ψ` carries their horizontal
composite, written as two whiskerings, on the long side. -/
theorem bracket_whisker_eq_face_two {f f' : a ⟶ b} {g g' : b ⟶ c}
    (Θ : h.isPinned.Cell ω ω') {α : h.isPinned.Cell (edgeOf W ω 0 1) f.edge}
    {β : h.isPinned.Cell (edgeOf W ω 1 2) g.edge}
    {α' : h.isPinned.Cell (edgeOf W ω' 0 1) f'.edge}
    {β' : h.isPinned.Cell (edgeOf W ω' 1 2) g'.edge}
    {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (h₂ : h.isPinned.face _ (levelMap_δ_two_self ω) (levelMap_δ_two_self ω') Θ ≫ α' = α ≫ φ)
    (h₀ : h.isPinned.face _ (levelMap_δ_zero_self ω) (levelMap_δ_zero_self ω') Θ ≫ β' =
      β ≫ ψ) :
    bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α β ≫
        (φ ▷ g ≫ f' ◁ ψ) =
      h.isPinned.face _ (levelMap_δ_one_self ω) (levelMap_δ_one_self ω') Θ ≫
        bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α' β' := by
  rw [← face_face_triangleOf (h := h) Θ (IsPinned.levelMap_δ_two ω 0 1 2)
    (IsPinned.levelMap_δ_two ω' 0 1 2) (levelMap_δ_two_self ω) (levelMap_δ_two_self ω')] at h₂
  rw [← face_face_triangleOf (h := h) Θ
    (IsPinned.levelMap_δ_zero ω (i := 0) (j := 1) (k := 2) (by decide) (by decide))
    (IsPinned.levelMap_δ_zero ω' (i := 0) (j := 1) (k := 2) (by decide) (by decide))
    (levelMap_δ_zero_self ω) (levelMap_δ_zero_self ω')] at h₀
  rw [← face_face_triangleOf (h := h) Θ
    (IsPinned.levelMap_δ_one ω (i := 0) (j := 1) (k := 2) (by decide) (by decide))
    (IsPinned.levelMap_δ_one ω' (i := 0) (j := 1) (k := 2) (by decide) (by decide))
    (levelMap_δ_one_self ω) (levelMap_δ_one_self ω')]
  exact bracket_whisker_eq_face _ h₂ h₀

end Triangle

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops
