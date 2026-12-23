import Canon.Lemmas.InfinityCat.SectionKan.StageDiagram
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Diagrams on a pointed stage

A diagram `F` on the base and a map to its value at `o` give a diagram on the pointed stage at
`o`: the source of the map at time `0` and `F` at time `1`.

## Main definitions and results

* `InfinityCat.SectionKan.pointedDiagram`
* `InfinityCat.SectionKan.pointedDiagram_comp`: over the base it is the projection.
-/

universe v' u u'

open CategoryTheory

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] (W : MorphismProperty B) [W.IsMultiplicative] {o : B}
  {A : Type u'} [Category.{v'} A] (F : B ⥤ A) {x : A} (φ : x ⟶ F.obj o)

/-- A map to the value at `o`, as a transformation on the objects at time `0`. -/
def pointTransformation :
    (Functor.const (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o)
        (identities (Sub W)))).obj x ⟶
      Stage.bottom _ _ ⋙ Stage.proj _ _ ⋙ subIncl W ⋙ F where
  app a := φ ≫ eqToHom (congrArg F.obj (a.obj.mem a.property).symm)
  naturality a b f := by
    obtain ⟨h, hf⟩ := f.hom.2.2 b.property
    change 𝟙 x ≫ φ ≫ eqToHom _ = (φ ≫ eqToHom _) ≫ F.map ((subIncl W).map f.hom.1)
    rw [hf, eqToHom_map, eqToHom_map, Category.id_comp, Category.assoc]
    exact congrArg (φ ≫ ·) (eqToHom_trans _ _).symm

/-- The diagram on the pointed stage of a diagram and a map to its value at `o`. -/
abbrev pointedDiagram : Pointed W o ⥤ A :=
  Stage.ofTransformation ((Functor.const _).obj x) (subIncl W ⋙ F) (pointTransformation W F φ)

/-- **The diagram lies over the projection** when `F` is a section and `φ` lies over the
identity. -/
theorem pointedDiagram_comp (π : A ⥤ B) (hF : F ⋙ π = 𝟭 B) (hx : π.obj x = o)
    (hφ : π.map φ = eqToHom (hx.trans (Functor.congr_obj hF o).symm)) :
    pointedDiagram W F φ ⋙ π = Stage.proj _ _ ⋙ subIncl W := by
  have hid : ∀ {y P Q : B} (h₁ : y = P) (h₂ : P = Q) (h₃ : Q = y),
      𝟙 y = eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ := by
    intro y P Q h₁ h₂ h₃
    simp
  have hcross : ∀ {c : B} (h : o = c) {d : B} (g : c ⟶ d),
      π.map ((φ ≫ eqToHom (congrArg F.obj h)) ≫ F.map g) =
        eqToHom (hx.trans h) ≫ g ≫ eqToHom (Functor.congr_obj hF d).symm := by
    rintro _ rfl d g
    have e := Functor.congr_hom hF g
    rw [Functor.comp_map, Functor.id_map] at e
    simp [hφ, e]
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨a, t, h⟩
    match t, h with
    | 0, h => exact hx.trans (h rfl).symm
    | 1, h => exact Functor.congr_obj hF _
  · rintro ⟨a, ta, ha⟩ ⟨b, tb, hb⟩ f
    match ta, ha, tb, hb with
    | 1, _, 0, _ => exact absurd (show (1 : Fin 2) ≤ 0 from f.2.1) (by decide)
    | 0, ha, 0, hb =>
      obtain ⟨h, hf⟩ := f.2.2 rfl
      change π.map (𝟙 x) = eqToHom _ ≫ (subIncl W).map f.1 ≫ eqToHom _
      rw [hf, eqToHom_map, π.map_id]
      exact hid _ _ _
    | 0, ha, 1, _ =>
      exact hcross (ha rfl).symm ((subIncl W).map f.1)
    | 1, _, 1, _ =>
      exact Functor.congr_hom hF ((subIncl W).map f.1)

end InfinityCat.SectionKan
