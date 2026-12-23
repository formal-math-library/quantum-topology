import Canon.Lemmas.InfinityCat.Stable.CofibreDiagramIso
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic

/-!
# Functors exact on the sequences of cofibre diagrams

For a functor from the homotopy category to modules, exactness of the image of a pair of
composable morphisms depends only on their isomorphism class, so exactness on a null pushout
square is exactness on the sequence of corners of a cofibre diagram through it.

## Main results

* `InfinityCat.ExactImage.of_iso`, `InfinityCat.exactImage_of_edge_eq`;
* `InfinityCat.exactImage_cornerHom_iff`.
-/

universe w u v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- An edge of a nerve is the morphism it is made of, up to equalities of its ends. -/
theorem exists_homEquiv_eq {D : Type*} [Category D] {x y : ComposableArrows D 0}
    (e : (nerve D).Edge x y) {A B : D} {f : A ⟶ B} (h : e.edge = ComposableArrows.mk₁ f) :
    ∃ (hx : nerveEquiv x = A) (hy : nerveEquiv y = B),
      nerve.homEquiv e ≫ eqToHom hy = eqToHom hx ≫ f := by
  obtain ⟨e, rfl, rfl⟩ := e
  subst h
  exact ⟨rfl, rfl, show (𝟙 A ≫ f ≫ 𝟙 B) ≫ 𝟙 B = 𝟙 A ≫ f by simp⟩

/-- Pairs of linear maps that agree up to equalities of their ends are exact together. -/
theorem exact_iff_of_eqToHom {A : Type*} [Ring A] {X Y Z X' Y' Z' : ModuleCat A} {f : X ⟶ Y}
    {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {hX : X = X'} {hY : Y = Y'} {hZ : Z = Z'}
    (hf : f ≫ eqToHom hY = eqToHom hX ≫ f') (hg : g ≫ eqToHom hZ = eqToHom hY ≫ g') :
    Function.Exact f g ↔ Function.Exact f' g' := by
  subst hX hY hZ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg
  rw [hf, hg]


variable {C : SSet.{u}} {A : Type v} [Ring A] (H : hoFunctor.obj C ⥤ ModuleCat.{w} A)

/-- A pair of composable morphisms has exact image at the middle. -/
def ExactImage {X Y Z : hoFunctor.obj C} (a : X ⟶ Y) (b : Y ⟶ Z) : Prop :=
  Function.Exact (H.map a) (H.map b)

/-- Exactness of the image passes along isomorphisms of composable pairs. -/
theorem ExactImage.of_iso {X Y Z X' Y' Z' : hoFunctor.obj C} {a : X ⟶ Y} {b : Y ⟶ Z}
    {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} (e₀ : X ≅ X') (e₁ : Y ≅ Y') (e₂ : Z ≅ Z')
    (ha : a ≫ e₁.hom = e₀.hom ≫ a') (hb : b ≫ e₂.hom = e₁.hom ≫ b') (h : ExactImage H a b) :
    ExactImage H a' b' := by
  have h₁ := congrArg H.map ha
  have h₂ := congrArg H.map hb
  simp only [CategoryTheory.Functor.map_comp] at h₁ h₂
  exact Function.Exact.of_ladder_addEquiv_of_exact
    (e₁ := (H.mapIso e₀).toLinearEquiv.toAddEquiv) (e₂ := (H.mapIso e₁).toLinearEquiv.toAddEquiv)
    (e₃ := (H.mapIso e₂).toLinearEquiv.toAddEquiv)
    (f₁₂ := (H.map a).hom.toAddMonoidHom) (f₂₃ := (H.map b).hom.toAddMonoidHom)
    (g₁₂ := (H.map a').hom.toAddMonoidHom) (g₂₃ := (H.map b').hom.toAddMonoidHom)
    (AddMonoidHom.ext fun x => (ConcreteCategory.congr_hom h₁ x).symm)
    (AddMonoidHom.ext fun x => (ConcreteCategory.congr_hom h₂ x).symm) h

/-- Exactness of the images of two edges depends only on their simplices. -/
theorem exactImage_of_edge_eq {x y z x' y' z' : C _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {e' : Edge x' y'} {f' : Edge y' z'} (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : ExactImage H (HomotopyCategory.homMk e.toTruncated)
      (HomotopyCategory.homMk f.toTruncated)) :
    ExactImage H (HomotopyCategory.homMk e'.toTruncated)
      (HomotopyCategory.homMk f'.toTruncated) := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ he).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  obtain rfl : z = z' := f.tgt_eq.symm.trans ((congrArg _ hf).trans f'.tgt_eq)
  obtain rfl : e = e' := Edge.ext he
  obtain rfl : f = f' := Edge.ext hf
  exact h

variable [Quasicategory C]

/-- The sequence of corners of a cofibre diagram has exact image exactly when that of the edges of
its left square has. -/
theorem exactImage_cornerHom_iff {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hz : cofiberShapeSquare D 2 = z) :
    ExactImage H ((cornerHom C 0 0 1 0).app (hoObj (cofibreDiagramVertex hD)))
        ((cornerHom C 1 0 1 1).app (hoObj (cofibreDiagramVertex hD))) ↔
      ExactImage H (HomotopyCategory.homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated)
        (HomotopyCategory.homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated) := by
  subst hz
  let F := cofibreDiagramVertex hD
  have hFD : homOfVertex F.1 = D := (homVertexEquiv _ C).symm_apply_apply D
  have he₁ : ((cofiberShapeEdge 0 0 1 0).map (homOfVertex F.1)).edge =
      ((unitSquareEdge 0 0 1 0).map (cofiberShapeSquare D 2)).edge := by
    refine (congrArg (fun φ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ _) hFD).trans ?_
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have he₂ : ((cofiberShapeEdge 1 0 1 1).map (homOfVertex F.1)).edge =
      ((unitSquareEdge 1 0 1 1).map (cofiberShapeSquare D 2)).edge := by
    refine (congrArg (fun φ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ _) hFD).trans ?_
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  let e (i : Fin 3) (j : Fin 2) := eqToIso (congrArg hoObj (rectangleCorner_app F i j))
  have w₁ : (cornerHom C 0 0 1 0).app (hoObj F) ≫ (e 1 0).hom =
      (e 0 0).hom ≫ cofiberShapeHom (homOfVertex F.1) 0 0 1 0 := by
    rw [cornerHom_app F 0 0 1 0]
    exact conj_eqToHom_comp _ _ _ (congrArg hoObj (rectangleCorner_app F 1 0))
  have w₂ : (cornerHom C 1 0 1 1).app (hoObj F) ≫ (e 1 1).hom =
      (e 1 0).hom ≫ cofiberShapeHom (homOfVertex F.1) 1 0 1 1 := by
    rw [cornerHom_app F 1 0 1 1]
    exact conj_eqToHom_comp _ _ _ (congrArg hoObj (rectangleCorner_app F 1 1))
  exact ⟨fun h => exactImage_of_edge_eq H he₁ he₂ (h.of_iso H (e 0 0) (e 1 0) (e 1 1) w₁ w₂),
    fun h => (exactImage_of_edge_eq H he₁.symm he₂.symm h).of_iso H (e 0 0).symm (e 1 0).symm
      (e 1 1).symm ((Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 w₁.symm |>.trans
        (Category.assoc _ _ _).symm)) ((Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 w₂.symm
        |>.trans (Category.assoc _ _ _).symm))⟩

omit [Quasicategory C] in
/-- The first arrow of a cofibre diagram is the upper edge of its left square. -/
theorem firstArrow_cofibreDiagramVertex {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hD : IsCofiberDiagram D) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : cofiberShapeSquare D 2 = z) :
    (firstArrow C).app _ (cofibreDiagramVertex hD) = homVertexEquiv _ C
      (SSet.yonedaEquiv.symm (z.app _ (unitSquareEdge 0 0 1 0).edge)) := by
  refine (pre_app_homVertexEquiv topLeftEdge D).trans (congrArg (homVertexEquiv _ C) ?_)
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  subst hz
  exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

end InfinityCat
