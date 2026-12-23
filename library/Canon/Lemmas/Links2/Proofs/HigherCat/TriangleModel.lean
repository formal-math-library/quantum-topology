import Canon.Other.Proofs.Lemmas.Category.TriangleCalculus
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Calculi of triangles in bicategories

A calculus of triangles has categories of arrows, triangles that exhibit composites and tetrahedra
that exhibit associativity. If its categories of arrows map fully faithfully to those of a
bicategory, so that triangles become composites and tetrahedra associators, then an adjunction
between the images of two arrows gives a unit and a counit with both triangle identities in the
calculus.

## Main results

* `Published2.Links.HigherCat.TriangleModel`
* `Published2.Links.HigherCat.TriangleModel.exists_isZigzag`
-/

open CategoryTheory Bicategory

namespace Published2.Links.HigherCat

universe w v u

/-- A calculus of triangles in a bicategory: its categories of arrows are mapped to those of the
bicategory so that triangles are composites and tetrahedra are associators. -/
structure TriangleModel (A : Canon.TriangleCalculus) (B : Type u) [Bicategory.{w, v} B] where
  /-- The images of the objects. -/
  obj : A.Obj → B
  /-- The images of the arrows and their morphisms. -/
  hom (x y : A.Obj) : A.Arr x y ⥤ (obj x ⟶ obj y)
  /-- The identity arrows go to identities. -/
  unit (x : A.Obj) : (hom x x).obj (A.unit x) ≅ 𝟙 (obj x)
  /-- The triangles exhibit composites. -/
  tri {x y z : A.Obj} {p : A.Arr x y} {q : A.Arr y z} {r : A.Arr x z} (t : A.Tri p q r) :
    (hom x z).obj r ≅ (hom x y).obj p ≫ (hom y z).obj q
  /-- Horizontal composites along triangles are those of the bicategory. -/
  hcomp_tri {x y z : A.Obj} {p p' : A.Arr x y} {q q' : A.Arr y z} {r r' : A.Arr x z}
    (t : A.Tri p q r) (t' : A.Tri p' q' r') (φ : p ⟶ p') (ψ : q ⟶ q') :
    (hom x z).map (A.hcomp t t' φ ψ) ≫ (tri t').hom =
      (tri t).hom ≫ (hom x y).map φ ▷ (hom y z).obj q ≫ (hom x y).obj p' ◁ (hom y z).map ψ
  /-- Triangles with a degenerate first side are left unitors. -/
  left_tri {x y : A.Obj} (q : A.Arr x y) :
    (tri (A.left q)).hom ≫ (unit x).hom ▷ (hom x y).obj q ≫ (λ_ _).hom = 𝟙 _
  /-- Triangles with a degenerate second side are right unitors. -/
  right_tri {x y : A.Obj} (p : A.Arr x y) :
    (tri (A.right p)).hom ≫ (hom x y).obj p ◁ (unit y).hom ≫ (ρ_ _).hom = 𝟙 _
  /-- Tetrahedra are associators. -/
  assoc_tri {x y z w : A.Obj} {p : A.Arr x y} {q : A.Arr y z} {s : A.Arr z w} {pq : A.Arr x z}
    {qs : A.Arr y w} {r : A.Arr x w} {t₀ : A.Tri q s qs} {t₁ : A.Tri pq s r} {t₂ : A.Tri p qs r}
    {t₃ : A.Tri p q pq} : A.IsTetra t₀ t₁ t₂ t₃ →
      (tri t₁).hom ≫ (tri t₃).hom ▷ (hom z w).obj s ≫ (α_ _ _ _).hom =
        (tri t₂).hom ≫ (hom x y).obj p ◁ (tri t₀).hom

namespace TriangleModel

variable {A : Canon.TriangleCalculus} {B : Type u} [Bicategory.{w, v} B] (M : TriangleModel A B)
  {x y : A.Obj}

/-- The degenerate triangles on the left are inverse left unitors. -/
theorem left_tri_eq (q : A.Arr x y) :
    (M.tri (A.left q)).hom = (λ_ _).inv ≫ (M.unit x).inv ▷ (M.hom x y).obj q := by
  rw [← cancel_mono ((M.unit x).hom ▷ _ ≫ (λ_ _).hom), M.left_tri]
  simp

/-- The degenerate triangles on the right are inverse right unitors. -/
theorem right_tri_eq (p : A.Arr x y) :
    (M.tri (A.right p)).hom = (ρ_ _).inv ≫ (M.hom x y).obj p ◁ (M.unit y).inv := by
  rw [← cancel_mono (_ ◁ (M.unit y).hom ≫ (ρ_ _).hom), M.right_tri]
  simp

/-- Horizontal composites along triangles are those of the bicategory. -/
theorem map_hcomp {z : A.Obj} {p p' : A.Arr x y} {q q' : A.Arr y z} {r r' : A.Arr x z}
    (t : A.Tri p q r) (t' : A.Tri p' q' r') (φ : p ⟶ p') (ψ : q ⟶ q') :
    (M.hom x z).map (A.hcomp t t' φ ψ) = (M.tri t).hom ≫ (M.hom x y).map φ ▷ (M.hom y z).obj q ≫
      (M.hom x y).obj p' ◁ (M.hom y z).map ψ ≫ (M.tri t').inv := by
  rw [← cancel_mono (M.tri t').hom, M.hcomp_tri]
  simp

/-- An adjunction between the images of two arrows comes from a unit and a counit satisfying both
triangle identities. -/
theorem exists_isZigzag [∀ x y, (M.hom x y).Full] [∀ x y, (M.hom x y).Faithful] {f : A.Arr x y}
    {g : A.Arr y x} {b : A.Arr x x} {a : A.Arr y y} (β : A.Tri f g b) (α : A.Tri g f a)
    (adj : (M.hom x y).obj f ⊣ (M.hom y x).obj g) :
    ∃ (u : A.unit x ⟶ b) (v : a ⟶ A.unit y), A.IsZigzag f g β α u v ∧
      A.op.IsZigzag g f β α u v := by
  let u : A.unit x ⟶ b := (M.hom x x).preimage ((M.unit x).hom ≫ adj.unit ≫ (M.tri β).inv)
  let v : a ⟶ A.unit y := (M.hom y y).preimage ((M.tri α).hom ≫ adj.counit ≫ (M.unit y).inv)
  have hu : (M.hom x x).map u = (M.unit x).hom ≫ adj.unit ≫ (M.tri β).inv :=
    (M.hom x x).map_preimage _
  have hv : (M.hom y y).map v = (M.tri α).hom ≫ adj.counit ≫ (M.unit y).inv :=
    (M.hom y y).map_preimage _
  refine ⟨u, v, ?_, ?_⟩
  · obtain ⟨e, t₁, t₂, H⟩ := A.exists_isTetra α β
    refine ⟨e, t₁, t₂, H, (M.hom x y).map_injective ?_⟩
    have hT : (M.tri t₁).inv ≫ (M.tri t₂).hom = (M.tri β).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (M.tri α).inv := by
      rw [Iso.inv_comp_eq, ← cancel_mono (_ ◁ (M.tri α).hom), ← M.assoc_tri H]
      simp
    have hr : (M.tri (A.right f)).inv = _ ◁ (M.unit y).hom ≫ (ρ_ _).hom := by
      rw [← cancel_epi (M.tri (A.right f)).hom, M.right_tri, Iso.hom_inv_id]
    have hz := adj.left_triangle
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso] at hz
    rw [Functor.map_comp, M.map_hcomp, M.map_hcomp, hu, hv, M.left_tri_eq, hr]
    simp only [Functor.map_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.assoc]
    rw [reassoc_of% hT]
    simp at hz ⊢
    rw [reassoc_of% hz]
    simp
  · obtain ⟨e, t₁, t₂, H⟩ := A.exists_isTetra β α
    refine ⟨e, t₂, t₁, H, (M.hom y x).map_injective ?_⟩
    have hT : (M.tri t₂).inv ≫ (M.tri t₁).hom = _ ◁ (M.tri β).hom ≫ (α_ _ _ _).inv ≫
        (M.tri α).inv ▷ _ := by
      rw [Iso.inv_comp_eq, ← cancel_mono ((M.tri α).hom ▷ _ ≫ (α_ _ _ _).hom), M.assoc_tri H]
      simp
    have hl : (M.tri (A.left g)).inv = (M.unit y).hom ▷ _ ≫ (λ_ _).hom := by
      rw [← cancel_epi (M.tri (A.left g)).hom, M.left_tri, Iso.hom_inv_id]
    have hz := adj.right_triangle
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso] at hz
    rw [Functor.map_comp]
    refine (congrArg₂ (· ≫ ·) (M.map_hcomp _ _ _ _) (M.map_hcomp _ _ _ _)).trans ?_
    rw [hu, hv, M.right_tri_eq, hl]
    simp only [Functor.map_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.assoc]
    rw [reassoc_of% hT]
    simp at hz ⊢
    rw [reassoc_of% hz]
    simp

end TriangleModel

end Published2.Links.HigherCat
