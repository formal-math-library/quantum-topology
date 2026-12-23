/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.Viewpoint

/-!
# Colourings of graphs with the constant map

If the map to the target is constant, then all degrees and all elements of detours are neutral.  So
objects of the neutral component and morphisms between their products colour the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.constantColouring`: the colouring.

## Main results

* `FurtherTheory.GraphHQFT.elem_constantGraph`: all detours have the neutral element.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT Set FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- An object and its image under the neutral element. -/
def neutralIso {a : G} (h : 1 = a) (V : C) : V ≅ (S.action.F a).obj V :=
  (S.action.unitIso.app V).symm ≪≫ (S.action.congrIso h).app V

theorem neutralIso_rfl (V : C) : neutralIso S rfl V = (S.action.unitIso.app V).symm := by
  ext
  simp [neutralIso, GroupAction.congrIso]

theorem neutralIso_mul {a b : G} (ha : 1 = a) (hb : 1 = b) (hab : 1 = a * b) (V : C) :
    neutralIso S hab V = neutralIso S ha V ≪≫ (S.action.F a).mapIso (neutralIso S hb V) ≪≫
      (S.action.γ a b).app V := by
  subst ha hb
  have key : ∀ {c : G} (h : 1 * 1 = c) (h' : 1 = c),
      S.action.compIso h (S.action.unitIso.app V).symm (S.action.unitIso.app V).symm =
        neutralIso S h' V := by
    rintro _ h rfl
    rw [neutralIso_rfl, S.action.unitIso_compIso]
  rw [← S.action.compIso_rfl, neutralIso_rfl, key]

theorem comp_neutralIso {a : G} (h : 1 = a) {V W : C} (f : V ⟶ W) :
    f ≫ (neutralIso S h W).hom = (neutralIso S h V).hom ≫ (S.action.F a).map f := by
  subst h
  rw [neutralIso_rfl, neutralIso_rfl]
  exact S.action.unitIso.inv.naturality f

variable {Γ : RibbonGraph sphereBare.toCobordism}
  (h : ∀ e, ∀ q ∈ box, ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧ Γ.thick e q = spaceSphere p)
  {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 ≤ v 2) {X : Type v'} [TopologicalSpace X] (x : X)
  (hΓ : Γ.support.Nonempty) (φ : FundamentalGroup.Concat X x ≃* G)

/-- All detours have the neutral element. -/
theorem elem_constantGraph {p q : (constantGraph h hv x hΓ).Point}
    (β : (constantGraph h hv x hΓ).Detour p q) : GGraph.elem φ β = 1 := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  rw [GGraph.elem_eq_of_rep (P := constantGraph h hv x hΓ) ⟨⟨.const _ x, fun _ _ => rfl⟩, rfl⟩]
  exact map_one φ

variable [RightRigidCategory C] (V : Fin Γ.arcs → C)

/-- The product of the colours on a base of a coupon. -/
def baseObj (c : Fin Γ.coupons) (top : Bool) : C :=
  tensorObj fun i => signed (((Γ.legs c top).get i).2 != top) (V ((Γ.legs c top).get i).1)

variable (hV : ∀ r, S.grading.component 1 (V r)) (f : ∀ c, baseObj V c false ⟶ baseObj V c true)

/-- The product of the isomorphisms on a base. -/
theorem tensorIso_neutralIso {a : G} (h : 1 = a) {n : ℕ} {e : Fin n → Bool} (Y : Fin n → C) :
    tensorIso (S.action.F a) (X := fun i => signed (e i) (Y i)) (Y := fun i => signed (e i) (Y i))
        rfl (fun i => signedIso (S.action.F a) (neutralIso S h (Y i)) rfl) =
      neutralIso S h (tensorObj fun i => signed (e i) (Y i)) := by
  subst h
  simp only [neutralIso_rfl]
  exact S.action.tensorIso_unitIso _

/-- **A colouring of a graph with the constant map**: objects of the neutral component. -/
def constantColouring : Colouring S φ (constantGraph h hv x hΓ) where
  colour {_ r} _ := V r
  colour_mem {_ r} _ := (congrArg (S.grading.component · (V r))
    (elem_constantGraph h hv x hΓ φ _)).mpr (hV r)
  iso {_ _ r} β _ _ _ a ha := neutralIso S ((elem_constantGraph h hv x hΓ φ β).symm.trans ha) (V r)
  iso_refl _ _ _ := neutralIso_rfl S _
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := neutralIso_mul S _ _ _ _
  hom {_ c} _ := f c
  hom_natural {_ _ c} β γ γ' _ a ha := by
    have h₁ : 1 = a := (elem_constantGraph h hv x hΓ φ β).symm.trans ha
    exact (congrArg (fun e => f c ≫ Iso.hom e) (tensorIso_neutralIso S h₁ _)).trans
      ((comp_neutralIso S h₁ _).trans
        (congrArg (fun e => Iso.hom e ≫ _) (tensorIso_neutralIso S h₁ _).symm))

end FurtherTheory.GraphHQFT

end
