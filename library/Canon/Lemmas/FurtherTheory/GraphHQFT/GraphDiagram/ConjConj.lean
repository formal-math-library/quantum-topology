import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Crossing
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Repeated conjugation of coloured `G`-graphs

* `FurtherTheory.GraphHQFT.GraphDiagram.conj_conj`: conjugation by a product.
* `FurtherTheory.GraphHQFT.GraphDiagram.conj_one`: conjugation by the unit element.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- The trivial detour changes no row. -/
theorem moveRow_one : ∀ X : Row S, (moveRow S 1).obj X = X
  | .of (V, ε) => congrArg (fun a : G => FreeMonoidalCategory.of (((a, V.2) : Colour S), ε))
    (one_mul V.1)
  | .unit => rfl
  | .tensor X Y => congrArg₂ FreeMonoidalCategory.tensor (moveRow_one X) (moveRow_one Y)

/-- The comparisons for a detour before two equal rows. -/
theorem moveIso_eqToHom (g : G) {X Y : Row S} (h : X = Y) :
    eqToHom (congrArg (fun Z => (rowFunctor S).obj ((moveRow S g).obj Z)) h) ≫ (moveIso g Y).hom =
      (moveIso g X).hom ≫ (S.action.F g).map (eqToHom (congrArg (rowFunctor S).obj h)) := by
  subst h
  simp

/-- The comparison for the trivial detour is the unit isomorphism of the action. -/
theorem moveIso_one (X : Row S) :
    (moveIso 1 X).hom ≫ S.action.unitIso.hom.app ((rowFunctor S).obj X) =
      eqToHom (congrArg (rowFunctor S).obj (moveRow_one X)) := by
  apply (S.action.F 1).map_injective
  have h₁ := moveIso_moveRow (S := S) 1 1 X
  have h₂ := moveIso_eqToHom (S := S) 1 (moveRow_one X)
  have h₃ := GraphDiagram.moveIso_congr (S := S) (one_mul (1 : G)) X
  rw [Functor.map_comp, S.action.map_unitIso_hom_app, NatTrans.comp_app,
    GroupAction.congrIso_hom_app, ← cancel_epi (moveIso 1 ((moveRow S 1).obj X)).hom, ← h₂,
    reassoc_of% h₁, ← h₃]
  simp

namespace GraphDiagram

/-- Composites of equal diagrams. -/
theorem comp_heq {X Y Z X' Y' Z' : Row S} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {f : GraphDiagram S X Y} {g : GraphDiagram S Y Z} {f' : GraphDiagram S X' Y'}
    {g' : GraphDiagram S Y' Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f.comp g) (f'.comp g') := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Equal diagrams side by side. -/
theorem tensor_heq {X Y Z W X' Y' Z' W' : Row S} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hW : W = W') {f : GraphDiagram S X Y} {g : GraphDiagram S Z W} {f' : GraphDiagram S X' Y'}
    {g' : GraphDiagram S Z' W'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f.tensor g) (f'.tensor g') := by
  subst hX hY hZ hW
  rw [eq_of_heq hf, eq_of_heq hg]

/-- There is one diagram of parallel strands between two rows. -/
theorem strands_heq {X Y X' Y' : Row S} (hX : X = X') (hY : Y = Y') (s : X ⟶ Y) (s' : X' ⟶ Y') :
    HEq (GraphDiagram.strands (S := S) s) (GraphDiagram.strands s') := by
  subst hX hY
  rw [Subsingleton.elim s s']

/-- Coupons with equal rows and equal colours. -/
theorem coupon_heq {X Y X' Y' : Row S} (hX : X = X') (hY : Y = Y')
    {f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y}
    {f' : (rowFunctor S).obj X' ⟶ (rowFunctor S).obj Y'}
    (h : f ≫ eqToHom (congrArg (rowFunctor S).obj hY) =
      eqToHom (congrArg (rowFunctor S).obj hX) ≫ f') :
    HEq (GraphDiagram.coupon X Y f) (GraphDiagram.coupon X' Y' f') := by
  subst hX hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

/-- Crossings of equal rows. -/
theorem crossing_heq {X Y Z X' Y' Z' : Row S} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (h : (moveRow S (rowDegree X)).obj Y = Z) (h' : (moveRow S (rowDegree X')).obj Y' = Z') :
    HEq (GraphDiagram.crossing X Y Z h) (GraphDiagram.crossing X' Y' Z' h') ∧
      HEq (GraphDiagram.crossingInv X Y Z h) (GraphDiagram.crossingInv X' Y' Z' h') := by
  subst hX hY hZ
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Cups and caps of equal rows. -/
theorem cup_heq {X Y X' Y' : Row S} (hX : X = X') (hY : Y = Y') (h : dualRow X = Y)
    (h' : dualRow X' = Y') :
    HEq (GraphDiagram.cup X Y h) (GraphDiagram.cup X' Y' h') ∧
      HEq (GraphDiagram.cap X Y h) (GraphDiagram.cap X' Y' h') := by
  subst hX hY
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- **Conjugation by a product is repeated conjugation.** -/
theorem conj_conj (g h : G) : ∀ {X Y : Row S} (f : GraphDiagram S X Y),
    HEq ((f.conj h).conj g) (f.conj (g * h))
  | _, _, .strands s => strands_heq (moveRow_moveRow g h _) (moveRow_moveRow g h _) _ _
  | _, _, .comp f f' => comp_heq (moveRow_moveRow g h _) (moveRow_moveRow g h _)
      (moveRow_moveRow g h _) (conj_conj g h f) (conj_conj g h f')
  | _, _, .tensor f f' => tensor_heq (moveRow_moveRow g h _) (moveRow_moveRow g h _)
      (moveRow_moveRow g h _) (moveRow_moveRow g h _) (conj_conj g h f) (conj_conj g h f')
  | _, _, .crossing X Y Z _ => (crossing_heq (moveRow_moveRow g h X) (moveRow_moveRow g h Y)
      (moveRow_moveRow g h Z) _ _).1
  | _, _, .crossingInv X Y Z _ => (crossing_heq (moveRow_moveRow g h X) (moveRow_moveRow g h Y)
      (moveRow_moveRow g h Z) _ _).2
  | _, _, .cup X Y _ => (cup_heq (moveRow_moveRow g h X) (moveRow_moveRow g h Y) _ _).1
  | _, _, .cap X Y _ => (cup_heq (moveRow_moveRow g h X) (moveRow_moveRow g h Y) _ _).2
  | _, _, .coupon X Y f => by
    refine coupon_heq (moveRow_moveRow g h X) (moveRow_moveRow g h Y) ?_
    have hX := moveIso_moveRow (S := S) g h X
    have hY := moveIso_moveRow (S := S) g h Y
    have hn := (S.action.γ g h).hom.naturality f
    rw [← cancel_mono (moveIso (g * h) Y).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hY, ← reassoc_of% hX]
    simp only [Functor.comp_map] at hn
    simp [← hn]

/-- **Conjugation by the unit element changes nothing.** -/
theorem conj_one : ∀ {X Y : Row S} (f : GraphDiagram S X Y), HEq (f.conj 1) f
  | _, _, .strands s => strands_heq (moveRow_one _) (moveRow_one _) _ _
  | _, _, .comp f f' => comp_heq (moveRow_one _) (moveRow_one _) (moveRow_one _) (conj_one f)
      (conj_one f')
  | _, _, .tensor f f' => tensor_heq (moveRow_one _) (moveRow_one _) (moveRow_one _)
      (moveRow_one _) (conj_one f) (conj_one f')
  | _, _, .crossing X Y Z _ => (crossing_heq (moveRow_one X) (moveRow_one Y) (moveRow_one Z) _ _).1
  | _, _, .crossingInv X Y Z _ =>
      (crossing_heq (moveRow_one X) (moveRow_one Y) (moveRow_one Z) _ _).2
  | _, _, .cup X Y _ => (cup_heq (moveRow_one X) (moveRow_one Y) _ _).1
  | _, _, .cap X Y _ => (cup_heq (moveRow_one X) (moveRow_one Y) _ _).2
  | _, _, .coupon X Y f => by
    refine coupon_heq (moveRow_one X) (moveRow_one Y) ?_
    have hX := moveIso_one (S := S) X
    have hY := moveIso_one (S := S) Y
    have hn := S.action.unitIso.hom.naturality f
    rw [← hX, ← hY]
    simp [hn]

end GraphDiagram

end FurtherTheory.GraphHQFT

end
