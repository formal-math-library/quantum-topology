import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.Grassmannian.Position

/-!
# Chains of one label glued by a point of the group off the label

Over any algebra, at any point of the curve, trivial bundles at all nodes glued off the point by
one element of the group on the punctured disc form a chain of one label.  Its unit sections at the
start and at the end differ by that element.

## Main definitions

* `LanglandsTheory.Grassmannian.gluedChain`: the chain.

## Main results

* `LanglandsTheory.Grassmannian.isMove_gluedChain`: the move of the unit sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open scoped MonObj

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {R : CommAlgCat.{u} k}
  (x : testScheme R ⟶ X)

/-- The start around the one label. -/
abbrev startAround : ChainNode oneStep.{u} :=
  (ChainPoint.startNode rfl).around Set.univ

/-- The end around the one label. -/
abbrev endAround : ChainNode oneStep.{u} :=
  (ChainPoint.endNode rfl).around Set.univ

/-- The node off the one label with the modification made. -/
abbrev offLabel : ChainNode oneStep.{u} :=
  (ChainPoint.endNode rfl).offPoints Set.univ

/-- The tuple of the one label. -/
abbrev familyTuple : Label oneStep.{u} → (testScheme R ⟶ X) :=
  fun _ => x

omit [IsProper X.hom] in
/-- It is disjoint on clusters. -/
theorem disjoint_familyTuple :
    IsClusterDisjoint X (colour oneStep.{u}) (familyTuple x) :=
  fun _ _ h => absurd trivial h

/-- A node punctured at all its labels is below the node off the label. -/
theorem offLabel_le {n : ChainNode oneStep.{u}} (hn : n.support ⊆ n.punctured) : offLabel ≤ n :=
  ⟨Set.subset_univ _, fun j _ ⟨i, hi, _⟩ => Subsingleton.elim (α := Fin 1) i j ▸ hn hi,
    fun _ _ j _ ⟨i, hi, _⟩ => Subsingleton.elim (α := Fin 1) i j ▸ hn hi⟩

/-- Nodes below a node punctured at all its labels are punctured at all of them. -/
theorem support_subset_punctured_of_le {n n' : ChainNode oneStep.{u}} (h : n ≤ n')
    (hn : n.support ⊆ n.punctured) : n'.support ⊆ n'.punctured :=
  fun j hj => h.2.1 j (hn (h.1 hj)) ⟨j, hj, trivial⟩

/-- The start is below the node off the label. -/
theorem startAround_le_offLabel : startAround ≤ offLabel.{u} :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩

/-- So is the end. -/
theorem endAround_le_offLabel : endAround ≤ offLabel.{u} :=
  (ChainPoint.endNode rfl).around_le_offPoints Set.univ

variable {x}

/-- The restriction between the discs of two nodes. -/
abbrev familyMap {n n' : ChainNode oneStep.{u}} (h : n ≤ n') :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc (familyTuple x))) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (familyTuple x))) :=
  functionsTestHom X (ChainNode.discHom (x := familyTuple x) (disjoint_familyTuple x) h)

/-- Restrictions compose. -/
theorem familyMap_comp {n n' n'' : ChainNode oneStep.{u}} (h : n ≤ n') (h' : n' ≤ n'') :
    familyMap (x := x) h' ≫ familyMap h = familyMap (h.trans h') :=
  ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)

/-- The restriction of a node to itself. -/
theorem familyMap_refl (n : ChainNode oneStep.{u}) : familyMap (x := x) (le_refl n) = 𝟙 _ := by
  refine (ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

variable (b : testScheme (PuncturedDiscData.functionsFunctor.obj
  (offLabel.disc (familyTuple x))) ⟶ hopfGroup k H)

open scoped Classical in
/-- The point at a node: that on the punctured disc where it makes sense, and one elsewhere. -/
def gluingPoint (n : ChainNode oneStep.{u}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (familyTuple x))) ⟶
      hopfGroup k H :=
  if h : n.support ⊆ n.punctured then familyMap (offLabel_le h) ≫ b else 1

/-- At the node off the label it is the point. -/
theorem gluingPoint_offLabel : gluingPoint b offLabel = b := by
  rw [gluingPoint, dif_pos subset_rfl]
  exact (congrArg (· ≫ b) (familyMap_refl _)).trans (Category.id_comp _)

/-- The points restrict to each other. -/
theorem comp_gluingPoint {n n' : ChainNode oneStep.{u}} (h : n ≤ n')
    (hn : n.support ⊆ n.punctured) :
    familyMap h ≫ gluingPoint b n = gluingPoint b n' := by
  rw [gluingPoint, gluingPoint, dif_pos hn, dif_pos (support_subset_punctured_of_le h hn),
    ← Category.assoc, familyMap_comp]

/-- Translations along two restrictions multiply to that along their composite. -/
theorem comp_gluingPoint_zpow {n n' n'' : ChainNode oneStep.{u}} (h : n ≤ n') (h' : n' ≤ n'') :
    (familyMap h' ≫ gluingPoint b n' ^ (stepsAt n' - stepsAt n)) *
      gluingPoint b n'' ^ (stepsAt n'' - stepsAt n') =
        gluingPoint b n'' ^ (stepsAt n'' - stepsAt n) := by
  rw [comp_zpow]
  rcases eq_or_ne (stepsAt n' - stepsAt n) 0 with e | e
  · rw [e, zpow_zero, one_mul, show stepsAt n'' - stepsAt n' = stepsAt n'' - stepsAt n by omega]
  · rw [comp_gluingPoint b h' (support_subset_punctured h e), ← zpow_add]
    exact congrArg _ (by omega)

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- Trivial bundles glued off the label by `b`. -/
def gluedChain : ChainPoint.{u, u + 1} X (hopfGroup k H) where
  operation := oneStep
  algebra := R
  points := familyTuple x
  disjoint := disjoint_familyTuple x
  torsor n := SchemeTorsor.trivial (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (familyTuple x))))
  restrict {n n'} h := translateMap (familyMap h) (gluingPoint b n' ^ (stepsAt n' - stepsAt n))
  restrict_refl n := translateMap_one (familyMap_refl n) (by rw [sub_self, zpow_zero])
  restrict_trans {n n' n''} h h' := by
    with_reducible exact translateMap_comp (familyMap_comp h h') (comp_gluingPoint_zpow b h h')

/-- The unit section at a node. -/
def unitSectionAt (n : ChainNode oneStep.{u}) :
    ChainMoves.Disc (gluedChain b) n ⟶ ((gluedChain b).torsor n).tot :=
  lift (𝟙 _) 1

/-- It is a section. -/
theorem unitSectionAt_proj (n : ChainNode oneStep.{u}) :
    unitSectionAt b n ≫ ((gluedChain b).torsor n).proj = 𝟙 _ :=
  lift_fst _ _

/-- **Off the label the unit section at the end is that at the start moved by `b`.** -/
theorem isMove_gluedChain :
    ChainMoves.IsMove (C := gluedChain b) startAround_le_offLabel endAround_le_offLabel
      (unitSectionAt_proj b _) (unitSectionAt_proj b _) b := by
  have hstart : stepsAt startAround.{u} = 0 := if_neg fun h => h.elim
  have hend : stepsAt offLabel.{u} = 1 := if_pos ⟨rfl, rfl⟩
  have hend₁ : stepsAt endAround.{u} = 1 := if_pos ⟨rfl, rfl⟩
  have e₀ := ChainMoves.eq_sectionAt (C := gluedChain b) startAround_le_offLabel _
    (unitSectionAt_proj b _) (F := lift (𝟙 _) b⁻¹) (lift_fst _ _) (lift_comp_translateMap _ (by
      rw [show stepsAt offLabel.{u} - stepsAt startAround.{u} = 1 by omega, zpow_one,
        gluingPoint_offLabel]
      exact mul_inv_cancel b))
  have e₁ := ChainMoves.eq_sectionAt (C := gluedChain b) endAround_le_offLabel _
    (unitSectionAt_proj b _) (F := lift (𝟙 _) 1) (lift_fst _ _) (lift_comp_translateMap _ (by
      rw [show stepsAt offLabel.{u} - stepsAt endAround.{u} = 0 by omega, zpow_zero]
      exact one_mul _))
  unfold ChainMoves.IsMove
  refine ((congrArg (fun F => lift F b ≫ _) e₀.symm).trans ?_).trans e₁
  exact (lift_act b⁻¹ b).trans (congrArg (lift (𝟙 _)) (inv_mul_cancel b))

end LanglandsTheory.Grassmannian
