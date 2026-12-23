/-
Tensor products of coloured ribbon diagrams over the square for other placements of the two factors.
-/
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.MonoidalStructure

/-!
# Other placements of two objects in the square

In the tensor product of coloured ribbon diagrams over the square the first factor stands in the half
`y < 1 / 2` of the square and the second in the half `y > 1 / 2`. A path that carries the two halves
to two other disjoint places gives an isomorphism of the tensor product with the object that has the
two factors at these places, and so a monoidal structure with these objects as tensor products.

## Main definitions

* `FurtherNotions.RibbonSquare.replaceTensor`: a monoidal structure with the tensor products of objects
  replaced by isomorphic objects.
* `FurtherNotions.RibbonSquare.placed`: the points of two objects, moved to two places.
* `FurtherNotions.RibbonSquare.sidesIso`: the isomorphism for the halves `x < 1 / 2` and `x > 1 / 2`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe w v u

noncomputable section

namespace FurtherNotions.RibbonSquare

/-- A monoidal structure in which the tensor products of objects are replaced by isomorphic objects,
and the tensor products of morphisms, the associator and the unitors are carried over. -/
@[reducible]
def replaceTensor {V : Type u} [Category.{v} V] [MonoidalCategory V] (T : V → V → V)
    (φ : ∀ X Y : V, X ⊗ Y ≅ T X Y) : MonoidalCategory V where
  tensorObj := T
  tensorHom {X₁ Y₁ X₂ Y₂} f g := (φ X₁ X₂).inv ≫ (f ⊗ₘ g) ≫ (φ Y₁ Y₂).hom
  whiskerLeft X {Y₁ Y₂} f := (φ X Y₁).inv ≫ (X ◁ f) ≫ (φ X Y₂).hom
  whiskerRight {X₁ X₂} f Y := (φ X₁ Y).inv ≫ (f ▷ Y) ≫ (φ X₂ Y).hom
  tensorUnit := 𝟙_ V
  associator X Y Z := (φ (T X Y) Z).symm ≪≫ whiskerRightIso (φ X Y).symm Z ≪≫ α_ X Y Z ≪≫
    whiskerLeftIso X (φ Y Z) ≪≫ φ X (T Y Z)
  leftUnitor X := (φ (𝟙_ V) X).symm ≪≫ λ_ X
  rightUnitor X := (φ X (𝟙_ V)).symm ≪≫ ρ_ X
  tensorHom_def f g := by simp [tensorHom_def]
  id_tensorHom_id X Y := by simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by simp
  whiskerLeft_id X Y := by simp
  id_whiskerRight X Y := by simp
  associator_naturality f₁ f₂ f₃ := by simp [tensorHom_def, whisker_exchange_assoc]
  leftUnitor_naturality f := by simp
  rightUnitor_naturality f := by simp
  pentagon W X Y Z := by
    have h : W ◁ (φ X Y).hom ▷ Z ≫ W ◁ (φ X Y).inv ▷ Z = 𝟙 _ := by
      rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
    simp [whisker_exchange_assoc, reassoc_of% h]
  triangle X Y := by simp

variable {C : Type u}

/-- The points of two objects, those of each object moved by its block of a configuration. -/
def placed {c : Fin 2 → Block} (hc : Block.IsConfig c) (A B : Boundary C) : Boundary C :=
  haveI (A : Boundary C) : Finite A.pts := A.finite
  (tubePoints ![A, B] (Block.isPath_const hc)).boundary 0

/-- The points of the object with two objects at the places of a configuration. -/
theorem pts_placed {c : Fin 2 → Block} (hc : Block.IsConfig c) (A B : Boundary C) :
    (placed hc A B).pts = Boundary.movePt (c 0) '' A.pts ∪ Boundary.movePt (c 1) '' B.pts := by
  refine (tubePoints_boundary _ (Block.isPath_const hc) 0).trans ?_
  rw [← Set.iSup_eq_iUnion, iSup_fin_two]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The tensor product of two objects is isomorphic to the object with the two objects at the places
to which a path of block configurations carries the two halves of the square: the isomorphism is the
class of the diagrams of vertical ribbons that follow the path. -/
def placedIso (k : Type w) [CommRing k] {P : ℝ → Fin 2 → Block} (hP : Block.IsPath P)
    (h₀ : P 0 = ![Block.lHalf, Block.rHalf]) {c : Fin 2 → Block} (hc : Block.IsConfig c)
    (h₁ : P 1 = c) (A B : Boundary C) :
    @Iso (RibbonCat k C) _ (Boundary.tensor A B) (placed hc A B) :=
  have e₀ : (Boundary.tensor A B).pts = ⋃ j, Boundary.movePt (P 0 j) '' (![A, B] j).pts := by
    rw [h₀]
    exact Boundary.tensor_pts_eq_iUnion A B
  have e₁ : (placed hc A B).pts = ⋃ j, Boundary.movePt (P 1 j) '' (![A, B] j).pts := by
    rw [h₁]
    exact tubePoints_boundary _ (Block.isPath_const hc) 0
  { hom := RibbonCat.pathHom k ![A, B] hP e₀ e₁
    inv := RibbonCat.pathHom k ![A, B] hP.rev (by rw [Block.rev_zero]; exact e₁)
      (by rw [Block.rev_one]; exact e₀)
    hom_inv_id := (RibbonCat.stackHom_pathHom k hP hP.rev (Block.isPath_const (hP.isConfig 0))
      (Block.rev_zero P).symm hP.concat_rev_homotopic _ _ _ _ e₀ e₀).trans
        (RibbonCat.pathHom_const k (hP.isConfig 0) e₀)
    inv_hom_id := (RibbonCat.stackHom_pathHom k hP.rev hP (Block.isPath_const (hP.isConfig 1))
      (Block.rev_one P) hP.rev_concat_homotopic _ _ _ _ e₁ e₁).trans
        (RibbonCat.pathHom_const k (hP.isConfig 1) e₁) }

open Block in
/-- The halves `x < 1 / 2` and `x > 1 / 2` of the square form a block configuration. -/
theorem isConfig_sides : IsConfig ![rect 0 (1 / 2) 0 1, rect (1 / 2) (1 / 2) 0 1] := by
  refine isConfig_of_isRect (fun j => ?_) fun i j hij => ?_
  · fin_cases j <;> norm_num [IsRect, rect]
  · fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨2, by norm_num [Separated, XBelow, rect]⟩
    · exact ⟨3, by norm_num [Separated, XBelow, rect]⟩

open Block in
/-- A path of block configurations carries the halves `y < 1 / 2` and `y > 1 / 2` of the square to
the halves `x < 1 / 2` and `x > 1 / 2`: first they shrink to two opposite quarters of the square. -/
theorem exists_isPath_sides : ∃ P : ℝ → Fin 2 → Block, IsPath P ∧ P 0 = ![lHalf, rHalf] ∧
    P 1 = ![rect 0 (1 / 2) 0 1, rect (1 / 2) (1 / 2) 0 1] := by
  let q : Fin 2 → Block := ![rect 0 (1 / 2) 0 (1 / 2), rect (1 / 2) (1 / 2) (1 / 2) (1 / 2)]
  let s : Fin 2 → Block := ![rect 0 (1 / 2) 0 1, rect (1 / 2) (1 / 2) 0 1]
  have hq (j : Fin 2) : IsRect (q j) := by
    fin_cases j <;> norm_num [q, IsRect, rect]
  have h₁ : IsPath fun t j => slide (![lHalf, rHalf] j) (q j) t := by
    refine isPath_slide fun u hu => isConfig_segment (fun j => ?_) hq (fun i j hij => ?_) hu
    · fin_cases j <;> norm_num [IsRect, lHalf, rHalf, rect]
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact ⟨0, by norm_num [Separated, YBelow, lHalf, rHalf, rect, q]⟩
      · exact ⟨1, by norm_num [Separated, YBelow, lHalf, rHalf, rect, q]⟩
  have h₂ : IsPath fun t j => slide (q j) (s j) t := by
    refine isPath_slide fun u hu => isConfig_segment hq (fun j => ?_) (fun i j hij => ?_) hu
    · fin_cases j <;> norm_num [IsRect, rect, s]
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact ⟨2, by norm_num [Separated, XBelow, rect, q, s]⟩
      · exact ⟨3, by norm_num [Separated, XBelow, rect, q, s]⟩
  have h : (fun j => slide (![lHalf, rHalf] j) (q j) 1) = fun j => slide (q j) (s j) 0 := by
    funext j
    rw [slide_of_ge (by norm_num), slide_of_le (by norm_num)]
  refine ⟨_, h₁.concat h₂ h, ?_, ?_⟩
  · rw [concat_zero _ h₂]
    funext j
    rw [slide_of_le (by norm_num)]
  · rw [concat_one h₁ h]
    funext j
    rw [slide_of_ge (by norm_num)]

/-- The tensor product of two objects is isomorphic to the object with the first in the half
`x < 1 / 2` of the square and the second in the half `x > 1 / 2`. -/
def sidesIso (k : Type w) [CommRing k] (A B : Boundary C) :
    @Iso (RibbonCat k C) _ (Boundary.tensor A B) (placed isConfig_sides A B) :=
  placedIso k exists_isPath_sides.choose_spec.1 exists_isPath_sides.choose_spec.2.1 isConfig_sides
    exists_isPath_sides.choose_spec.2.2 A B

end FurtherNotions.RibbonSquare
