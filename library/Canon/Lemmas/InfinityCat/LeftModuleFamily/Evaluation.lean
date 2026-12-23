import Canon.InfinityCat.LeftModuleFamily

/-!
# The families of left modules in a module

The family of a left module in a module `(s, r)` lies over the sets with added steps, and its two
coCartesian edges start at its image, one keeping the added steps and ending at the algebra, the
other forgetting them and ending at the objects of `V`.

## Main results

* `InfinityCat.leftModuleFamily.evaluation_fst_comp`: the sets under the family.
* `InfinityCat.leftModuleFamily.evaluation_edges`: the ends and the images of the two edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- The sets with added steps as a map out of a product. -/
theorem uncurry_addSteps :
    uncurry (NMarked.addSteps.{u} (() : Unit)) =
      lift (snd _ _) (fst _ _) ≫ nervePair _ _ ≫ nerveMap (MarkedFin.addSteps ()) :=
  MonoidalClosed.uncurry_curry _

/-- The family of a map into the left modules lies over the sets with added steps. -/
theorem evaluation_fst_comp :
    evaluation q s r A ≫ fst _ _ ≫ s =
      (NDelta.{u} 1 ◁ toBase q s r A) ≫ uncurry (NMarked.addSteps ()) := by
  have hsec : leftModuleData.sections q s r A ≫ (ihom (NDelta.{u} 1)).map s =
      leftModuleData.toSections q s r A ≫ stepSections.set q s ≫ NMarked.addSteps () := by
    refine (congrArg (· ≫ (ihom (NDelta.{u} 1)).map s) (Category.assoc _ _ _).symm).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (fun φ => (leftModuleData.toSections q s r A ≫
      pullback.fst _ _) ≫ φ) pullback.condition)).trans ?_
    rfl
  rw [evaluation, Category.assoc, lift_fst_assoc, ← MonoidalClosed.uncurry_natural_right, hsec,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left]
  simp only [toBase, Category.assoc]

/-- The ends and images of the two edges of a left module: the first keeps the added steps and
ends at the algebra, the second forgets them and ends at the object of `V`. -/
theorem evaluation_edges :
    evaluation q s r A ≫ snd _ _ ≫
        ((lift (arrowEnd V 0) (lift ((ihom (Δ[1] : SSet.{u})).map q) (arrowEnd V 1))) ⊗ₘ
          (lift (arrowEnd V 0) (lift ((ihom (Δ[1] : SSet.{u})).map q) (arrowEnd V 1)))) =
      lift
        (lift (evaluation q s r A ≫ fst _ _ ≫ r)
          (lift ((NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.keepSteps ()))
            (fst _ _ ≫ algebraFamily q A)))
        (lift (evaluation q s r A ≫ fst _ _ ≫ r)
          (lift ((NDelta.{u} 1 ◁ toBase q s r A) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
            (snd _ _ ≫ toAlgebra q s r A))) := by
  have hcond : leftModuleData.edges q s r A ≫
      (ihom (NDelta.{u} 1)).map (edgeSides q ⊗ₘ edgeSides q) =
        leftModuleData.toSections q s r A ≫ curry (stepSections.sides q s r A) :=
    pullback.condition
  have hcond' := congrArg uncurry hcond
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] at hcond'
  rw [evaluation, Category.assoc, lift_snd_assoc, Category.assoc, tensorHom_comp_tensorHom]
  refine (congrArg ((NDelta.{u} 1 ◁ (leftModuleVertices q s r A).ι) ≫ ·) hcond').trans ?_
  simp only [stepSections.sides, toBase, toAlgebra, leftModuleData.sections, comp_lift,
    Category.assoc, MonoidalClosed.uncurry_natural_left, whiskerLeft_comp, whiskerLeft_fst_assoc,
    whiskerLeft_snd_assoc, lift_fst_assoc]
  rfl

end leftModuleFamily

end InfinityCat
