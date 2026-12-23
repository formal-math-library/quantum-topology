import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# Maps from an operadic nerve that differ at one family only

## Main results

* `FurtherTheory.GluedHomology.exists_ne_toNerve`: a functor from families to a category is changed
  at one family by an automorphism of its value there.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

namespace FurtherTheory.GluedHomology

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {D : Type (u + 1)} [Category.{0} D]

/-- Let `σ` be an automorphism of the value of a functor at a family `X` that changes the value of a
morphism from `X` to another family. Then some other map from the operadic nerve agrees with the map
of the functor on every simplicial subset that does not contain `X`. -/
theorem exists_ne_toNerve {G : Fam U hC ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G)
    {X Y : Fam U hC} (f : X ⟶ Y) (hXY : Y ≠ X) (σ : G.obj X ≅ G.obj X)
    (hσ : σ.hom ≫ G.map f ≠ G.map f) :
    ∃ F : OperadicNerve U hC ⟶ nerve D, F ≠ toNerve hG ∧
      ∀ A : (OperadicNerve U hC).Subcomplex, vertex X ∉ A.obj (op ⦋0⦌) →
        A.ι ≫ F = A.ι ≫ toNerve hG := by
  classical
  let e : ∀ Z, G.obj Z ≅ G.obj Z := Function.update (fun Z => Iso.refl (G.obj Z)) X σ.symm
  have he {Z W} (g : Z ⟶ W) (hW : W ≠ X) : (G.copyObj G.obj e).map g = (e Z).inv ≫ G.map g :=
    congrArg ((e Z).inv ≫ ·) ((congrArg (fun i : G.obj W ≅ G.obj W => G.map g ≫ i.hom)
      (Function.update_of_ne hW _ _)).trans (Category.comp_id _))
  have hG' : CoherentNerve.IsConstantOnEdges (G.copyObj G.obj e) := fun _ _ s =>
    congrArg (fun g => (e _).inv ≫ g ≫ (e _).hom) (hG s)
  refine ⟨toNerve hG', fun h => hσ ?_, fun A hA => hom_ext_of_app_one fun s => ?_⟩
  · have h' := (toNerve_app_edge hG' f).symm.trans
      ((congrArg (fun φ : OperadicNerve U hC ⟶ nerve D => φ.app _ (edge f)) h).trans
        (toNerve_app_edge hG f))
    refine Eq.trans ?_ ((he f hXY).symm.trans
      ((Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv h')))
    simp [e]
  · obtain ⟨Z, W, g, hg⟩ := exists_edge_eq s.1
    have hZ : Z ≠ X := fun h => hA (h ▸ δ_one_edge g ▸ hg ▸ ((A : SSet).δ 1 s).2)
    have hW : W ≠ X := fun h => hA (h ▸ δ_zero_edge g ▸ hg ▸ ((A : SSet).δ 0 s).2)
    change (toNerve hG').app _ s.1 = (toNerve hG).app _ s.1
    rw [hg, toNerve_app_edge, toNerve_app_edge, he g hW]
    exact congrArg ComposableArrows.mk₁ (show (e Z).inv ≫ G.map g = G.map g by simp [e, hZ])

end FurtherTheory.GluedHomology
