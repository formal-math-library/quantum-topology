import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction

/-!
# Pullback intertwines the actions of the centres

A map of prestacks in groupoids that takes an element of the centre of the source to one of the
centre of the target intertwines, by pullback of crystals, their actions.

## Main results

* `LanglandsSpectral.underlyingPullback_actEdge`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (β : X.baseCenter) (γ : Y.baseCenter)
  (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))

include h in
/-- Moving by the centre commutes with a map that intertwines two elements. -/
theorem centreMove_comp {d : SimplexCategoryᵒᵖ} (f : op ⦋1⦌ ⟶ d) (x : X.points.obj d) :
    (ClassicalPrestack.pointsMap F).app d
        (X.centreMove ((nerve (SingleObj X.baseCenter)).map f
          (MonoidAction.elementEdge β).edge) x) =
      Y.centreMove ((nerve (SingleObj Y.baseCenter)).map f (MonoidAction.elementEdge γ).edge)
        ((ClassicalPrestack.pointsMap F).app d x) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j u => heq_of_eq ?_
  let x' : Fin (d.unop.len + 1) ⥤ X.obj := x
  let s := SimplexCategory.toCat.map f.unop
  let u' := s.toFunctor.map u
  change F.map (((nerve.edgeMk (C := SingleObj X.baseCenter) (x := SingleObj.star _)
      (y := SingleObj.star _) β).edge.map u' : X.baseCenter).1.app (x'.obj i) ≫ x'.map u) =
    ((nerve.edgeMk (C := SingleObj Y.baseCenter) (x := SingleObj.star _)
      (y := SingleObj.star _) γ).edge.map u' : Y.baseCenter).1.app (F.obj (x'.obj i)) ≫
        F.map (x'.map u)
  rw [F.map_comp]
  refine congrArg (· ≫ F.map (x'.map u)) ?_
  have key : ∀ (a b : Fin 2) (v : a ⟶ b),
      F.map ((((nerve.edgeMk (C := SingleObj X.baseCenter) (x := SingleObj.star _)
        (y := SingleObj.star _) β).edge : Fin 2 ⥤ SingleObj X.baseCenter).map v :
          X.baseCenter).1.app (x'.obj i)) =
        (((nerve.edgeMk (C := SingleObj Y.baseCenter) (x := SingleObj.star _)
          (y := SingleObj.star _) γ).edge : Fin 2 ⥤ SingleObj Y.baseCenter).map v :
            Y.baseCenter).1.app (F.obj (x'.obj i)) := fun a b v =>
    match a, b, v with
    | 0, 0, _ => F.map_id _
    | 0, 1, _ => h _
    | 1, 0, v => absurd (leOfHom v) (by decide)
    | 1, 1, _ => F.map_id _
  exact key _ _ u'

variable [Algebra ℚ k]

include h in
/-- **Pullback intertwines the actions** of intertwined elements of the centres. -/
theorem underlyingPullback_actEdge (N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)).app _
        (MonoidAction.actEdge Y.centreAction Y.lift_basePoint_centreAction γ N).edge =
      (MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F)).app _ N)).edge := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.HomObj.ext
  funext m f
  ext z
  refine congrArg (fun y => N.1.1.1.app m _ y) (Subtype.ext (Prod.ext (Subtype.ext
    (Prod.ext ?_ rfl)) rfl))
  exact (centreMove_comp F β γ h f _).symm

end LanglandsSpectral
