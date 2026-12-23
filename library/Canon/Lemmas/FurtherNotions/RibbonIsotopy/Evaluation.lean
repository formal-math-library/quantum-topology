/-
The evaluation functor of Reshetikhin and Turaev takes one value on ribbon diagrams that can be
deformed into each other.
-/
import Canon.Lemmas.RibbonGraph.Eval.RibbonFunctor
import Canon.Lemmas.RibbonGraph.EvalLaws.ElementaryGraph
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.RibbonGraph.ElementaryGraph
import Canon.RibbonGraph.Hom

/-!
# The evaluation functor and isotopy of ribbon graphs

The theorem of Reshetikhin and Turaev gives a ribbon functor from the category of coloured ribbon
diagrams over the square, `RibbonGraphB.RibbonCat`, to the category of the colours. The points of an
object are moved to the centre line of the square, and a diagram between centred objects is sent to
its value. Diagrams that can be deformed into each other through ribbon diagrams are one morphism of
the category, so the functor takes one value on them.

## Main results

* `FurtherNotions.RibbonIsotopy.evaluation`: the evaluation functor.
* `FurtherNotions.RibbonIsotopy.evaluation_map_eq_of_isDeformableTo`: it takes one value on diagrams
  that can be deformed into each other.
* `FurtherNotions.RibbonIsotopy.exists_invariant_ribbon_functor_eval`: the theorem of Reshetikhin and
  Turaev with this invariance.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe w v u

noncomputable section

namespace FurtherNotions.RibbonIsotopy

section Evaluation

variable (k : Type w) [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- The evaluation functor of Reshetikhin and Turaev on the category of ribbon diagrams: the points
of an object are moved to the centre line, and a diagram between centred objects is sent to its
value. -/
abbrev evaluation : RibbonCat k V ⥤ V :=
  RibbonCat.centringFunctor k V ⋙ (isCentredEvaluation_presentedVal hθ).functor k

/-- The evaluation functor takes one value on ribbon diagrams that can be deformed into each
other. -/
theorem evaluation_map_eq_of_isDeformableTo (A B : RibbonCat k V) {D D' : Diagram A B}
    (h : D.IsDeformableTo D') :
    (evaluation k hθ).map (D.hom k) = (evaluation k hθ).map (D'.hom k) :=
  congrArg ((evaluation k hθ).map (X := A) (Y := B)) (Diagram.toHom_eq_of_isomorphic k h.isomorphic)

/-- The evaluation functor sends an object to the tensor product of the colours, or duals of
colours, of its points. -/
theorem evaluation_obj (A : RibbonCat k V) : (evaluation k hθ).obj A = Boundary.evalObj A :=
  congrArg tensorList (RibbonCat.centring k A).points

/-- The evaluation functor is surjective on objects. -/
theorem surjective_evaluation_obj : Function.Surjective (evaluation k hθ).obj := fun X =>
  ⟨Boundary.point (1 / 2, 1 / 2) half_mem_openSquare X true, (evaluation_obj k hθ _).trans
    (Boundary.evalObj_of_pts_eq_singleton (a := ((1 / 2, 1 / 2), (1, 0), X, true)) rfl rfl)⟩

/-- The evaluation functor sends an elementary ribbon graph, whose coupon has one ribbon on each
base, to the colour of the coupon. -/
theorem arrow_evaluation_map {A B : Boundary V} {D : Diagram A B} {c : Fin D.graph.coupons}
    {r r' : Fin D.graph.ribbons} (hD : D.IsElementaryGraph c) (hr : D.graph.dir r = true)
    (hr' : D.graph.dir r' = true) (hb : D.graph.legs c false = [(r, true)])
    (ht : D.graph.legs c true = [(r', false)]) :
    Arrow.mk ((evaluation k hθ).map (D.hom k)) = Arrow.mk (D.colouring.coupon c) := by
  obtain ⟨a1, a2, a7, a8, x₀, hs, hp⟩ := hD.two_ribbons hb ht
  exact (isCentredEvaluation_presentedVal hθ).arrow_evalHom_planar k A B D c r r' a1 a2 hr hr' hb
    ht a7 a8 x₀ hs hp

variable [MonoidalLinear k V]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory RibbonCat.centringFunctorBraided IsCentredEvaluation.functorBraided

/-- The evaluation functor is braided monoidal. -/
abbrev braidedEvaluation : (evaluation k hθ).Braided := inferInstance

/-- The evaluation functor is a ribbon functor. -/
theorem isRibbonFunctor_evaluation :
    TensorCat.IsRibbonFunctor (evaluation k hθ) (RibbonCat.twistIso k V) θ := by
  refine ⟨RibbonCat.isRibbon_twistIso k V, hθ, fun A => ?_⟩
  have e : (RibbonCat.centringFunctor k V).map ((RibbonCat.twistIso k V).hom.app A) =
      (RibbonCat.centredTwist k V).hom.app ((RibbonCat.centringFunctor k V).obj A) := by
    refine ObjectProperty.hom_ext _ ?_
    have hn : (RibbonCat.centring k A).iso.hom ≫
        (RibbonCat.twistIso k V).hom.app (RibbonCat.centring k A).obj =
        (RibbonCat.twistIso k V).hom.app A ≫ (RibbonCat.centring k A).iso.hom :=
      (RibbonCat.twistIso k V).hom.naturality (RibbonCat.centring k A).iso.hom
    show (RibbonCat.centring k A).iso.inv ≫ (RibbonCat.twistIso k V).hom.app A ≫
        (RibbonCat.centring k A).iso.hom =
      (RibbonCat.twistIso k V).hom.app (RibbonCat.centring k A).obj
    rw [← hn, Iso.inv_hom_id_assoc]
  exact (congrArg ((isCentredEvaluation_presentedVal hθ).functor k).map e).trans
    ((isCentredEvaluation_presentedVal hθ).functor_map_twist k hθ.1 _)

/-- The evaluation functor is full. -/
theorem full_evaluation : (evaluation k hθ).Full := by
  have := (isCentredEvaluation_presentedVal hθ).functor_full k
  infer_instance

end Evaluation

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory RibbonCat.centringFunctorBraided IsCentredEvaluation.functorBraided

/-- **The functor of the theorem of Reshetikhin and Turaev takes one value on isotopic ribbon
graphs.** This functor, with all the properties that the theorem gives it, sends two coloured ribbon
diagrams to the same morphism whenever they can be deformed into each other through ribbon diagrams
with fixed ends, a deformation in which ribbons may slide along the bases of the coupons and the
squares of the coupons may be parametrised anew. -/
theorem exists_invariant_ribbon_functor_eval (k : Type w) [CommRing k] (V : Type u)
    [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V]
    [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (hθ : TensorCat.IsRibbon θ) :
    ∃ (M : MonoidalCategory (RibbonCat k V)) (Br : BraidedCategory (RibbonCat k V))
      (Rg : RightRigidCategory (RibbonCat k V)) (ϑ : 𝟭 (RibbonCat k V) ≅ 𝟭 (RibbonCat k V)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ TensorCat.IsRibbon ϑ ∧
      ∃ (F : RibbonCat k V ⥤ V) (_ : F.Braided) (_ : F.Additive), F.Linear k ∧
        TensorCat.IsRibbonFunctor F ϑ θ ∧ F.Full ∧ Function.Surjective F.obj ∧
        (∀ (A : RibbonCat k V) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool),
          Boundary.pts A = {a} → a.2.2.2 = true → F.obj A = a.2.2.1) ∧
        (∀ (A B : RibbonCat k V) (D : Diagram A B) (c : Fin D.graph.coupons)
          (r r' : Fin D.graph.ribbons), D.IsElementaryGraph c →
          D.graph.dir r = true → D.graph.dir r' = true →
          D.graph.legs c false = [(r, true)] → D.graph.legs c true = [(r', false)] →
          Arrow.mk (F.map (D.hom k)) = Arrow.mk (D.colouring.coupon c)) ∧
        ∀ (A B : RibbonCat k V) (D D' : Diagram A B), D.IsDeformableTo D' →
          F.map (D.hom k) = F.map (D'.hom k) := by
  refine ⟨RibbonCat.monoidalCategory k V, RibbonCat.braidedCategory k V,
    RibbonCat.rightRigidCategory k V, RibbonCat.twistIso k V, RibbonCat.isCrossingTwist k V,
    RibbonCat.isRibbon_twistIso k V, evaluation k hθ, inferInstance, inferInstance, inferInstance,
    isRibbonFunctor_evaluation k hθ, full_evaluation k hθ, surjective_evaluation_obj k hθ,
    fun A a hA ha => (evaluation_obj k hθ A).trans (Boundary.evalObj_of_pts_eq_singleton hA ha),
    fun A B D c r r' hD hr hr' hb ht => arrow_evaluation_map k hθ hD hr hr' hb ht,
    fun A B D D' h => evaluation_map_eq_of_isDeformableTo k hθ A B h⟩

end FurtherNotions.RibbonIsotopy
