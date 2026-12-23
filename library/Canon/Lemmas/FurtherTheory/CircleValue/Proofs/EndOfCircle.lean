/-
A value at the bounding circle as endomorphisms of the value at an arc.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.Arcs
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# The tensor product of the value at the bounding circle

A value `B` at the bounding circle is, with its tensor product, the category of endomorphisms under
composition of a 1-morphism `a` over the value at the mirrored arm, the identification with the
endomorphisms of the identity of `F(+)` being whiskering by `a`. Inserting such endomorphisms at a
unit `η` of an adjunction `c ⊣ a` identifies `B` linearly with the morphisms from the unit into
`w = a ∘ c`, which lies over the value at the bounding circle.

* `FurtherTheory.exists_endComparisons_of_isCircleValue`
* `FurtherTheory.exists_isEndCategory_of_isCircleValue`
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord HigherFusion TensorCat
open HigherFusion.PairingSpan BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherTheory

/-- An arrow in the component of the value of a theory in the part lies over the value of the
theory that it lifts. -/
theorem arrowLiesOver_of_π₀_mk_eq {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ C}
    (hι : IsFullyDualizablePart ι) {a b : (D.obj (1 : ℕ)).Obj}
    {f : ((D.obj (1 : ℕ)).homSpace a b).Obj} {z : ((D.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hf : SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) a b) f) = SSet.π₀.mk z)
    (hz : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op arrowLevel)).app (op ⦋0⦌) z) =
      SSet.π₀.mk p) :
    ArrowLiesOver ι f p := by
  have kC : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op arrowLevel)) := (hι.1.2 (1 : ℕ)).2.1 _
  refine isEquivalentObj_of_nonempty_edge ((C.obj (1 : ℕ)).curry _⦋1⦌) ?_
  exact nonempty_edge_of_π₀_mk_eq ((C.obj (1 : ℕ)).obj (op arrowLevel))
    ((Bridge.π₀_mk_app_eq ((ι.app (1 : ℕ)).app (op arrowLevel)) hf).trans hz)

set_option maxHeartbeats 400000 in
-- elaboration unfolds the levels of the mapping objects
/-- In the fully dualizable part, near the values of a theory at the two arcs of the bounding
circle are adjoint 1-morphisms with a witness of their composite over the value at the circle and
a unit at which insertion is an equivalence. -/
theorem exists_arcs {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ C}
    (hι : IsFullyDualizablePart ι) (hD : IsSymmetricMonoidalComplete D) {x : (D.obj (1 : ℕ)).Obj}
    (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    (hx : LiesOver ι x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    ∃ (T : (D.obj (2 : ℕ)).Obj) (O : (D.obj (0 : ℕ)).Obj)
      (c : ((D.obj (1 : ℕ)).homSpace (unitObj O) (foldObj T)).Obj)
      (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
      (w : ((D.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).Obj)
      (τ : (arrowSpan (n := 0) (hD.2 (1 : ℕ)) (unitObj O) (foldObj T) (unitObj O)).Point c a w)
      (η : hoCat (((D.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).homSpace
        ((D.obj (1 : ℕ)).idHom (unitObj O)) w)),
      CobordismLow.DimensionOne.IsUniversalArrow (LevelTheory.baseTheory D)
          (LevelTheory.baseHom T O a) ∧
        CobordismLow.IsDualizable (LevelTheory.isSymmetricMonoidalComplete_baseTheory D hD).1
          ((hoCat.map ((LevelTheory.baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
            (hoCat.mk (LevelTheory.baseObj (D.obj (2 : ℕ)) T))).as ∧
        LiesOver ι (secondPart T) ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
        IsUnitObj D (unitObj O) ∧
        ArrowLiesOver ι a ((symmMonoidalFun.evalAt C (op _) Arm.mirrorArcCell).app (op ⦋0⦌) F) ∧
        ArrowLiesOver ι w ((symmMonoidalFun.evalAt C (op _) boundingCircle).app (op ⦋0⦌) F) ∧
        IsUnitArrow (n := 0) (hD.2 (1 : ℕ)) τ η ∧
        (insertion (n := 0) (hD.2 (1 : ℕ)) τ η).IsEquivalence := by
  obtain ⟨Z, hZ, hval⟩ := Arm.exists_partTheory hι F hx
  refine (exists_arcs_theory hD Z).elim fun T q => q.elim fun O q => q.elim fun c q =>
    q.elim fun a q => q.elim fun w q => q.elim fun τ q => q.elim fun η h => ?_
  exact ⟨T, O, c, a, w, τ, η, h.1, h.2.1,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (hι.1.2 _)
      (IsEquivalentObj.map (ι.app (1 : ℕ))
        (isEquivalentObj_trans_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) h.2.2.1 hZ)) hx,
    Arm.isUnitObj_of_π₀_mk_boundingCircle hD Z h.2.2.2.2.1,
    arrowLiesOver_of_π₀_mk_eq hι h.2.2.2.1 (hval _ Arm.mirrorArcCell),
    arrowLiesOver_of_π₀_mk_eq hι h.2.2.2.2.1 (hval _ boundingCircle), h.2.2.2.2.2⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

set_option maxHeartbeats 1000000 in
-- elaboration unfolds the levels of the mapping objects
/-- **The braided category of a circle value is, with its tensor product, the endomorphisms under
composition of the value at an arc, and linearly the morphisms from the unit into the value at the
circle by insertion at the unit of the adjunction of the two arcs.** -/
theorem exists_endComparisons_of_isCircleValue
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (h : E.IsCircleValue F B) :
    ∃ (T : (E.part.obj (2 : ℕ)).Obj) (O : (E.part.obj (0 : ℕ)).Obj)
      (c : ((E.part.obj (1 : ℕ)).homSpace (unitObj O) (foldObj T)).Obj)
      (a : ((E.part.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
      (w : ((E.part.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).Obj)
      (τ : (arrowSpan (n := 0) (E.part_complete.2 (1 : ℕ)) (unitObj O) (foldObj T)
        (unitObj O)).Point c a w)
      (η : hoCat (((E.part.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).homSpace
        ((E.part.obj (1 : ℕ)).idHom (unitObj O)) w)),
      E.IsObjLift (secondPart T) ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
      IsUnitObj E.part (unitObj O) ∧
      E.IsArrowLift a ((symmMonoidalFun.evalAt C (op _) Arm.mirrorArcCell).app (op ⦋0⦌) F) ∧
      E.IsArrowLift w ((symmMonoidalFun.evalAt C (op _) boundingCircle).app (op ⦋0⦌) F) ∧
      IsUnitArrow (n := 0) (E.part_complete.2 (1 : ℕ)) τ η ∧
      ∃ (l : LoopComparisons (E.part.obj (1 : ℕ)) (secondPart T) B)
        (d : EndComparisons ((E.part.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)) a B)
        (j : (whiskerApex a).Obj)
        (hj : objMap (whiskerTarget a) j = (E.part.obj (1 : ℕ)).idHom (secondPart T))
        (hja : objMap (whiskerComposite a) j = a),
        E.PreservesScalarMultiples l.realize ∧ E.PreservesScalarMultiples d.realize ∧
        Nonempty (hoCat.map (homSpaceMapOfEq (whiskerComposite a) hja hja) ⋙ d.realize ≅
          hoCat.map (homSpaceMapOfEq (whiskerTarget a) hj hj) ⋙ l.realize) ∧
        ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace (unitObj O) (unitObj O)).homSpace
            ((E.part.obj (1 : ℕ)).idHom (unitObj O)) w) ⥤ B,
          G.IsEquivalence ∧ E.PreservesScalarMultiples G ∧
          Nonempty (insertion (n := 0) (E.part_complete.2 (1 : ℕ)) τ η ⋙ G ≅ d.realize) := by
  have hD := E.part_complete
  refine (E.exists_isObjLift_evalPoint F).elim fun x hx => ?_
  refine (exists_arcs E.isPart hD F hx).elim fun T q => q.elim fun O q => q.elim fun c q =>
    q.elim fun a q => q.elim fun w q => q.elim fun τ q => q.elim fun η h₀ => ?_
  refine (h.isLoopCategory h₀.2.2.1).elim fun l hl => ?_
  refine (exists_endComparisons_whisker hD a h₀.1 h₀.2.1 l.toEndComparisons).elim fun jj q =>
    q.elim fun hj q => q.elim fun hja q => q.elim fun d h₁ => h₁.1.elim fun i => h₁.2.elim
      fun W h₂ => h₂.2.1.elim fun iW => ?_
  have := h₂.1
  have hdl : E.PreservesScalarMultiples d.realize := by
    rintro z g g' r r' ⟨b, φ, hφ, hm⟩
    have hm' : IsUnitMultiple φ (W.inv.map r) (W.inv.map r') :=
      IsUnitMultiple.inv_map hD W (fun {_ _ _ _} K => h₂.2.2 φ _ _ K) hm
    let e : d.realize ≅ W.inv ⋙ l.realize :=
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight W.asEquivalence.counitIso.symm d.realize ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft W.inv iW
    rw [← NatIso.naturality_2 e r, ← NatIso.naturality_2 e r', Functor.comp_map,
      Functor.comp_map, hl z _ _ ⟨b, φ, hφ, hm'⟩, Linear.smul_comp, Linear.comp_smul]
  let I := insertion (n := 0) (hD.2 (1 : ℕ)) τ η
  have : I.IsEquivalence := h₀.2.2.2.2.2.2.2
  have := d.isEquivalence
  refine ⟨T, O, c, a, w, τ, η, h₀.2.2.1, h₀.2.2.2.1, h₀.2.2.2.2.1, h₀.2.2.2.2.2.1,
    h₀.2.2.2.2.2.2.1, l, d, jj, hj, hja, hl, hdl, ⟨i⟩, I.inv ⋙ d.realize,
    inferInstance, ?_, ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight I.asEquivalence.unitIso.symm d.realize ≪≫ Functor.leftUnitor _⟩⟩
  rintro z g g' r r' ⟨b, φ, hφ, hm⟩
  simp only [Functor.comp_map]
  refine hdl z _ _ ⟨b, φ, hφ, IsUnitMultiple.inv_map hD I (fun {_ _} {r r'} K => ?_) hm⟩
  have hR := respectsComposition_isUnitMultiple hD φ
  exact hR.left η _ _ (hR.whisker τ τ _ r r' K)

/-- A value with bilinear tensor product is the category of endomorphisms of an arrow over the
value at the mirrored arm, composition being the tensor product. -/
theorem exists_isEndCategory_of_isCircleValue [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (h : E.IsCircleValue F B) :
    ∃ (p u : (E.part.obj (1 : ℕ)).Obj) (a : ((E.part.obj (1 : ℕ)).homSpace p u).Obj),
      IsUnitObj E.part u ∧
      E.IsArrowLift a ((symmMonoidalFun.evalAt C (op _) Arm.mirrorArcCell).app (op ⦋0⦌) F) ∧
      E.IsEndCategory B a :=
  (exists_endComparisons_of_isCircleValue E h).elim fun _ q => q.elim fun _ q =>
    q.elim fun _ q => q.elim fun a q => q.elim fun _ q => q.elim fun _ q => q.elim fun _ q =>
      q.2.2.2.2.2.elim fun _ r => r.elim fun d r => r.elim fun _ r => r.elim fun _ r =>
        r.elim fun _ r => ⟨_, _, a, q.2.1, q.2.2.1,
          (FurtherNotions.EndAlgebra.isEndCategory_iff E).2 ⟨d, r.2.1⟩⟩

end FurtherTheory

end
