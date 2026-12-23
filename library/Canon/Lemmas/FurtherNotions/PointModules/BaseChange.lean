import Canon.DerivedGeometry.ClosedSupport
import Canon.Lemmas.DerivedGeometry.DGModule.TransportBaseChange
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Pullback between affine prestacks is base change

A map of dg algebras `φ : R → S` gives a map of affine prestacks from `Spec S` to `Spec R`.  Sheaves
on an affine prestack are the modules over its algebra, by their values at the identity point, and
pullback along this map is base change along `φ`.  Its right adjoint is restriction of scalars.

## Main results

* `FurtherNotions.PointModules.exists_dgPointsEdge`
* `FurtherNotions.PointModules.areNaturallyEquivalent_pullback_spec`
* `FurtherNotions.PointModules.exists_isLeftAdjoint_pullback_spec`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  DerivedGeometry InfinityCat

namespace FurtherNotions.PointModules

/-- A functor that corresponds under equivalences to a left adjoint is one, and its right adjoint
corresponds to the right adjoint. -/
theorem exists_isLeftAdjoint_of_square {X Y C D : SSet.{u}} {hC : Quasicategory C}
    {hD : Quasicategory D} {P : X ⟶ Y} {a : X ⟶ C} {b : Y ⟶ D} (ha : IsEquivalence a)
    (hb : IsEquivalence b) {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction (C := ⟨C, hC⟩) (D := ⟨D, hD⟩) (InducedCategory.homMk F)
      (InducedCategory.homMk G)) (e : AreNaturallyEquivalent (P ≫ b) (a ≫ F)) :
    ∃ G' : Y ⟶ X, IsLeftAdjoint P G' ∧ AreNaturallyEquivalent (G' ≫ a) (b ≫ G) := by
  obtain ⟨G', ⟨adj'⟩, hG⟩ := exists_rightAdjoint_square (C := ⟨X, ha.1⟩) (D := ⟨Y, hb.1⟩)
    (InducedCategory.homMk P) adj (ΦC := InducedCategory.homMk a) (ΦD := InducedCategory.homMk b)
    ha hb e
  exact ⟨G'.hom, adj'.isLeftAdjoint, hG⟩

variable {k : Type u} [CommRing k]

/-- A map of animated algebras, as an edge of points from the identity. -/
theorem exists_edge_edgePoint {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    ∃ ε : SSet.Edge (Prestack.Spec.identityPoint A) (Prestack.Spec.edgePoint e),
      (Prestack.Spec A).proj.app _ ε.edge = e.edge := by
  have := animatedAlgebras.quasicategory k
  refine altSlice.exists_edge_of_cls_comp_constCls_eq (p := (SSet.const A : Δ[0] ⟶ _)) _ _
    (ι₀_constEdge e) (ι₁_constEdge e) e ?_
  exact (congrArg (· ≫ constCls Δ[0] e) (MapEdge.cls_fst (SSet.const A) (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _))).trans (Category.id_comp _)

/-- **The map of a map of dg algebras, on identity points**: the identity point of `Spec R` maps,
over `φ`, to the image of that of `Spec S`. -/
theorem exists_dgPointsEdge {R S : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge R S)
    {f : Prestack.Spec ((toAnimated k).app _ S) ⟶ Prestack.Spec ((toAnimated k).app _ R)}
    (hf : Prestack.IsMapOfAlgebraEdge (e.map (toAnimated k)) f) :
    ∃ ε : SSet.Edge (Prestack.Spec.dgIdentityPoint R)
        ((Prestack.dgPointsMap f).app _ (Prestack.Spec.dgIdentityPoint S)),
      (Prestack.dgPoints.algebra _).app _ ε.edge = e.edge := by
  obtain ⟨ε, hε⟩ := exists_edge_edgePoint (e.map (toAnimated k))
  refine ⟨⟨⟨(ε.edge, e.edge), hε⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (Prod.ext ε.src_eq e.src_eq)
  · exact Subtype.ext (Prod.ext (ε.tgt_eq.trans hf.symm) e.tgt_eq)

/-- The algebra of the identity point. -/
theorem algebra_dgIdentityPoint (R : (DGAlgebra k) _⦋0⦌) :
    (Prestack.dgPoints.algebra _).app _ (Prestack.Spec.dgIdentityPoint R) = R :=
  rfl

variable [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The value at the identity point, as a module over the algebra. -/
theorem pointValue_dgIdentityPoint (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Prestack.pointValue (algebra_dgIdentityPoint (algebraVertex R)) =
      Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)) := by
  refine (cancel_mono (moduleCategoryIncl R)).1 ((Prestack.pointValue_incl _).trans ?_)
  refine Eq.trans ?_ ((Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)).symm
  ext d z
  rfl

variable {φ : R.1 ⟶ S.1} {f : Prestack.Spec ((toAnimated k).app _ (algebraVertex S)) ⟶
    Prestack.Spec ((toAnimated k).app _ (algebraVertex R))}
  (hf : Prestack.IsMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k)) f)
include hf

/-- **Pullback between affine prestacks is base change**: the value at the identity point of a
pulled back sheaf is the base change, along the map of algebras, of the value of the sheaf. -/
theorem areNaturallyEquivalent_pullback_spec : AreNaturallyEquivalent
    (Prestack.underlyingPullback f ≫
      Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex S)))
    (Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)) ≫
      moduleCategoryBaseChange φ) := by
  obtain ⟨ε, hε⟩ := exists_dgPointsEdge (algebraEdge φ) hf
  have hy : (Prestack.dgPoints.algebra _).app _ ((Prestack.dgPointsMap f).app _
      (Prestack.Spec.dgIdentityPoint (algebraVertex S))) = algebraVertex S := rfl
  have h := Prestack.areNaturallyEquivalent_pointValue φ (algebra_dgIdentityPoint _) hy ε hε
  rw [← Prestack.underlyingPullback_comp_pointValue f (algebra_dgIdentityPoint _) rfl hy] at h
  exact (congrArg₂ (fun a b => AreNaturallyEquivalent (Prestack.underlyingPullback f ≫ a)
    (b ≫ moduleCategoryBaseChange φ)) (pointValue_dgIdentityPoint S)
      (pointValue_dgIdentityPoint R)).mp h

/-- **Pullback between affine prestacks has a right adjoint, restriction of scalars.** -/
theorem exists_isLeftAdjoint_pullback_spec :
    ∃ (G : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex S))) :
          SSet.{u + 1}) ⟶
        Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))))
      (G₁ : moduleCategory S ⟶ moduleCategory R),
      IsLeftAdjoint (Prestack.underlyingPullback f) G ∧
        DerivedGeometry.IsRestrictionOfScalars φ G₁ ∧
        AreNaturallyEquivalent
          (G ≫ Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)))
          (Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex S)) ≫
            G₁) := by
  obtain ⟨F, F₁, G₁, hF, hFm, hF₁, hG₁, hR, hS, ⟨adj⟩⟩ := exists_transport_restriction φ
  obtain ⟨-, -, hevR⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)
  obtain ⟨-, -, hevS⟩ :=
    SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex S)
  have h₁ : F₁ = InfinityCat.underlyingMap F hFm.1 :=
    (cancel_mono (underlying (modProj (algebraVertex S))).ι).1
      (hF₁.trans (InfinityCat.underlyingMap_ι F hFm.1).symm)
  have := hevS.2.1
  have e := (areNaturallyEquivalent_pullback_spec hf).trans
    ((areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm).symm.comp_left
      (Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R))))
  rw [← h₁] at e
  obtain ⟨G, hG⟩ := exists_isLeftAdjoint_of_square hevR hevS adj e
  exact ⟨G, G₁, hG.1, hG₁, hG.2⟩

end FurtherNotions.PointModules
