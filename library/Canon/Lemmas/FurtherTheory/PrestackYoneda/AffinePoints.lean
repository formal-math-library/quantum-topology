import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Restriction
import Canon.Lemmas.FurtherTheory.PrestackYoneda.SliceFibre
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.VertexRestriction
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The points of a prestack as maps from affine prestacks

The points of a prestack over an animated algebra `A` are the maps from `Spec A` to it, by the image
of the identity point.  This is the Yoneda lemma.  The points of `Spec A` over an algebra `B` are
the maps of algebras from `A` to `B`, and the identity point is the identity of `A`.

## Main results

* `DerivedGeometry.Prestack.Spec.exists_forall_trivialFibrations_sHom`
* `DerivedGeometry.Prestack.Spec.exists_trivialFibration_sHom`
* `DerivedGeometry.Prestack.Spec.exists_isIso_fibre`
* `DerivedGeometry.Prestack.Spec.exists_isIso_fibre_identityPoint`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat FurtherTheory.PrestackYoneda

namespace DerivedGeometry.Prestack.Spec

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- **The Yoneda lemma**: the spaces of maps from `Spec A` to prestacks are the spaces of their
points over `A`, by the image of the identity point, and composition with a map of prestacks is its
map on points. -/
theorem exists_forall_trivialFibrations_sHom :
    ∃ φ : ∀ Y : Prestack k, SimplicialCategory.sHom (Spec A) Y ⟶
        Limits.pullback Y.proj (SSet.const A : Δ[0] ⟶ animatedAlgebras k),
      (∀ Y, trivialFibrations (φ Y)) ∧
        (∀ (Y : Prestack k) (f : Spec A ⟶ Y),
          (φ Y ≫ pullback.fst _ _).app _ (SimplicialCategory.homEquiv' _ _ f) =
            (Hom.points f).app _ (identityPoint A)) ∧
        ∀ {Y Z : Prestack k} (f : Y ⟶ Z), eHomWhiskerLeft SSet (Spec A) f ≫ φ Z =
          φ Y ≫ pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const A) := by
  have hA : SSet.const (X := Δ[0]) (identityPoint A) ≫ (Spec A).proj = SSet.const A :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (proj_identityPoint A))
  refine ⟨fun Y => (overSHomIsoMapOver _ _).hom ≫
    mapOver.restrictVertex (Spec A).proj Y.proj _ hA, fun Y => ?_, fun Y f => ?_, fun {Y Z} f => ?_⟩
  · exact ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.cancel_left_of_respectsIso _ _).2
      (((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.cancel_right_of_respectsIso _ _).2
        (trivialFibrations_mapOver_precomp Y.property _
          (HomInitial.isStronglyInitial_identity A).leftAnodyne hA))
  · rw [Category.assoc, mapOver.restrictVertex_fst]
    rfl
  · refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, Category.assoc, mapOver.restrictVertex_fst,
      Limits.pullback.lift_fst]
    exact congrArg (fun t => (overSHomIsoMapOver (Spec A).obj Y.obj).hom ≫ t ≫ Hom.points f)
      (mapOver.restrictVertex_fst (Spec A).proj Y.proj _ hA).symm

/-- The space of maps from `Spec A` to a prestack is the space of its points over `A`, by the image
of the identity point. -/
theorem exists_trivialFibration_sHom (Y : Prestack k) :
    ∃ φ : SimplicialCategory.sHom (Spec A) Y ⟶
        pullback Y.proj (SSet.const A : Δ[0] ⟶ animatedAlgebras k),
      trivialFibrations φ ∧ ∀ f : Spec A ⟶ Y,
        (φ ≫ pullback.fst _ _).app _ (SimplicialCategory.homEquiv' _ _ f) =
          (Hom.points f).app _ (identityPoint A) :=
  let ⟨φ, h, h', _⟩ := exists_forall_trivialFibrations_sHom A
  ⟨φ Y, h Y, h' Y⟩

/-- The space of points of `Spec A` over `B` is the space of maps of algebras from `A` to `B`. -/
theorem exists_isIso_fibre (B : (animatedAlgebras k) _⦋0⦌) :
    ∃ θ : pullback (Spec A).proj (SSet.const B : Δ[0] ⟶ animatedAlgebras k) ⟶
      SSet.mapSpace (animatedAlgebras k) A B, IsIso θ :=
  exists_isIso_pullback_mapSpace A B

/-- The space of points of `Spec A` over `A` is the space of maps of algebras from `A` to `A`, by an
isomorphism that takes a point to its edge and so takes the identity point to the identity of `A`. -/
theorem exists_isIso_fibre_identityPoint :
    ∃ θ : pullback (Spec A).proj (SSet.const A : Δ[0] ⟶ animatedAlgebras k) ⟶
        SSet.mapSpace (animatedAlgebras k) A A, IsIso θ ∧
      (∀ v, (MapSpace.vertexEdge (θ.app _ v)).edge = SSet.yonedaEquiv (altSliceUnder.edge
        ((pullback.fst (Spec A).proj (SSet.const A : Δ[0] ⟶ animatedAlgebras k)).app _ v))) ∧
      ∀ v, (pullback.fst (Spec A).proj (SSet.const A : Δ[0] ⟶ animatedAlgebras k)).app _ v =
        identityPoint A → MapSpace.vertexEdge (θ.app _ v) = Edge.id A := by
  obtain ⟨θ, h, hθ⟩ := exists_isIso_pullback_mapSpace_edge A A
  refine ⟨θ, h, hθ, fun v hv => Edge.ext ((hθ v).trans ?_)⟩
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const_one A)
  refine (congrArg altSliceUnder.edge hv).trans ?_
  change _ ≫ _ ≫ SSet.const A = _
  rw [SSet.comp_const, SSet.comp_const]

end DerivedGeometry.Prestack.Spec
