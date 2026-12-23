/-
The values of foams split if the pairs of coloured systems do.
-/
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FoamPairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Independence
import Canon.FurtherTheorems.GeneralisedOrbifolds.GraphTheory

/-!
# The values of foams split

The value of a foam and the map of its graph are, up to maps at the ends, a pair of the class of the
bordism.  So a splitting of these pairs is one of the values of the foams.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.FoamMaps.mem_bordismPairs`: the pair of a foam.
* `FurtherTheorems.GeneralisedOrbifolds.FoamMaps.exists_retracts`: the splitting.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject DGGPR MonoidalCategory FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

/-- **The value of a foam and the map of its graph are a pair of the class of the bordism**, up to
maps at the ends. -/
theorem FoamMaps.mem_bordismPairs (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple)
    (hθ' : TensorCat.IsModular k (orbifoldTwist D))
    (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) {Z : RTTheory k θ r}
    {Z' : RTTheory k (orbifoldTwist D) r'} (F : FoamMaps Z Z')
    {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') (G : Skeleton S)
    (G' : Skeleton S') (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
    (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB)
    (hΓ : IsFoamification (orbifoldTwist D) laxForget M t Γ) :
    (F.drop G ≫ (D.volumeFactor t • Z.map
        (⟨M.toBordismB, Γ, M.weight⟩ : DecoratedCobordism G.surface G'.surface)) ≫ F.add G',
      (F.iso G).hom ≫ Z'.map M ≫ (F.iso G').inv) ∈
        bordismPairs Z Z' (BordismB.Hom.mk M.toBordismB) G.coloured G'.coloured :=
  strandPairs_subset_bordismPairs hθ hr hD hθ' hr' Z Z' (isOriented_orbifoldSystem t)
    (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _) (freeFaces_orbifoldSystem t) _
    (F.mem_strandPairs M G G' t Γ hΓ)

/-- **The values of foams split through the second theory**, if the pairs of bordisms do. -/
theorem FoamMaps.exists_retracts (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple)
    (hθ' : TensorCat.IsModular k (orbifoldTwist D))
    (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) {Z : RTTheory k θ r}
    {Z' : RTTheory k (orbifoldTwist D) r'} (F : FoamMaps Z Z')
    (hfoam : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
      (G : Skeleton S) (G' : Skeleton S'),
      ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
        (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
        IsFoamification (orbifoldTwist D) laxForget M t Γ)
    (proj : ∀ {M : BordismB.ClosedOrientedManifold 2} (a : ColouredSurface D.CrossingObject M),
      Z.obj (strandSurface D a.marked) ⟶ Z'.obj a.marked)
    (incl : ∀ {M : BordismB.ClosedOrientedManifold 2} (a : ColouredSurface D.CrossingObject M),
      Z'.obj a.marked ⟶ Z.obj (strandSurface D a.marked))
    (hip : ∀ {M : BordismB.ClosedOrientedManifold 2} (a : ColouredSurface D.CrossingObject M),
      incl a ≫ proj a = 𝟙 _)
    (hp : ∀ {M N : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N}
      (a : ColouredSurface D.CrossingObject M) (b : ColouredSurface D.CrossingObject N),
      ∀ p ∈ bordismPairs Z Z' f a b,
        p.1 ≫ proj b = proj a ≫ p.2 ∧ proj a ≫ incl a ≫ p.1 = p.1) :
    ∃ (P : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z.obj G.surface ⟶ Z'.obj S)
      (J : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), Z'.obj S ⟶ Z.obj G.surface),
      (∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), J G ≫ P G = 𝟙 _) ∧
      ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
        (G : Skeleton S) (G' : Skeleton S'), ForFoams (orbifoldTwist D) laxForget Z.map M G G'
          fun Ψ => Ψ ≫ P G' = P G ≫ Z'.map M ∧ P G ≫ J G ≫ Ψ = Ψ := by
  -- the projection absorbs the maps at the ends
  have habs : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S),
      F.drop G ≫ F.add G ≫ proj G.coloured = proj G.coloured := fun {S} G => by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
    obtain ⟨t, Γ, hΓ⟩ := hfoam I G G
    have h := (hp _ _ _ (F.mem_bordismPairs hθ hr hD hθ' hr' I G G t Γ hΓ)).1
    have hid : Z'.map I = 𝟙 (Z'.obj S) := Z'.isGraphTQFT.1.map_id S I hI
    dsimp only at h
    rw [hid, Category.id_comp, Iso.hom_inv_id, Category.comp_id] at h
    rw [← h, Category.assoc, reassoc_of% F.add_drop G]
  refine ⟨fun {S} G => F.add G ≫ proj G.coloured ≫ (F.iso G).hom,
    fun {S} G => (F.iso G).inv ≫ incl G.coloured ≫ F.drop G, fun {S} G => ?_,
    fun {S S'} M G G' t Γ hΓ => ?_⟩
  · simp only [Category.assoc]
    rw [reassoc_of% habs G, reassoc_of% hip G.coloured, Iso.inv_hom_id]
  · obtain ⟨h₁, h₂⟩ := hp _ _ _ (F.mem_bordismPairs hθ hr hD hθ' hr' M G G' t Γ hΓ)
    dsimp only at h₁ h₂ ⊢
    generalize (D.volumeFactor t • Z.map
      (⟨M.toBordismB, Γ, M.weight⟩ : DecoratedCobordism G.surface G'.surface)) = Ψ at h₁ h₂ ⊢
    constructor
    · have h := congrArg (fun f => F.add G ≫ f ≫ (F.iso G').hom) h₁
      simpa [reassoc_of% F.add_drop G] using h
    · have h := congrArg (fun f => F.add G ≫ f ≫ F.drop G') h₂
      simpa [reassoc_of% F.add_drop G, F.add_drop G'] using h

end FurtherTheorems.GeneralisedOrbifolds

end
