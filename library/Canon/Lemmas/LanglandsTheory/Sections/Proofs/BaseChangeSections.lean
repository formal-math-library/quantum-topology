import Canon.LanglandsStatement.GlobalNode
import Canon.Lemmas.LanglandsTheory.Sections.Assembly
import Canon.Lemmas.LanglandsTheory.Sections.BaseChangeScalars
import Canon.Lemmas.LanglandsTheory.Sections.CounitSquares
import Canon.Lemmas.LanglandsTheory.Sections.ModuleFamily
import Canon.Lemmas.LanglandsTheory.Sections.Proofs.ColourAdjunction
import Canon.Lemmas.LanglandsTheory.Sections.SquareTriangles

/-!
# Base change for global sections

For a perfect stack of local systems, final arrows from values of pullback from the point take
coCartesian edges of sheaves without points to coCartesian edges of complexes.  At a scalar output
the two families agree; at the module output the edge is the pulled-back side of a square of
counits, compared with a coCartesian edge by the projection formula.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4;
Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.10.

## Main results

* `LanglandsTheory.Sections.hasSectionsBaseChange`: base change.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)

noncomputable section

namespace LanglandsTheory.Sections

/-- An operation between tuples without points, with the module as output, receives an arrow from
the identity of the module without labels. -/
theorem nonempty_moduleIdentity_hom (ρ : HeckeOperation.{u})
    (hX : ρ.src.points.index.card = 0) (hY : ρ.tgt.points.index.card = 0) (hs : ρ.tgt.size = 0)
    (hr : ρ.root = modulePosition ρ.tgt) : Nonempty (moduleIdentity.{u} ⟶ ρ) :=
  ⟨{  pre := withoutPointsHom rfl hX rfl fun a => a.elim0
      post := withoutPointsHom hY rfl hs fun _ => none
      fac := eq_id_of_moduleObject _
      map_root := by
        rw [hr]
        exact ModuleOperation.positionsMap_modulePosition _ }⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Base change for global sections** on a perfect stack of local systems. -/
theorem hasSectionsBaseChange (hY : (localSystems X W).IsPerfectArtinStack) :
    HasSectionsBaseChange X W := by
  intro σ hσ hfin e he
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin _
  have := hm.1.1
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hm
  have hiM : InnerFibration (correspondenceFamily.proj (pointOperations k) (pointAlgebras k)
      (moduleFamilyProj k)) := (isCoCartesianFibration_pointFamily k).1
  have hiN : InnerFibration (correspondenceFamily.proj (dgOperations X W) (dgAlgebrasOf X W)
      (moduleFamilyProj k)) := (SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  have hqM : Quasicategory (correspondenceFamily (pointOperations k) (pointAlgebras k)
      (moduleFamilyProj k)) := quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  have hqN : Quasicategory (correspondenceFamily (dgOperations X W) (dgAlgebrasOf X W)
      (moduleFamilyProj k)) := quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  have : Quasicategory (pointFamily k) := hqM
  have : Quasicategory (spectralFamily X W) := hqN
  have : IsIso (lift (pointOperations k) (pointAlgebras k)) :=
    inferInstanceAs (IsIso (pointPairsIso k).hom)
  -- the square
  let τ := SSet.yonedaEquiv.symm e ≫ σ
  have hτ : τ.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = σ.app _ e := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have he' : (vertArrows.π₁ (toScalarBase X W) (pointFamily.toLocalSystems X W) (𝟙 _)).app _
      (σ.app _ e) = e.1 := ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) e
  obtain ⟨tA, tB, htA, htB, hεA, hdiag, hlast, hfin₀, hfin₁⟩ :=
    exists_counitTriangles τ (π := spectralFamily.proj X W) (ρ := scalarBaseProj k)
      (pullback.lift_snd _ _ _) fun v => hfin _
  rw [← hτ] at he'
  let ε : (correspondenceFamily (pointOperations k) (pointAlgebras k) (moduleFamilyProj k)) _⦋1⦌ :=
    (vertArrows.π₀ (toScalarBase X W) (pointFamily.toLocalSystems X W) (𝟙 _)).app _
      (τ.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
  suffices IsCoCartesianEdge (pointFamily.proj k) ε from
    (congrArg (fun z => IsCoCartesianEdge (pointFamily.proj k)
      ((vertArrows.π₀ (toScalarBase X W) (pointFamily.toLocalSystems X W) (𝟙 _)).app _ z))
      hτ).mp this
  -- the ends of the arrows agree on the operators and on scalars
  have hover : ∀ {T : SSet.{u + 1}} (f : scalarBase k ⟶ T) (g : spectralFamily X W ⟶ T),
      toScalarBase X W ≫ f = g →
        vertArrows.π₁ (toScalarBase X W) (pointFamily.toLocalSystems X W) (𝟙 _) ≫ g =
          vertArrows.π₀ _ _ _ ≫ pointFamily.toLocalSystems X W ≫ g := by
    rintro T f _ rfl
    have h := vertArrows.π₁_comp_eq (q := toScalarBase X W)
      (f₀ := pointFamily.toLocalSystems X W) (f₁ := 𝟙 (spectralFamily X W))
    exact (congrArg (_ ≫ ·) ((Category.id_comp _).symm.trans (Category.assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  -- the objects have no points
  have hpt : ∀ i : Fin 2, (ε.1.obj i).points.index.card = 0 ∧ (ε.1.obj i).size = 0 := by
    intro i
    have h := e.2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    have hc : (spectralFamily.proj X W).app _ e.1 = ε.1 := by
      rw [← he']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (hover (scalarBaseProj k) _ (pullback.lift_snd _ _ _)) _) _
    have h' : IsWithoutPoints ((nerve HeckeActionOperad.{u + 1}).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ((spectralFamily.proj X W).app _ e.1)) :=
      NatTrans.naturality_apply (spectralFamily.proj X W) _ e.1 ▸ h
    rw [hc] at h'
    exact h'
  refine isCoCartesianEdge_of_advancePoints (leftFibrations_pointPairs k)
    (liftsAlongOutputs_pointPairs k) hm.1 hpart (e := ε) fun r v => ?_
  have hval : ∀ a, IsCoCartesianEdge (moduleFamilyProj k) (e.1.2.1.app _ a) :=
    isCoCartesianEdge_values_of_isCoCartesianEdge hm
      (SpectralFibration.leftFibrations_dgPointsOver X W)
      (SpectralFibration.liftsAlongOutputs_localSystemPoints X W) hpart he
  rcases eq_modulePosition_or_scalar (hpt 1).1 r with hr | ⟨b, rfl⟩
  · -- the module output
    subst hr
    obtain ⟨Γ, adj, hproj⟩ := exists_colourGlobalSections hm hY
    obtain ⟨P, hP⟩ := exists_localSystemFamily X W
    obtain ⟨u⟩ := nonempty_moduleIdentity_hom
      ((SubOperation.toOperation ε.1).obj (inputPart ε.1 (modulePosition (ε.1.obj 1))))
      (hpt 0).1 (hpt 1).1 (hpt 1).2 rfl
    refine P.isCoCartesianEdge_advancePoints_of_triangles hm (toPointMap X W)
      (toPointMap_operations X W) (toPointMap_algebras X W) adj hproj htA htB ε hεA hdiag
      (fun a => ?_) hfin₀ hfin₁ _ u (modulePosition (ε.1.obj 0))
      (SubOperation.mem_leaves.2 (ModuleOperation.positionsMap_modulePosition _))
      (hP _ _ rfl (hpt 0).2) (hP _ _ rfl (hpt 1).2) (fun b hb hne => ?_) v
    · have key : ∀ y, y = e.1 → ∀ a, IsCoCartesianEdge (moduleFamilyProj k)
          ((y : (spectralFamily X W) _⦋1⦌).2.1.app _ a) := by
        rintro _ rfl
        exact hval
      exact key _ (hlast.trans he') a
    · obtain ⟨c, rfl⟩ := (eq_modulePosition_or_scalar (hpt 0).1 b).resolve_left hne
      have := isIso_mapPosition_scalar X W (ComposableArrows.mk₀ (ε.1.obj 0))
        (toPointMap_operations X W) _ (⟨ε.1.obj 0, ε.1.obj 0, 𝟙 _, c⟩ : ScalarOperation.{u + 1})
        (positionOperation_eq_identity _ _)
      exact MarkedPair.descends_of_isIso hm.1.1 _
  · -- a scalar output
    refine isCoCartesianEdge_advancePoints_scalar X W ε ?_ b v
    have h : (spectralFamily.keepScalars X W).app _
        ((pointFamily.toLocalSystems X W).app _ ε) =
          (spectralFamily.keepScalars X W).app _ e.1 := by
      rw [← he']
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (hover (pullback.fst _ _) _ (pullback.lift_fst _ _ _)) _) _).symm
    have key : ∀ y, y = (spectralFamily.keepScalars X W).app _ e.1 → ∀ a,
        IsCoCartesianEdge (moduleFamilyProj k)
          ((y : (scalarFamily k) _⦋1⦌).2.1.app (op ⦋1⦌) a) := by
      rintro _ rfl a
      exact hval _
    exact key _ h

end LanglandsTheory.Sections

end
