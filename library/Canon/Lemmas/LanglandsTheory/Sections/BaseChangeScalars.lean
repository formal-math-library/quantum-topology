import Canon.Lemmas.LanglandsTheory.Sections.KeptEdges
import Canon.Lemmas.LanglandsTheory.Sections.PointPullback

/-!
# Base change for global sections at scalar outputs

Over an operation with a scalar output the space of the spectral family is that of the family of
complexes, so an edge of complexes with the same scalars as an edge of sheaves that is coCartesian
at every point is coCartesian at the points over the operations with scalar output.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.isCoCartesianEdge_advancePoints_scalar`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

omit [CharZero k] in
/-- Complexes over the operations are determined by the operation and the dg algebra. -/
instance mono_lift_pointOperations :
    Mono (lift (pointOperations k) (pointAlgebras k)) :=
  show Mono (pointPairsIso k).hom from inferInstance

omit [CharZero k] in
/-- Over every operation among scalars there is a point with a given dg algebra. -/
theorem exists_scalarPoint (ρ : Operation (𝟭 FinPtd.{u + 1})) (R : (DGAlgebra k) _⦋0⦌) :
    ∃ v : (operationPoints (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1})))
        (animatedAlgebras k)) (toAnimated k) ≫ fst _ _) ρ) _⦋0⦌,
      (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k)).app _ ((pullback.snd (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ _)
          (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
            (toAnimated k) ≫ fst _ _)).app _ v) = R := by
  let z : (Δ[0] : SSet.{u + 1}) ⟶
      pullback (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k) :=
    pullback.lift (lift (SSet.const (nerveEquiv.symm ρ)) (SSet.yonedaEquiv.symm R ≫ toAnimated k))
      (SSet.yonedaEquiv.symm R) (lift_snd _ _)
  refine ⟨SSet.yonedaEquiv (pullback.lift (𝟙 _) z (by
    rw [Category.id_comp, pullback.lift_fst_assoc, lift_fst])), ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, ← SSet.yonedaEquiv_comp, pullback.lift_snd,
    Equiv.apply_symm_apply]

omit [CharZero k] in
/-- **At an operation with scalar output** an edge of complexes is coCartesian when the scalars of
its pullback to the spectral spaces send every edge to a coCartesian one. -/
theorem isCoCartesianEdge_advancePoints_scalar (e : (pointFamily k) _⦋1⦌)
    (he : ∀ a, IsCoCartesianEdge (moduleFamilyProj k)
      (((spectralFamily.keepScalars X W).app _
        ((pointFamily.toLocalSystems X W).app _ e)).2.1.app (op ⦋1⦌) a))
    (b : Fin (scalarPart.obj (e.1.obj 1)).card)
    (v : (partSpace (pointOperations k)
      (inputPart e.1 (scalarEmbedding.toFun (e.1.obj 1) b))) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) (e.2.1.app _
      ((advancePoints (pointOperations k) e.1 (scalarEmbedding.toFun (e.1.obj 1) b)).app _
        ((partSpace (pointOperations k) _).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))) := by
  have hk : pointFamily.toLocalSystems X W ≫ spectralFamily.keepScalars X W =
      correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k) (scalarPointMap X W)
        (scalarPointMap_operations X W) (scalarPointMap_algebras X W) :=
    pullback_comp_keep scalarEmbedding (moduleFamilyProj k)
      (dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
        (localSystemPoints.toPointSpaces X W) (lift_snd _ _)) _ _ _ _ _
  have he' : ∀ a, IsCoCartesianEdge (moduleFamilyProj k)
      (((correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k) (scalarPointMap X W)
        (scalarPointMap_operations X W) (scalarPointMap_algebras X W)).app _ e).2.1.app
          (op ⦋1⦌) a) := by
    rw [← hk]
    exact he
  obtain ⟨v', hv'⟩ := exists_scalarPoint ((SubOperation.toOperation (e.1 ⋙ scalarPart)).obj
    (inputPart (e.1 ⋙ scalarPart) b)) ((pointAlgebras k).app _ ((pullback.snd _ (pointOperations k)).app _ v))
  exact isCoCartesianEdge_advancePoints_keep scalarEmbedding (scalarPointMap X W)
    (scalarPointMap_operations X W) (scalarPointMap_algebras X W) e.1 he' b v v' hv'

end LanglandsTheory.Sections

end
