import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints

/-!
# The value of a twisted map at a point of the neighbourhood

A map on a family of neighbourhoods twisted by a local system `τ` for an action `m` has at a point
`z` the value `m (f z, τ (point of z))`, where `f z` is the value of the map itself.

## Main results

* `LanglandsTheory.evalSimplex_localSystemTwist` and `LanglandsTheory.evalSimplex_representationTwist`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)

/-- The twist has at each point the value of the map acted on by the value of the local system
there. -/
theorem evalSimplex_localSystemTwist {S : SSet.{u + 1}} (q : S ⟶ animatedAlgebras k) (N : Over S)
    (c : N.left ⟶ (schemeDeRham X).points) (hc : c ≫ (schemeDeRham X).proj = N.hom ≫ q)
    {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N ((Over.pullback q).obj W.obj) n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    ∃ h, (pullback.fst W.proj q).app n (mappingFibration.evalSimplex
        ((localSystemTwist X m τ q N c hc).left.app n x) z hz) =
      m.left.app n (SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm
          ((pullback.fst W.proj q).app n (mappingFibration.evalSimplex x z hz)))
        (z ≫ c ≫ Prestack.Hom.points τ) h)) := by
  let v := pullback.lift (𝟙 _) z ((Category.id_comp _).trans hz.symm) ≫
    constantTriple N x.base ≫ x.map.left
  have hv : SSet.yonedaEquiv.symm
      ((pullback.fst W.proj q).app n (mappingFibration.evalSimplex x z hz)) =
        v ≫ pullback.fst W.proj q :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_comp _ _).symm)
  have hq : v ≫ pullback.snd W.proj q = z ≫ N.hom := by
    simp only [v, Category.assoc]
    erw [Over.w x.map, pullback.lift_snd_assoc, pullback.lift_snd_assoc]
    rfl
  have h : SSet.yonedaEquiv.symm
      ((pullback.fst W.proj q).app n (mappingFibration.evalSimplex x z hz)) ≫ W.proj =
        (z ≫ c ≫ Prestack.Hom.points τ) ≫ V.proj := by
    rw [hv, Category.assoc, pullback.condition, ← Category.assoc, hq]
    simp only [Category.assoc, Prestack.Hom.points_proj, hc]
  refine ⟨h, ?_⟩
  refine (SSet.yonedaEquiv_comp _ (pullback.fst W.proj q)).symm.trans
    (Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ m.left))
  change (_ ≫ _ ≫ (_ ≫ (twistAt X m τ q N c hc).left)) ≫ pullback.fst _ _ = _
  refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_))
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ?_
  refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, hv]
    simp only [Category.assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))))).trans ?_
    simp only [v, Category.assoc]
    rfl
  · rw [pullback.lift_snd]
    simp only [Category.assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).trans ?_
    refine ((congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans ?_)
    exact pullback.lift_snd_assoc _ _ _ _

/-- A twisted point of the spaces on which representations live has at each point of its
neighbourhood the value of the point acted on by the value of the local system at the point of
the curve. -/
theorem evalSimplex_representationTwist {n : SimplexCategoryᵒᵖ}
    (x : MappingSimplex (operationIncidence X)
      ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj) n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (operationIncidence X).left)
    (hz : z ≫ (operationIncidence X).hom = x.base) :
    ∃ h, (pullback.fst W.proj (operationTuples.toAlgebras X)).app n (mappingFibration.evalSimplex
        ((representationTwist X m τ).left.app n x) z hz) =
      m.left.app n (SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm ((pullback.fst W.proj (operationTuples.toAlgebras X)).app n
          (mappingFibration.evalSimplex x z hz)))
        (z ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) h)) :=
  evalSimplex_localSystemTwist X m τ (operationTuples.toAlgebras X) (operationIncidence X)
    (operationIncidencePoint X) (operationIncidencePoint_proj X) x z hz

/-- The point of the curve of an incidence is its further point. -/
theorem operationIncidencePointFunctor_obj
    (e : (operationIncidenceProperty X).FullSubcategory) :
    ((operationIncidencePointFunctor X).obj e).2 = e.obj.2.down.2 :=
  rfl

end LanglandsTheory

end
