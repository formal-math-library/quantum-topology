import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.CorrespondenceFibre
import Canon.InfinityCat.LinearFunctors
import Canon.LanglandsStatement.LocalSystemFamily
import Canon.LanglandsStatement.PointFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex

/-!
# Sheaves in fibres of families on correspondences and pullback

The map from sections to the fibre of a family over a tuple of one colour is natural in the spaces.
So sheaves on the point go to complexes in the fibre and then to the spectral family as they go
through pullback to the local systems and then to the fibre.

## Main results

* `LanglandsSpectral.ofSections_pullback`: naturality of the sections in a fibre.
* `LanglandsSpectral.fromComplexes_toLocalSystems`: the square of pullback from the point.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsSpectral

section General

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O} {r : Fin (π.obj X).card}
  (hr : ∀ s, s = r) {B E W W' K K' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β') {a : K ⟶ B} {a' : K' ⟶ B} {ρ : K' ⟶ K}
  (R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
    underlying (coCartesianSectionsProj p (a' ▷ NFin.{w})))
  (hR : R ≫ (underlying (coCartesianSectionsProj p (a' ▷ NFin.{w}))).ι ≫
      (coCartesianSections p (a' ▷ NFin.{w})).ι ≫ fst _ _ =
    (underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι ≫
      (coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre ρ).app E)

include hR in
/-- Evaluation of restricted sections is evaluation at the image. -/
theorem sectionsEvaluation_restrict :
    K' ◁ R ≫ sectionsEvaluation p a' = ρ ▷ _ ≫ sectionsEvaluation p a := by
  rw [sectionsEvaluation, sectionsEvaluation, ← MonoidalClosed.uncurry_natural_left, hR,
    ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
  simp only [Category.assoc]

variable (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K) (hj : j ≫ a = pullback.snd _ _ ≫ β)
  (j' : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω' ⟶ K') (hj' : j' ≫ a' = pullback.snd _ _ ≫ β')
  (hsq : pullback.map _ ω' _ ω (𝟙 _) g (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, hω]) ≫ j = j' ≫ ρ)

include hR hsq in
/-- **Sections in a fibre are natural in the spaces.** -/
theorem ofSections_pullback :
    correspondenceFamily.ofSections hr ω β p a j hj ≫
        correspondenceFamily.pullback p g hω hβ =
      R ≫ correspondenceFamily.ofSections hr ω' β' p a' j' hj' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change partPoints.map g hω (constChain X d.unop.len) ≫ sectionsToSimplex hr ω p a j x =
    sectionsToSimplex hr ω' p a' j' (R.app d x)
  rw [sectionsToSimplex, sectionsToSimplex, ← SSet.yonedaEquiv_symm_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, sectionsEvaluation_restrict p R hR,
    MonoidalCategory.whisker_exchange_assoc]
  simp only [← Category.assoc]
  refine congrArg (fun φ : partPoints ω' (constChain X d.unop.len) ⟶ K ⊗ Δ[d.unop.len] =>
    (φ ≫ K ◁ SSet.yonedaEquiv.symm x) ≫ sectionsEvaluation p a) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [partPoints.toSpace, Category.assoc, lift_fst, whiskerRight_fst]
    rw [lift_fst_assoc, Category.assoc, ← hsq, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ j) (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    simp only [Category.assoc, partPoints.toIdentity, pullback.map, pullback.lift_snd,
      pullback.lift_snd_assoc, partPoints.map]
  · simp only [partPoints.toSpace, Category.assoc, lift_snd, whiskerRight_snd, partPoints.map,
      pullback.lift_fst_assoc]

end General

open AlgebraicGeometry DerivedGeometry LanglandsStatement HeckeActionOperad

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Pullback from the point in the fibres over the module**: complexes pulled back to the
spectral family are the sheaves pulled back to local systems. -/
theorem fromComplexes_toLocalSystems :
    pointFamily.fromComplexes k ≫
        fibreMap (pointFamily.toLocalSystems X W) (pointFamily.toLocalSystems_proj X W)
          (nerveEquiv.symm (moduleObject.{u + 1} 0)) =
      Prestack.underlyingPullback (Prestack.toPoint (localSystems X W)) ≫
        spectralFamily.fromSheaves X W := by
  refine (cancel_mono (fibre (spectralFamily.proj X W) _).ι).1 ?_
  have key := ofSections_pullback (X := moduleObject.{u + 1} 0) (r := moduleRoot.{u})
    (ρ := Prestack.dgPointsMap (Prestack.toPoint (localSystems X W)))
    eq_moduleRoot (moduleFamilyProj k)
    (dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
      (localSystemPoints.toPointSpaces X W) (lift_snd _ _))
    (ω' := pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W)
    (ω := pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)
    (β := pullback.snd (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k))
    (β' := pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k))
    (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, lift_fst])
    (pullback.lift_snd _ _ _)
    (Prestack.underlyingPullback (Prestack.toPoint (localSystems X W))) ?_
    (SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k _))
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))
    (identityPointsToDgPoints X W) (identityPointsToDgPoints_algebra X W) ?_
  exact key
  · rfl
  · refine (cancel_mono (Prestack.dgPoints (Prestack.point k)).ι).1 ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _))).symm
    refine Eq.trans ?_ (SSet.Subcomplex.lift_ι_assoc _ _ _).symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc, pullback.map,
        pullback.lift_snd_assoc, dgPointsOverMap]
      refine Eq.trans ?_ (identityPointsToLocalSystems_proj X W).symm
      refine (congrArg (_ ≫ ·) (pullback.lift_fst_assoc _ _ _ _)).trans ?_
      rfl
    · simp only [Category.assoc, lift_snd, whiskerRight_snd, pullback.map,
        pullback.lift_snd_assoc, dgPointsOverMap, pullback.lift_snd]

end LanglandsSpectral

end
