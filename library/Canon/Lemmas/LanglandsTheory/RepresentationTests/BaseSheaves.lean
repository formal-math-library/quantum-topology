import Canon.Lemmas.LanglandsTheory.BaseColourCrystals
import Canon.Lemmas.SatakeTheory.Existence.StrictOnTuples

/-!
# The sheaves over colours of base kind are the crystals on tuples

Over a colour of base kind a point of the spaces of representations is a tuple of points of the
curve, with no map from a neighbourhood.  So over base colours every family of sheaves on these
spaces is the pullback of exactly one family of sheaves on tuples.

## Main results

* `LanglandsTheory.existsUnique_representationPoints_app`: the points over base colours.
* `LanglandsTheory.existsUnique_representationPullback_eq`: the sheaves over them.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement SatakeTheory

noncomputable section

namespace LanglandsTheory

/-- Where nothing lies over the arrows out of the image there is only one lift to a mapping
object. -/
theorem mappingFibration_hom_ext {S T : SSet.{u}} {b : T ⟶ S} {N W : Over S}
    (h : ∀ (e : S _⦋1⦌) (t : T _⦋0⦌) (z : N.left _⦋0⦌), vertexOf e (0 : Fin 2) = b.app _ t →
      vertexOf e (1 : Fin 2) = N.hom.app _ z → False) (f g : Over.mk b ⟶ mappingFibration N W) :
    f = g := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun t => ?_))
  have hb (f : Over.mk b ⟶ mappingFibration N W) :
      (f.left.app n t : MappingSimplex N W n).base = SSet.yonedaEquiv.symm (b.app n t) :=
    SSet.yonedaEquiv.injective ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n)
      t).trans (Equiv.apply_symm_apply _ _).symm)
  refine MappingSimplex.eq_of_map_eq ((hb f).trans (hb g).symm) (Over.OverMorphism.ext
    (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)))
  have := mappingFibration.isEmpty_arrowsOut b h t m
  rw [← hb f] at this
  exact this.elim w

/-- Over a simplex from which no arrow leads to a point of `N` the mapping object has one
simplex. -/
theorem existsUnique_mappingFibration_app {S : SSet.{u}} {N W : Over S} {n : ℕ} (s : S _⦋n⦌)
    (h : ∀ (e : S _⦋1⦌) (i : Fin (n + 1)) (z : N.left _⦋0⦌),
      vertexOf e (0 : Fin 2) = vertexOf s i → vertexOf e (1 : Fin 2) = N.hom.app _ z → False) :
    ∃! x, (mappingFibration N W).hom.app _ x = s := by
  have h' : ∀ (e : S _⦋1⦌) (t : (Δ[n] : SSet.{u}) _⦋0⦌) (z : N.left _⦋0⦌),
      vertexOf e (0 : Fin 2) = (SSet.yonedaEquiv.symm s).app _ t →
        vertexOf e (1 : Fin 2) = N.hom.app _ z → False := by
    intro e t z h₀ h₁
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    refine h e (θ.toOrderHom 0) z (h₀.trans ?_) h₁
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => S.map θ.op s) (SimplexCategory.eq_const_of_zero θ)
  let f := mappingFibration.ofNoSupport (SSet.yonedaEquiv.symm s) h' W
  refine ⟨SSet.yonedaEquiv f.left, ?_, fun x hx => ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Over.w f)).trans (Equiv.apply_symm_apply _ _))
  · have hx' : SSet.yonedaEquiv.symm x ≫ (mappingFibration N W).hom = SSet.yonedaEquiv.symm s :=
      (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ hx)
    exact (Equiv.symm_apply_eq _).1 (congrArg CommaMorphism.left
      (mappingFibration_hom_ext h' (Over.homMk (SSet.yonedaEquiv.symm x) hx') f))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Over base outputs a point is its tuple.** -/
theorem existsUnique_representationPoints_app {n : ℕ} (w : (operationTuples X).left _⦋n⦌)
    (hw : ∀ i, (FactorisationOperation.colour
      (((operationTuples X).hom.app _ w).1.obj i)).isHecke = false) :
    ∃! w', (representationPoints X W).hom.app _ w' = w := by
  refine existsUnique_mappingFibration_app w fun e i z h₀ h₁ => not_incidence_of_base X e z ?_ h₁
  rw [h₀]
  refine Eq.trans ?_ (hw i)
  exact congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (FactorisationOperation.colour (c.obj 0)).isHecke)
    (vertexOf_app (operationTuples.toOperation X) w i).symm

/-- **Sheaves over base colours**: over a chain of tuples of base colours a family of sheaves on the
spaces of representations is the pullback of exactly one family of crystals on tuples. -/
theorem existsUnique_representationPullback_eq {d : SimplexCategoryᵒᵖ}
    (y : (sheafFamily (representationPoints.toOperation X W)
      (representationPoints.toAlgebras X W)).obj d)
    (hy : ∀ i a, ((y.1.obj i).colour a).isHecke = false) :
    ∃! x, (representationPullback X W).app d x = y := by
  have ha : (representationPoints X W).hom ≫ operationTuples.toAlgebras X =
      representationPoints.toAlgebras X W := rfl
  have hω : (representationPoints X W).hom ≫ operationTuples.toOperation X =
      representationPoints.toOperation X W := rfl
  have hy' : IsIso (partPoints.map (dgPointsOverMap (representationPoints X W).hom ha)
      (by rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, hω]) y.1) := by
    refine isIso_partPoints_map _ (Q := fun ρ => (FactorisationOperation.colour ρ).isHecke = false)
      (fun m w hw => ?_) fun x => hy _ _
    exact existsUnique_pullback_app ha (Category.id_comp _) (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) w
      (existsUnique_representationPoints_app _ hw) ⟨_, rfl, fun _ h => h⟩
  obtain ⟨x, hx, hu⟩ := existsUnique_pullback_eq (moduleFamilyProj k) _ (pullback.lift_snd _ _ _) y
    hy'
  have hσ : x.1 = y.1 := congrArg Sigma.fst hx
  have hx' : ∀ i a, ((x.1.obj i).colour a).isHecke = false := by rwa [hσ]
  exact ⟨⟨x, fun v => hx' _⟩, hx, fun x' h => Subtype.ext (hu _ h)⟩

end LanglandsTheory

end
