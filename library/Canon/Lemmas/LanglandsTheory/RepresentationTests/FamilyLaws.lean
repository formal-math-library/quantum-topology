import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.RepresentationObject.FibreBijection
import Canon.Lemmas.LanglandsTheory.RepresentationObject.MarkedValues
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistLaws
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# The laws of the twists of families of representations, and fusion

A local system that acts as nothing twists no sheaf and twists compose, contravariantly, as the
actions at the points do; the swap of two values twice restores a sheaf at the constant maps.
Over a tuple of rational points of the line that all coincide the bundles at the marked points are
one bundle, so every object takes its values by that bundle alone.

## Main results

* `LanglandsTheory.representationFamily_twist_eq_id`
* `LanglandsTheory.representationFamily_twist_comp`
* `LanglandsTheory.representationFamily_twist_twist_value`
* `LanglandsTheory.representationFamily_value_eq_of_coincident`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

section Laws

section General

variable {k : Type u} [CommRing k] [Algebra ℚ k] {T : SSet.{u + 1}}
  {ω : T ⟶ nerve FactorisationOperation.{u + 1}} {a : T ⟶ animatedAlgebras k}

omit [Algebra ℚ k] in
/-- Moving points by nothing moves no sheaf of a family. -/
theorem sheafFamily_pullback_eq_id {g : T ⟶ T} (hg : g = 𝟙 T) (hω : g ≫ ω = ω)
    (ha : g ≫ a = a) : sheafFamily.pullback g hω ha = 𝟙 (sheafFamily ω a) := by
  subst hg
  ext d x
  refine CorrespondenceSimplex.mk_congr ((congrArg (· ≫ x.2.1) ?_).trans (Category.id_comp _)) _ _
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm) ?_
  refine (pullback.lift_snd _ _ _).trans ?_
  rw [Category.id_comp]
  refine (congrArg (_ ≫ ·) (show dgPointsOverMap (𝟙 T) ha = 𝟙 _ from ?_)).trans (Category.comp_id _)
  exact pullback.hom_ext (((pullback.lift_fst _ _ _).trans (Category.comp_id _)).trans
    (Category.id_comp _).symm) ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)

/-- Moves of the points over parts compose. -/
theorem partPoints_map_map {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {S S' S'' : SSet.{u + 1}} {θ : S ⟶ nerve (Operation π)} {θ' : S' ⟶ nerve (Operation π)}
    {θ'' : S'' ⟶ nerve (Operation π)} {f' : S' ⟶ S} {f : S'' ⟶ S'} {f'' : S'' ⟶ S}
    (h : f ≫ f' = f'') (hf' : f' ≫ θ = θ') (hf : f ≫ θ' = θ'') (hf'' : f'' ≫ θ = θ'') {n : ℕ}
    (σ : ComposableArrows O n) :
    partPoints.map f hf σ ≫ partPoints.map f' hf' σ = partPoints.map f'' hf'' σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := θ) ?_ ?_
  · simp only [partPoints.map, Category.assoc, pullback.lift_fst]
  · simp only [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, h]

variable {T' T'' : SSet.{u + 1}} {ω' : T' ⟶ nerve FactorisationOperation.{u + 1}}
  {a' : T' ⟶ animatedAlgebras k} {ω'' : T'' ⟶ nerve FactorisationOperation.{u + 1}}
  {a'' : T'' ⟶ animatedAlgebras k}

omit [Algebra ℚ k] in
/-- Moves of dg points compose. -/
theorem dgPointsOverMap_map {g' : T' ⟶ T} {g : T'' ⟶ T'} {g'' : T'' ⟶ T} (h : g ≫ g' = g'')
    (ha' : g' ≫ a = a') (ha : g ≫ a' = a'') (ha'' : g'' ≫ a = a'') :
    dgPointsOverMap g ha ≫ dgPointsOverMap g' ha' = dgPointsOverMap g'' ha'' := by
  refine pullback.hom_ext (f := a) (g := toAnimated k) ?_ ?_
  · simp only [dgPointsOverMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, h]
  · simp only [dgPointsOverMap, Category.assoc, pullback.lift_snd]

omit [Algebra ℚ k] in
/-- Sheaves of a family move contravariantly in the moves of the points. -/
theorem sheafFamily_pullback_comp {g' : T' ⟶ T} {g : T'' ⟶ T'} {g'' : T'' ⟶ T}
    (h : g ≫ g' = g'') (hω' : g' ≫ ω = ω') (ha' : g' ≫ a = a') (hω : g ≫ ω' = ω'')
    (ha : g ≫ a' = a'') (hω'' : g'' ≫ ω = ω'') (ha'' : g'' ≫ a = a'') :
    sheafFamily.pullback g' hω' ha' ≫ sheafFamily.pullback g hω ha =
      sheafFamily.pullback g'' hω'' ha'' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.1) ?_)) _ _
  exact partPoints_map_map (dgPointsOverMap_map h ha' ha ha'') _ _ _ _

end General

variable [CharZero k] (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ τ' τ'' : schemeDeRham X ⟶ V)

omit [CharZero k] in
/-- **A local system that acts as nothing twists no sheaf.** -/
theorem representationFamily_twist_eq_id (h : actAt m τ = pullback.fst _ _) :
    representationFamily.twist X m τ = 𝟙 _ := by
  unfold representationFamily.twist
  exact sheafFamily_pullback_eq_id (g := (representationTwist X m τ).left)
    ((congrArg Over.Hom.left (representationTwist_eq_id X m τ h)).trans (Over.id_left _)) _ _

omit [CharZero k] in
/-- **Twists compose as the actions at the points do**, in the opposite order on sheaves. -/
theorem representationFamily_twist_comp (h : actPoint m τ ≫ actAt m τ' = actAt m τ'') :
    representationFamily.twist X m τ' ≫ representationFamily.twist X m τ =
      representationFamily.twist X m τ'' := by
  unfold representationFamily.twist
  exact sheafFamily_pullback_comp (g := (representationTwist X m τ).left)
    (g' := (representationTwist X m τ').left) (g'' := (representationTwist X m τ'').left)
    ((Over.comp_left _ _ _ _ _).symm.trans
      (congrArg Over.Hom.left (representationTwist_comp X m τ τ' τ'' h))) _ _ _ _ _ _

end Laws

section Swap

open LanglandsStatement.CentralTwistFixtures LanglandsStatement.RepresentationFamilyFixtures

variable [CharZero k]

/-- **Swapping twice restores a sheaf** at each constant map. -/
theorem representationFamily_twist_twist_value (b : Bool) :
    ((representationFamily.twist (spectrum k) (swapAction k) (constantSystem k true) ≫
        representationFamily.twist (spectrum k) (swapAction k) (constantSystem k true)).app _
          (separatingSheaf k)).2.1.app _ (SSet.yonedaEquiv (partVertex k b)) =
      (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k b)) := by
  refine congrArg (fun z => (separatingSheaf k).2.1.app (op ⦋0⦌) z) ?_
  refine (congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (partVertex_twist k b _ _)))).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (partVertex_twist k _ _ _).trans ?_
  rw [Bool.xor_true, Bool.xor_true, Bool.not_not]

end Swap

section Fusion

open RepresentationPointsFixtures RepresentationObject
open scoped MonoidalCategory

variable {n : ℕ}

/-- **Fusion**: over a tuple `(a, …, a)` of the line the values of an object are determined by
the bundle at the first marked point alone. -/
theorem representationFamily_value_eq_of_coincident (a : k)
    (F : (representationFamily (line k) (schemeDeRham (line k))) _⦋0⦌)
    (hF : F.1 = wholeVertex n)
    (p p' : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) n)
    (hpart : p ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (hpart' : p' ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
    (halg : p ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n =
      p' ≫ wholePartPoints.algebra (line k) (schemeDeRham (line k)) n)
    (htuple : p ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
      (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex (fun _ : Fin (n + 1) => a))
    (htuple' : p' ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
      (representationPoints (line k) (schemeDeRham (line k))).hom = rationalTupleVertex (fun _ : Fin (n + 1) => a))
    (h : p ≫ markedValue (line k) (schemeDeRham (line k)) n 0 =
      p' ≫ markedValue (line k) (schemeDeRham (line k)) n 0) :
    p ≫ eqToHom (congrArg (partPoints _) hF.symm) ≫ F.2.1 =
      p' ≫ eqToHom (congrArg (partPoints _) hF.symm) ≫ F.2.1 := by
  suffices e : p = p' by rw [e]
  have first : ∀ (q : SSet.stdSimplex.obj ⦋0⦌ ⟶
      wholePartPoints (line k) (schemeDeRham (line k)) n)
      (_ : q ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (wholePart n)))
      (_ : q ≫ wholePartPoints.point (line k) (schemeDeRham (line k)) n ≫
        (representationPoints (line k) (schemeDeRham (line k))).hom =
          rationalTupleVertex (fun _ : Fin (n + 1) => a)) (i : Fin (n + 1)),
      q ≫ markedValue (line k) (schemeDeRham (line k)) n i =
        q ≫ markedValue (line k) (schemeDeRham (line k)) n 0 := by
    intro q hq hq' i
    refine markedValue_congr q i 0 (SSet.yonedaEquiv.injective (incidence_ext_point ?_ ?_))
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
        pointMark_hom, pointMark_hom]
    · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
      exact (markedPoint_eq _ q hq hq' i).trans (markedPoint_eq _ q hq hq' 0).symm
  refine fibre_ext _ p p' hpart hpart' halg htuple htuple' fun i => ?_
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, first p hpart htuple i, h,
    ← first p' hpart' htuple' i]

end Fusion

end LanglandsTheory

end
