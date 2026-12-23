/-
Straightening of left fibrations from a natural span of trivial fibrations.
-/
import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Evaluation
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.FunctorSpan
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve

/-!
# Straightening from a natural span of trivial fibrations

Suppose given a simplicial set `U` and, for each small simplicial set `S`, a simplicial set
`R S` with trivial fibrations to `Fun(S, U)` and to `LFib(S)`, natural in `S`.  Over a point the
two fibrations give trivial fibrations from `R (Δ[0])` to `U` and to spaces, so for each `S` a
span of trivial fibrations from `Fun(S, Spaces)` to `LFib(S)`.  The resulting equivalences are
natural in `S`, are evaluation at a point, and so compute the fibres.

## Main results

* `InfinityFoundations.exists_straightening_of_spans`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet CobordismGeneral.Localisation

namespace InfinityFoundations

variable {U : SSet.{u + 1}} {R : SSet.{u} → SSet.{u + 1}}

/-- A natural span of trivial fibrations between functors into a simplicial set `U` and left
fibrations gives equivalences between functors into spaces and left fibrations that are natural,
are evaluation at a point, and compute the fibres. -/
theorem exists_straightening_of_spans
    (a : ∀ S : SSet.{u}, R S ⟶ (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj U)
    (b : ∀ S : SSet.{u}, R S ⟶ leftFibrationCategory S)
    (ha : ∀ S, trivialFibrations (a S)) (hb : ∀ S, trivialFibrations (b S))
    (w : ∀ {S T : SSet.{u}}, (T ⟶ S) → (R S ⟶ R T))
    (hwa : ∀ {S T : SSet.{u}} (f : T ⟶ S),
      w f ≫ a T = a S ≫ (pre (SSet.uliftFunctor.{u + 1, u}.map f)).app U)
    (hwb : ∀ {S T : SSet.{u}} (f : T ⟶ S), w f ≫ b T = b S ≫ leftFibrationPullback f) :
    ∃ Φ : ∀ S : SSet.{u},
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
          leftFibrationCategory S,
      (∀ S : SSet.{u}, InfinityCat.IsEquivalence (Φ S)) ∧
      (∀ (S T : SSet.{u}) (f : T ⟶ S),
        SSet.NatEquiv
          ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map f)).app
              SSet.infinityCategoryOfSpaces.{u} ≫ Φ T)
          (Φ S ≫ leftFibrationPullback f)) ∧
      SSet.NatEquiv (Φ (Δ[0] : SSet.{u}) ≫ pointLeftFibrationsToSpaces)
        (lift (SSet.const (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app
            SSet.infinityCategoryOfSpaces.{u}) ∧
      ∀ (S : SSet.{u}) (s : S _⦋0⦌),
        SSet.NatEquiv (Φ S ≫ leftFibrationFibre s)
          (lift (SSet.const (ULift.up s)) (𝟙 _) ≫
            (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj S)).app
              SSet.infinityCategoryOfSpaces.{u}) := by
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have hN : ∀ S : SSet.{u}, (leftFibrationCategory S).Quasicategory :=
    fun S => SSet.LFib.quasicategory_nerve S
  have := isIso_pointLeftFibrationsToSpaces.{u}
  let P : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})
  let pt : P _⦋0⦌ := ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hP : ∀ n, Subsingleton (P.obj n) := fun n =>
    (stdSimplex.objEquiv.injective.comp ULift.down_injective).subsingleton
  let e : ∀ X : SSet.{u + 1}, (ihom P).obj X ⟶ X := fun X =>
    lift (const pt) (𝟙 _) ≫ (ihom.ev P).app X
  have he : ∀ {X Y : SSet.{u + 1}} (f : X ⟶ Y), (ihom P).map f ≫ e Y = e X ≫ f := fun f =>
    (ihom_map_comp_lift_const_ev pt f).trans (Category.assoc _ _ _).symm
  let p₀ : R Δ[0] ⟶ SSet.infinityCategoryOfSpaces.{u} := b Δ[0] ≫ pointLeftFibrationsToSpaces
  let r₀ : R Δ[0] ⟶ U := a Δ[0] ≫ e U
  have hp₀ : trivialFibrations p₀ :=
    trivialFibrations_comp (hb _) (trivialFibrations_of_isIso _)
  have hei : ∀ X, IsIso (e X) := fun X => isIso_lift_const_ev pt X
  have hr₀ : trivialFibrations r₀ := trivialFibrations_comp (ha _) (trivialFibrations_of_isIso _)
  let Φ := fun S : SSet.{u} => InfinityCat.functorSpanMap hp₀ r₀ (ha S) (b S)
  have hsq : ∀ (S T : SSet.{u}) (f : T ⟶ S),
      SSet.NatEquiv ((pre (SSet.uliftFunctor.{u + 1, u}.map f)).app
          SSet.infinityCategoryOfSpaces.{u} ≫ Φ T) (Φ S ≫ leftFibrationPullback f) :=
    fun S T f => natEquiv_symm (natEquiv_of_areNaturallyEquivalent
      (InfinityCat.areNaturallyEquivalent_functorSpanMap_square hp₀ (ha S) (ha T) _ (hwa f)
        (hwb f)))
  have hpt : SSet.NatEquiv (Φ Δ[0] ≫ pointLeftFibrationsToSpaces)
      (e SSet.infinityCategoryOfSpaces.{u}) := by
    have h := natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent
      (InfinityCat.areNaturallyEquivalent_functorSpanMap (r₀ := r₀) (b := b Δ[0]) hp₀ (ha Δ[0])
        (φ := e _ ≫ inv pointLeftFibrationsToSpaces) (e (R Δ[0])) ?_ ?_))
        pointLeftFibrationsToSpaces
    · rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h
    · rw [← cancel_mono (e U), Category.assoc, he r₀]
    · rw [reassoc_of% (he p₀)]
      simp [p₀]
  refine ⟨Φ, fun S => InfinityCat.isEquivalence_functorSpanMap hp₀ hr₀ (ha S) (hb S), hsq, hpt,
    fun S s => ?_⟩
  have h₁ := natEquiv_comp_right (natEquiv_symm (hsq S Δ[0] (SSet.const s)))
    pointLeftFibrationsToSpaces
  have h₂ := natEquiv_comp_left ((pre (SSet.uliftFunctor.{u + 1, u}.map (SSet.const s))).app
    SSet.infinityCategoryOfSpaces.{u}) hpt
  rw [Category.assoc, Category.assoc] at h₁
  refine natEquiv_trans h₁ (natEquiv_trans h₂ ?_)
  rw [pre_app_comp_lift_const_ev]
  refine ⟨eqToIso ?_⟩
  congr
  change ULift.up (S.map _ s) = ULift.up s
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

end InfinityFoundations
