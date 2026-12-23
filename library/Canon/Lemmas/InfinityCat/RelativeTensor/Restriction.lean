import Canon.InfinityCat.PrL
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Restriction along a balanced functor

A balanced functor `P` out of a two-sided bar construction followed by a colimit-preserving
functor is again balanced, so restriction along `P` carries colimit-preserving functors out of
the target to balanced functors.  Hence `P` exhibits a relative tensor product exactly when this
restriction is an equivalence for every presentable stable test category.

## Main results

* `InfinityCat.IsBalancedCocontinuous.comp`: composition with a cocontinuous functor.
* `InfinityCat.balancedRestriction`: restriction along `P`.
* `InfinityCat.isStableRelativeTensor_iff`: the criterion for a relative tensor product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- A functor of two variables that preserves colimits in each variable still does so after
composition with a functor that preserves colimits. -/
theorem PreservesColimitsInEachVariable.comp {X Y Z W : SSet.{u}} {G : X ⊗ Y ⟶ Z}
    (hG : PreservesColimitsInEachVariable.{w} G) {φ : Z ⟶ W}
    (hφ : SSet.PreservesSmallColimits.{w} φ) : PreservesColimitsInEachVariable.{w} (G ≫ φ) :=
  ⟨fun y => by rw [← Category.assoc]; exact PresentableObj.preservesSmallColimits_comp (hG.1 y) hφ,
    fun x => by rw [← Category.assoc]; exact PresentableObj.preservesSmallColimits_comp (hG.2 x) hφ⟩

/-- A balanced functor followed by a functor that preserves colimits is balanced. -/
theorem IsBalancedCocontinuous.comp {T E : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsBalancedCocontinuous.{w} p r l P) {φ : T ⟶ E}
    (hφ : SSet.PreservesSmallColimits.{w} φ) :
    IsBalancedCocontinuous.{w} p r l (P ≫ φ) := by
  obtain ⟨hinv, H, hH, heq⟩ := hP
  refine ⟨fun e he => isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (P.app _ e)).map φ) rfl ((hinv e he).map φ), H ≫ φ, hH.comp hφ, ?_⟩
  simpa only [Category.assoc] using heq.comp_right φ

/-- Restriction along a balanced functor carries colimit-preserving functors to balanced ones. -/
theorem range_pre_le_balancedFunctors {T : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsBalancedCocontinuous.{w} p r l P) (E : SSet.{u}) :
    Subcomplex.range ((cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E) ≤
      balancedFunctors.{w} p r l E := by
  refine range_le_fullSubcomplex _ fun x => ?_
  have hx : SSet.PreservesSmallColimits.{w} ((homVertexEquiv T E).symm x.1) :=
    (mem_cocontinuousFunctors_iff x.1).1 x.2
  change IsBalancedCocontinuous.{w} p r l _
  convert hP.comp hx
  rw [Equiv.symm_apply_eq]
  exact congrArg (((MonoidalClosed.pre P).app E).app _) ((homVertexEquiv T E).apply_symm_apply x.1).symm

/-- Restriction along a balanced functor `P`, from the colimit-preserving functors out of its
target to the balanced functors. -/
noncomputable def balancedRestriction {T : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsBalancedCocontinuous.{w} p r l P) (E : SSet.{u}) :
    (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ balancedFunctors.{w} p r l E :=
  Subcomplex.lift _ (range_pre_le_balancedFunctors hP E)

/-- The restriction along `P` is precomposition with `P`. -/
theorem balancedRestriction_ι {T : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsBalancedCocontinuous.{w} p r l P) (E : SSet.{u}) :
    balancedRestriction hP E ≫ (balancedFunctors.{w} p r l E).ι =
      (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E :=
  rfl

/-- A balanced functor exhibits a relative tensor product exactly when restriction along it is
an equivalence for every presentable stable test category. -/
theorem isStableRelativeTensor_iff {T : SSet.{u}} {P : pullback r l ⟶ T}
    (hP : IsBalancedCocontinuous.{w} p r l P) :
    IsStableRelativeTensor.{w} p r l P ↔
      (∃ _ : T.Quasicategory, IsPresentable.{w} T) ∧ SSet.IsStableCategory T ∧
        ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
          IsEquivalence (balancedRestriction hP E) := by
  refine ⟨fun ⟨hT, hs, _, h⟩ => ⟨hT, hs, fun E hE hEp hEs => ?_⟩,
    fun ⟨hT, hs, h⟩ => ⟨hT, hs, hP, fun E hE hEp hEs =>
      ⟨_, balancedRestriction_ι hP E, h E hE hEp hEs⟩⟩⟩
  obtain ⟨R, hR, hRe⟩ := h E hE hEp hEs
  rwa [show balancedRestriction hP E = R from
    (cancel_mono (balancedFunctors.{w} p r l E).ι).1 ((balancedRestriction_ι hP E).trans hR.symm)]

/-- The colimit-preserving functors into a quasicategory form a quasicategory. -/
instance quasicategory_cocontinuousFunctors (T E : SSet.{u}) [Quasicategory E] :
    Quasicategory (cocontinuousFunctors.{w} T E : SSet.{u}) :=
  quasicategory_fullSubcomplex _

/-- The balanced functors into a quasicategory form a quasicategory. -/
instance quasicategory_balancedFunctors (E : SSet.{u}) [Quasicategory E] :
    Quasicategory (balancedFunctors.{w} p r l E : SSet.{u}) :=
  quasicategory_fullSubcomplex _

end InfinityCat
