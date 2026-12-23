import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.LinearFunctors.DetectedSections
import Canon.Lemmas.InfinityCat.LinearFunctors.ExtendingSections
import Canon.Lemmas.InfinityCat.LinearFunctors.LeftFibrationBase
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Functors that extend a given one, to a family detected by a functor

If a coCartesian fibration `p : N ⟶ N(O)` is detected by a functor `γ : J ⥤ O`, the functors to `N`
over `O` that keep coCartesian edges are those of the base changes along `γ`.  The same holds for
the functors that are given on a part of their source that is a left fibration over it.

## Main results

* `InfinityCat.LinearFunctors.exists_isEquivalence_sectionsExtending_of_isDetectedAt`
-/

universe u

open CategoryTheory SSet Simplicial Limits

noncomputable section

namespace InfinityCat.LinearFunctors

variable {O J : Type u} [Category.{0} O] [Category.{0} J] {γ : J ⥤ O}
  {A B M N P : SSet.{u}} {q : M ⟶ nerve O} {p : N ⟶ nerve O} {i : A ⟶ M} {k : P ⟶ M} {j : B ⟶ P}
  {l : B ⟶ A} {b : P ⟶ nerve J} {b' : B ⟶ nerve J}

/-- **Functors that extend a given one are detected**: for a family `p` detected by `γ`, restriction
to the base change along `γ` is an equivalence on the functors `M ⟶ N` over `O` that keep
coCartesian edges and are given on a part `A` of `M`. -/
theorem exists_isEquivalence_sectionsExtending_of_isDetectedAt (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p) (h : ∀ x, IsDetectedAt γ p x) [Mono i] [Mono j]
    (hi : leftFibrations i) (w : j ≫ k = l ≫ i) (sq : IsPullback k b q (nerveMap γ))
    (sq' : IsPullback l b' (i ≫ q) (nerveMap γ)) {ψ : A ⟶ N} (hψ : ψ ≫ p = i ≫ q)
    (hψ' : ∀ e, IsCoCartesianEdge (i ≫ q) e → IsCoCartesianEdge p (ψ.app _ e)) :
    ∃ R : (sectionsExtending p q i
          (fun F => ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) ψ : SSet.{u}) ⟶
        sectionsExtending p (k ≫ q) j
          (fun F => ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (F.app _ e)) (l ≫ ψ),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre k).app N ∧ IsEquivalence R := by
  have hA := isCoCartesianFibration_comp_leftFibrations hq hi
  have hk (F : M ⟶ N) (_ : F ≫ p = q)
      (hF : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) (e)
      (he : IsCoCartesianEdge b e) : IsCoCartesianEdge p ((k ≫ F).app _ e) :=
    hF _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he)
  have hl (F : A ⟶ N) (_ : F ≫ p = i ≫ q)
      (hF : ∀ e, IsCoCartesianEdge (i ≫ q) e → IsCoCartesianEdge p (F.app _ e)) (e)
      (he : IsCoCartesianEdge b' e) : IsCoCartesianEdge p ((l ≫ F).app _ e) :=
    hF _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hA sq' e).2 he)
  have := hp.1
  obtain ⟨R, hR⟩ := exists_hom_sectionsExtending (π := p) w rfl
    (QM := fun F => ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e))
    (QP := fun F => ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (F.app _ e)) hk ψ
  refine ⟨R, hR, isEquivalence_sectionsExtending w rfl rfl
    (by rw [← Category.assoc, ← w, Category.assoc])
    (fun F G hFG hF e he => (hFG.isCoCartesianEdge_app_iff hp _).1 (hF e he))
    (fun F G hFG hF e he => (hFG.isCoCartesianEdge_app_iff hp _).1 (hF e he))
    (fun F _ hF e he => hF _ ((isCoCartesianEdge_comp_leftFibrations_iff hi hq e).1 he)) ?_
    (isEquivalence_sectionsPrecomposition_of_isDetectedAt hq hp h sq hk)
    (isEquivalence_sectionsPrecomposition_of_isDetectedAt hA hp h sq' hl) hψ hψ' hR⟩
  refine fun F _ hF e he =>
    hF _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_)
  have he' := (isCoCartesianEdge_comp_leftFibrations_iff hi hq _).1
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hA sq' e).2 he)
  rwa [← NatTrans.comp_app_apply, ← w, NatTrans.comp_app_apply] at he'

end InfinityCat.LinearFunctors
