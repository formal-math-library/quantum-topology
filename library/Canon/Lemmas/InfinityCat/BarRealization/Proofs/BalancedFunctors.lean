import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.InfinityCat.BarRealization.BarConstruction
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.BarFunctors
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.Universal

/-!
# Balanced functors and functors out of the elements of the bar construction

Let `M` and `N` be infinity-categories tensored over `A` from the right and from the left, and `B` a
simplicial infinity-category whose value at `[n]` is universal among the functors on `M × Aⁿ × N`
that preserve colimits separately in each variable. The balanced functors on `M × N` are the
functors out of the elements of `B` that invert the coCartesian edges and preserve colimits over
every `[n]`.

## Main results

* `InfinityCat.BarRealization.isEquivalenceBetween_pre_balanced`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial SSet Limits
open MonoidalClosed (pre)
open FurtherTheory.StableRelativeTensor FurtherTheorems.SmallTensor

namespace InfinityCat.BarRealization

variable {A M N E : SSet.{u}} [Quasicategory E] {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Balanced functors.** Let `θ` be a functor over `N(Δᵒᵖ)` from the two-sided bar construction to
the elements of a diagram `B` of cocontinuous functors that preserves coCartesian edges and is, over
every `[n]`, universal among the functors that preserve colimits separately in each variable. Then
restriction along `θ` is an equivalence from the functors out of the elements that invert
coCartesian edges and are cocontinuous on every value to the balanced functors. -/
theorem isEquivalenceBetween_pre_balanced (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsCoCartesianFibration (l ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hlc : ∀ e, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))
    (hiso : InfinityCat.IsIsofibration l) (hends : IsEquivalence (barEnds p r l))
    {t : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶
      (tensoredUnderlying p l : SSet.{u})}
    (ht : IsActionFunctor p l t) (htc : PreservesColimitsInEachVariable.{w} t)
    {B : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u}}
    (hB : ∀ {s t : (SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1)) _⦋0⦌} (e : Edge s t),
      SSet.PreservesSmallColimits.{w} (CatInfty.functor (e.map B)).hom)
    {θ : pullback r l ⟶ catElements B} (hθ : θ ≫ catElements.proj B = barToBase p r l)
    (hc : ∀ e, IsCoCartesianEdge (barToBase p r l) e →
      IsCoCartesianEdge (catElements.proj B) (θ.app _ e))
    (h : ∀ n, IsEquivalenceBetween
      ((pre (fibreMap θ hθ (NDelta.pt fun _ : Fin 1 => ⦋n⦌))).app E)
      (cocontinuousMaps.{w}
        (fibre (catElements.proj B) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) E)
      {F | PreservesColimitsInEachEntry.{w} p r l n (homOfVertex F)}) :
    IsEquivalenceBetween ((pre θ).app E) (cocontinuousOnValues.{w} B E)
      (balancedWithin (barToBase p r l) (barEnds p r l)
        fun H => PreservesColimitsInEachVariable.{w} H) := by
  have := InfinityCat.quasicategory_nDelta_one.{u}
  have hx := (isCoCartesianFibration_and_components hp hr hl hrc hlc hiso).1
  have key : ∀ n, {F | PreservesColimitsInEachEntry.{w} p r l n (homOfVertex F)} =
      extendedFunctors.{w} E hθ (NDelta.pt fun _ : Fin 1 => ⦋n⦌) := fun n =>
    eq_extendedFunctors (fun _ _ e hF => PreservesColimitsInEachEntry.congr hF e) (h n)
  have := isEquivalenceBetween_pre_of_fibres (E := E) hθ hx hB hc fun s => by
    obtain ⟨n, rfl⟩ := FurtherTheory.LeftTensored.exists_eq_pt s
    rw [← key]
    exact h n
  convert this using 1
  ext G
  rw [← isBalancedCocontinuous_homVertexEquiv_symm_iff,
    InfinityCat.homVertexEquiv_symm_eq_homOfVertex,
    isBalancedCocontinuous_iff_forall_level hp hr hl hrc hlc hiso hends ht htc]
  refine and_congr (mem_invertingFunctors_iff_homOfVertex _ G).symm ⟨fun h s => ?_, fun h n => ?_⟩
  · obtain ⟨n, rfl⟩ := FurtherTheory.LeftTensored.exists_eq_pt s
    rw [← key]
    change PreservesColimitsInEachEntry.{w} p r l n (homOfVertex _)
    rw [homOfVertex_pre]
    exact h n
  · have h' := h (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
    rw [← key] at h'
    change PreservesColimitsInEachEntry.{w} p r l n (homOfVertex _) at h'
    rwa [homOfVertex_pre] at h'

end InfinityCat.BarRealization
