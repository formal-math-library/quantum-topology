import Canon.Lemmas.FurtherTheory.ExternalProduct.CoCartesianEdges
import Canon.Lemmas.FurtherTheory.RelativeTensor.OneObjectBase
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Relative tensor products and equivalences of bar constructions

Let `J` be an equivalence of two bar constructions over `N(Δᵒᵖ)` that is over `[0]` a pair of
equivalences `α` and `β`.  Then balanced functors on the two correspond, and a functor is universal
among them if its restriction along `J` is.

## Main results

* `FurtherTheory.isBalancedCocontinuous_comp_iff`
* `FurtherTheory.isStableRelativeTensor_of_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A A' M M' N N' E T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1}
  {r : M ⟶ A} {l : N ⟶ A} {r' : M' ⟶ A'} {l' : N' ⟶ A'} {J : pullback r l ⟶ pullback r' l'}
  {α : (tensoredUnderlying p r : SSet.{u}) ⟶ (tensoredUnderlying p' r' : SSet.{u})}
  {β : (tensoredUnderlying p l : SSet.{u}) ⟶ (tensoredUnderlying p' l' : SSet.{u})}
  (hJ : InfinityCat.IsEquivalence J) (hJp : J ≫ barToBase p' r' l' = barToBase p r l)
  (e : AreNaturallyEquivalent
    (fibreMap J hJp (NDelta.pt fun _ => ⦋0⦌) ≫ barEnds p' r' l') (barEnds p r l ≫ (α ⊗ₘ β)))

include hJ e

/-- Balanced functors restrict along an equivalence of bar constructions. -/
theorem isBalancedCocontinuous_comp [Quasicategory E] (hα : SSet.PreservesSmallColimits.{w} α)
    (hβ : SSet.PreservesSmallColimits.{w} β) {G : pullback r' l' ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p' r' l' G) : IsBalancedCocontinuous.{w} p r l (J ≫ G) := by
  obtain ⟨hi, H, hH, h⟩ := hG
  refine ⟨fun x hx => hi _ (isCoCartesianEdge_app_of_isEquivalence hJ hJp hx), (α ⊗ₘ β) ≫ H,
    preservesColimitsInEachVariable_tensorHom_comp hα hβ hH, ?_⟩
  have h₁ := h.comp_left (fibreMap J hJp (NDelta.pt fun _ => ⦋0⦌))
  have h₂ := e.comp_right H
  simp only [Category.assoc] at h₁ h₂
  exact h₁.trans h₂

variable (hX : IsCoCartesianFibration (barToBase p r l))
  (hY : IsCoCartesianFibration (barToBase p' r' l')) (hα : InfinityCat.IsEquivalence α)
  (hβ : InfinityCat.IsEquivalence β)

include hX hY hα hβ

/-- Balanced functors on equivalent bar constructions correspond. -/
theorem isBalancedCocontinuous_comp_iff [Quasicategory E] {G : pullback r' l' ⟶ E} :
    IsBalancedCocontinuous.{w} p r l (J ≫ G) ↔ IsBalancedCocontinuous.{w} p' r' l' G := by
  obtain ⟨_, _, α', hα₁, hα₂⟩ := id hα
  obtain ⟨_, _, β', hβ₁, hβ₂⟩ := id hβ
  have := quasicategory_nDelta_one.{u}
  refine ⟨fun h => ?_, isBalancedCocontinuous_comp hJ hJp e hα.preservesSmallColimits
    hβ.preservesSmallColimits⟩
  obtain ⟨-, K, hK, h₁, h₂⟩ := hJ.isEquivalenceOver hX hY hJp
  obtain ⟨_, _, -⟩ := id hJ
  have hKe : InfinityCat.IsEquivalence K := ⟨inferInstance, inferInstance, J,
    h₂.areNaturallyEquivalent.symm, h₁.areNaturallyEquivalent.symm⟩
  have hα' : InfinityCat.IsEquivalence α' := ⟨inferInstance, inferInstance, α, hα₂.symm, hα₁.symm⟩
  have hβ' : InfinityCat.IsEquivalence β' := ⟨inferInstance, inferInstance, β, hβ₂.symm, hβ₁.symm⟩
  have h₃ := h₂.areNaturallyEquivalent.comp_right G
  rw [Category.assoc, Category.id_comp] at h₃
  refine (isBalancedCocontinuous_comp hKe hK (α := α') (β := β') ?_ hα'.preservesSmallColimits
    hβ'.preservesSmallColimits h).of_areNaturallyEquivalent h₃
  -- over `[0]` the inverse is the pair of the inverses
  have := quasicategory_tensorObj (tensoredUnderlying p r : SSet.{u})
    (tensoredUnderlying p l : SSet.{u})
  let K₀ := fibreMap K hK (NDelta.pt fun _ => ⦋0⦌)
  have k₁ := (hα₁.tensorHom hβ₁).comp_left (K₀ ≫ barEnds p r l)
  have k₂ := (e.comp_left K₀).comp_right (α' ⊗ₘ β')
  have k₃ := (h₂.fibreMap (p := barToBase p' r' l') (hF := by rw [Category.assoc, hJp, hK])
    (hG := Category.id_comp _) (NDelta.pt fun _ => ⦋0⦌)).comp_right
      (barEnds p' r' l' ≫ (α' ⊗ₘ β'))
  rw [← tensorHom_comp_tensorHom, id_tensorHom_id, Category.comp_id] at k₁
  simp only [Category.assoc] at k₁ k₂ k₃
  exact k₁.trans (k₂.symm.trans k₃)

/-- **Relative tensor products and equivalent bar constructions.**  A functor is a relative tensor
product if its restriction along an equivalence of bar constructions is one. -/
theorem isStableRelativeTensor_of_comp {Q : pullback r' l' ⟶ T}
    (hQ : IsStableRelativeTensor.{w} p r l (J ≫ Q)) : IsStableRelativeTensor.{w} p' r' l' Q := by
  have hb' : IsBalancedCocontinuous.{w} p r l (J ≫ Q) := hQ.2.2.1
  obtain ⟨hT, hs, hR⟩ := (isStableRelativeTensor_iff hb').1 hQ
  obtain ⟨_, -⟩ := id hT
  have hb := (isBalancedCocontinuous_comp_iff hJ hJp e hX hY hα hβ).1 hb'
  refine (isStableRelativeTensor_iff hb).2 ⟨hT, hs, fun E _ hEp hEs => ?_⟩
  obtain ⟨R, hR', hRe⟩ : ∃ R : (balancedFunctors.{w} p' r' l' E : SSet.{u}) ⟶
      balancedFunctors.{w} p r l E, R ≫ (balancedFunctors.{w} p r l E).ι =
        (balancedFunctors.{w} p' r' l' E).ι ≫ (MonoidalClosed.pre J).app E ∧
          InfinityCat.IsEquivalence R :=
    exists_isEquivalence_restrict_of_iff (CatTransfer.isEquivalence_pre hJ E)
      (fun x => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, homVertexEquiv_symm_pre_app]
        exact (isBalancedCocontinuous_comp_iff hJ hJp e hX hY hα hβ).symm)
      (fun a b h ha => IsBalancedCocontinuous.of_areNaturallyEquivalent ha
        (areNaturallyEquivalent_iff_vertexIso.2 (by simpa using h)))
  refine hRe.of_comp_right ((show balancedRestriction hb' E = balancedRestriction hb E ≫ R from
    (cancel_mono (balancedFunctors.{w} p r l E).ι).1 ?_) ▸ hR E inferInstance hEp hEs)
  rw [Category.assoc, hR', reassoc_of% balancedRestriction_ι hb, balancedRestriction_ι,
    MonoidalClosed.pre_map, NatTrans.comp_app]

end FurtherTheory
