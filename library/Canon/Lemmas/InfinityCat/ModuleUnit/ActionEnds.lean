import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.ModuleUnit.Action

/-!
# Ends of coCartesian edges out of lifts of pairs are values of the action

For an action of a symmetric monoidal infinity-category on a module, coCartesian edges that merge
the promoted point, out of the starts of any family of lifts of pairs, end at the action on the
pairs: the lifts of a pair are a contractible choice (Lurie, *Higher algebra*, 4.5.1.3).

## Main results

* `InfinityCat.IsSelfAction.areNaturallyEquivalentOver_end`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {h : IsCommutativeModule q s r} {act : selfDomain q s r ⟶ M}

/-- The end of coCartesian edges merging the promoted point out of lifts of pairs is the action
on the pairs, over both bases. -/
theorem IsSelfAction.areNaturallyEquivalentOver_end (ha : IsSelfAction h act) {K : SSet.{u}}
    (ℓ : K ⟶ promotedLifts s) {E : K ⊗ Δ[1] ⟶ M}
    (hEc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ E)))
    (hEs : E ≫ s =
      (ℓ ≫ promotedLifts.toBase s) ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted)
    (hEr : E ≫ r = ℓ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r)
    (hE₀ : ι₀ ≫ E = ℓ ≫ ι₀ ≫ promotedLifts.homotopy s) :
    AreNaturallyEquivalentOver h.toAlgebraOver (ℓ ≫ promotedLifts.toDomain h ≫ act) (ι₁ ≫ E) := by
  have := h.isIsofibration.2.2.1
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have := (selfDomain.isCoCartesianFibration h).1
  have : Quasicategory (selfDomain q s r) :=
    quasicategory_of_innerFibration (selfDomain.toBase q s r)
  obtain ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, hact⟩ := ha
  let z := ℓ ≫ promotedLifts.toDomain h
  have hz : z ≫ selfDomain.toBase q s r = ℓ ≫ promotedLifts.toBase s :=
    (Category.assoc _ _ _).trans (congrArg (ℓ ≫ ·) (promotedLifts.toDomain_toBase h))
  have hstart : AreNaturallyEquivalentOver h.toAlgebraOver (ι₀ ≫ z ▷ Δ[1] ≫ ζ) (ι₀ ≫ E) := by
    have hsame : AreNaturallyEquivalentOver (promotedLifts.toDomain h) (z ≫ σ) ℓ :=
      areNaturallyEquivalentOver_of_rlp (promotedLifts.rlp_toDomain h)
        (by rw [Category.assoc, hσ, Category.comp_id])
    have := hsame.comp_of_comm (q := h.toAlgebraOver) (ι₀ ≫ promotedLifts.homotopy s)
      (ι₀ ≫ promotedLifts.pairHomotopy q s r)
      (by rw [Category.assoc, ← promotedLifts.toDomain_pairHomotopy h, ι₀_comp_assoc])
    rw [hE₀, ι₀_comp_assoc, hζ₀]
    simpa only [Category.assoc] using this
  rw [← Category.assoc, ← hact, ← ι₁_comp_assoc]
  refine h.areNaturallyEquivalentOver_ends (fun k => ?_) hEc ?_ ?_ hstart
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hζc _
  · rw [Category.assoc, hζs, hEs]
    exact (comp_whiskerRight_assoc _ _ _ _).symm.trans
      (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted) hz)
  · rw [Category.assoc, hζr, hEr, ← comp_whiskerRight_assoc]
    have key : ∀ τ : K ⟶ promotedLifts s, τ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r =
        (τ ≫ promotedLifts.toSelf h) ▷ Δ[1] ≫ selfModule.homotopy q := fun τ => by
      rw [comp_whiskerRight_assoc]
      exact congrArg (τ ▷ Δ[1] ≫ ·) (promotedLifts.toSelf_homotopy h).symm
    refine (key _).trans
      ((congrArg (fun φ => φ ▷ Δ[1] ≫ selfModule.homotopy q) ?_).trans (key ℓ).symm)
    rw [← promotedLifts.toDomain_fstVar h]
    simp only [Category.assoc, reassoc_of% hσ]

end InfinityCat
