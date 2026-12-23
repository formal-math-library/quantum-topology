import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsTheory.Tori.EquivalentPullbacks

/-!
# Fibres of isofibrations

The fibres of an isofibration over the two ends of an invertible edge are equivalent.

## Main results

* `InfinityCat.IsIsofibration.exists_isEquivalence_fibre`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {A K : SSet.{u}} {r : A ⟶ K}

/-- The fibres of an isofibration over the two ends of an invertible edge are equivalent. -/
theorem IsIsofibration.exists_isEquivalence_fibre (hr : IsIsofibration r) {x y : K _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e) :
    ∃ F : (fibre r x : SSet.{u}) ⟶ fibre r y, IsEquivalence F := by
  have := HomInitial.quasicategory_point.{u}
  let v : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K := snd _ _ ≫ yonedaEquiv.symm e.edge
  obtain ⟨G, hG, -⟩ := LanglandsTheory.exists_isEquivalenceOver_pullback hr v (g₀ := const x)
    (g₁ := const y)
    (by rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_vertex_zero, e.src_eq])
    (by rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_vertex_one, e.tgt_eq])
    (fun k => isInvertibleEdge_of_edge_eq
      (by rw [Edge.mk'_edge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]) he)
  have hq : ∀ z : K _⦋0⦌, InnerFibration (pullback.snd r (const z : Δ[0] ⟶ K)) := fun z =>
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback r _) hr.2.2.1.mem⟩
  have := hq x
  have := hq y
  have := hr.2.2.1
  have hf := quasicategory_fibre r
  let s : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i := fun z : K _⦋0⦌ => fibreIsoOfIsPullback (IsPullback.of_hasPullback r (const z)) s
  have h := ((isEquivalence_of_isIso (i x).inv).comp (hG.isEquivalence_fibreMap s)).comp
    (isEquivalence_of_isIso (i y).hom)
  have hs : ∀ z : K _⦋0⦌, (const z : (Δ[0] : SSet.{u}) ⟶ K).app _ s = z := fun z => by
    simp [const, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  have key : ∀ x' y' : K _⦋0⦌, x' = x → y' = y →
      (∃ F : (fibre r x' : SSet.{u}) ⟶ fibre r y', IsEquivalence F) →
        ∃ F : (fibre r x : SSet.{u}) ⟶ fibre r y, IsEquivalence F := by
    rintro _ _ rfl rfl h
    exact h
  exact key _ _ (hs x) (hs y) ⟨_, h⟩

end InfinityCat
