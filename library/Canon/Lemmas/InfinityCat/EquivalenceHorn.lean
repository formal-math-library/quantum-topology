import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting

/-!
# Equivalences reflect fillers of horns

If an equivalence of infinity-categories carries a horn to a horn with a filler, then the horn has
a filler: the image of the filler under an inverse agrees with the horn up to a natural
equivalence, which extends from the horn to the simplex.

See more: Lurie, *Higher topos theory*, Proposition 1.2.9.3.

## Main results

* `InfinityCat.IsEquivalence.exists_fill_horn`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An equivalence reflects the existence of fillers of horns. -/
theorem IsEquivalence.exists_fill_horn {F : X ⟶ Y} (hF : IsEquivalence F) (n : ℕ)
    (i : Fin (n + 3)) (σ₀ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ Y)
    (h : σ₀ ≫ F = Λ[n + 2, i].ι ≫ τ) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, i].ι ≫ σ = σ₀ := by
  obtain ⟨hX, -, G, h₁, -⟩ := hF
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := h₁
  obtain ⟨H, hH, -⟩ := exists_cylinder_extension Λ[n + 2, i]
    (fun _ => by rw [horn_obj_zero]; trivial) (σ₀ ▷ Δ[1] ≫ θ) (τ ≫ G)
    (by rw [ι₁_comp_assoc, hθ₁, reassoc_of% h])
    (fun m b _ _ => by
      obtain ⟨I⟩ := (hθ (σ₀.app _ ⟨(Δ[n + 2] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b,
        by rw [horn_obj_zero]; trivial⟩)).nonempty_invStruct
      refine ⟨I.ofEq ?_⟩
      change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [lift_whiskerRight_assoc]
      exact congrArg (fun z => SSet.yonedaEquiv (lift z _ ≫ θ)) (const_comp _ _).symm)
  exact ⟨ι₀ ≫ H, by rw [← ι₀_comp_assoc, hH, ι₀_comp_assoc, hθ₀, Category.comp_id]⟩

end InfinityCat
