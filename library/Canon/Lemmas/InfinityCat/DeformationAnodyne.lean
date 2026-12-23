import Canon.Lemmas.InfinityCat.LeftAnodyne
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting

/-!
# Inclusions onto which a deformation retracts are left anodyne

Let `i : L ⟶ B` be a monomorphism and `H` a homotopy of `B` from a map that factors through `L`
to the identity, which carries `L` into itself. Then `i` lifts against every left fibration: lift
the homotopy from its end at `0`, relative to `L`, and take the end at `1`. The homotopy need not
be stationary on `L`.

## Main results

* `SSet.leftAnodyne_of_deformation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- A monomorphism onto which `H` deforms is left anodyne. -/
theorem leftAnodyne_of_deformation {L B : SSet.{u}} (i : L ⟶ B) [Mono i] (r : B ⟶ L)
    (H : B ⊗ Δ[1] ⟶ B) (HL : L ⊗ Δ[1] ⟶ L) (h₀ : ι₀ ≫ H = r ≫ i) (h₁ : ι₁ ≫ H = 𝟙 B)
    (hL : HL ≫ i = (i ▷ Δ[1]) ≫ H) : leftAnodyne i := by
  have hi₀ : i ≫ r = ι₀ ≫ HL := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, hL, ← h₀]
    rfl
  have hi₁ : ι₁ ≫ HL = 𝟙 L := by
    rw [← cancel_mono i, Category.assoc, hL, Category.id_comp]
    calc ι₁ ≫ (i ▷ Δ[1]) ≫ H = i ≫ ι₁ ≫ H := rfl
      _ = i := by rw [h₁, Category.comp_id]
  intro X T q hq
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨lft, hlft, hlftA, hlft₀⟩ := leftFibrations.exists_homotopy_lift hq i (H ≫ v) (HL ≫ u)
    (r ≫ u) (by rw [Category.assoc, sq.w, reassoc_of% hL])
    (by rw [Category.assoc, sq.w, ← Category.assoc, ← h₀, Category.assoc])
    (by rw [← Category.assoc, hi₀, Category.assoc])
  refine ⟨⟨{ l := ι₁ ≫ lft, fac_left := ?_, fac_right := ?_ }⟩⟩
  · calc i ≫ ι₁ ≫ lft = ι₁ ≫ (i ▷ Δ[1]) ≫ lft := rfl
      _ = u := by rw [hlftA, ← Category.assoc, hi₁, Category.id_comp]
  · rw [Category.assoc, hlft, ← Category.assoc, h₁, Category.id_comp]

end SSet
