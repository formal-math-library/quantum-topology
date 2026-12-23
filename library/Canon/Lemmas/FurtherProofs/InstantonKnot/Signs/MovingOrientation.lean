/-
The signs of the classes of a moving family of operators.
-/
import Mathlib.Algebra.Field.ZMod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Signs of moving families

## Main results

* `FurtherProofs.InstantonKnot.IsMoving.orientsMoving`: signs of the classes of a moving family
  are its orientation.
-/

open scoped ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem neg_one_pow_val_mul : ∀ a b : ZMod 2, (-1 : ℤ) ^ a.val * (-1) ^ b.val =
    (-1) ^ (a + b).val := by decide

/-- Signs of the classes of a moving family are its orientation. -/
theorem IsMoving.orientsMoving {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [CompleteSpace E]
    [CompleteSpace F] {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟)
    (hD : ∀ z, D z ∈ 𝒟 z) (o : Orientation D) {σ : Z → BorderFunction E F}
    (hσ : ∀ z, Orients (𝒟 z) (σ z)) (hσo : ∀ z {p q : ℕ}
      (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = D z → S.IsInvertible →
        σ z S = o.sign z S) : OrientsMoving D 𝒟 σ := by
  obtain ⟨τ, hτ, hτo⟩ := h.exists_orientsMoving_eq hD o
  have h1 (z : Z) {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) (hS : corner S ∈ 𝒟 z)
      (i : S.IsInvertible) : σ z S = τ z S := by
    obtain ⟨_, _, R, hR, j⟩ := (h.isOperatorClass z).exists_corner_eq (hD z)
    have hR' : corner R ∈ 𝒟 z := hR ▸ hD z
    rw [(hσ z).eq_mul_sign hR' hS j i, (hτ.orients z).eq_mul_sign hR' hS j i, hσo z R hR j,
      hτo hR j]
  refine ⟨h, hσ, fun {z p q S} hS i => ?_⟩
  filter_upwards [hτ.eventually_eq hS i, (tendsto_moved h.continuous z S).eventually
    i.eventually_nhds] with z' e j
  rw [h1 z' _ (h.corner_moved_mem hS z') j, e, h1 z S hS i]

end FurtherProofs.InstantonKnot
