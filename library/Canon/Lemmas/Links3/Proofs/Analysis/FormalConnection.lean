/-
Primitives of a nilpotent connection are horizontal sections with values in formal series.
-/
import Canon.Lemmas.Analysis.NilpotentPoincare
import Canon.Lemmas.KashiwaraVergne.AssCoeffFamily
import Canon.Lemmas.Links3.Analysis.FormalConnection
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Horizontal sections, word by word

Some proofs solve the equation `dg = g θ` for families of coefficients indexed by the words in
finitely many letters, on a set in a normed space.  With the words read backwards these are the
coefficients of the official horizontal sections, for which the form is the left factor.

## Main results

* `Published3.Links.FormalConnection.isPrimitiveOn_iff`
* `Published3.Links.FormalConnection.exists_isFormalHorizontalOn_iff`
-/

open KV.Ass
open scoped Manifold

namespace Published3.Links.FormalConnection

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Primitives are horizontal sections.**  If `θ` and `g` are the coefficients at the reversed
words of the one-form `Θ` and of the function `G` with values in formal series, then `g` is a
primitive of `θ` on a set exactly when `G` is a horizontal section of the connection `Θ` there. -/
theorem isPrimitiveOn_iff [Fintype X] {θ : List X → E → E →L[ℝ] 𝕜} {g : List X → E → 𝕜}
    {Θ : E → E →ₗ[ℝ] KV.Ass 𝕜 X} {G : E → KV.Ass 𝕜 X}
    (hθ : ∀ w x v, coeff w (Θ x v) = θ w.reverse x v) (hg : ∀ w x, coeff w (G x) = g w.reverse x)
    (s : Set E) :
    NilpotentConnection.IsPrimitiveOn θ g s ↔ IsFormalHorizontalOn 𝓘(ℝ, E) Θ G s := by
  have hG (w : List X) : (fun y => coeff w.reverse (G y)) = g w :=
    funext fun y => by rw [hg, List.reverse_reverse]
  have key (w : List X) (x v : E) : (∑ i ∈ Finset.range (w.length + 1),
      g (w.take i) x • θ (w.drop i) x) v = coeff w.reverse (Θ x v * G x) := by
    rw [coeff_mul, List.length_reverse, ← Finset.sum_range_reflect, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hθ, hg, List.take_reverse, List.drop_reverse, List.reverse_reverse, List.reverse_reverse,
      add_tsub_cancel_right, mul_comm]
    rfl
  refine Iff.trans ?_ isFormalHorizontalOn_iff_coeff.symm
  constructor
  · intro h x hx w
    obtain ⟨w, rfl⟩ := List.reverse_surjective w
    rw [hG]
    exact ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (h w x hx), key w x⟩
  · intro h w x hx
    obtain ⟨D, hD, hv⟩ := h x hx w.reverse
    rw [hG] at hD
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hD).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    exact (hv v).trans (key w x v).symm

/-- Every equation `dg = g θ` for families of coefficients is the equation of a horizontal
section. -/
theorem exists_isFormalHorizontalOn_iff [Fintype X] (θ : List X → E → E →L[ℝ] 𝕜)
    (g : List X → E → 𝕜) :
    ∃ (Θ : E → E →ₗ[ℝ] KV.Ass 𝕜 X) (G : E → KV.Ass 𝕜 X),
      (∀ w x v, coeff w (Θ x v) = θ w.reverse x v) ∧ (∀ w x, coeff w (G x) = g w.reverse x) ∧
        ∀ s, NilpotentConnection.IsPrimitiveOn θ g s ↔ IsFormalHorizontalOn 𝓘(ℝ, E) Θ G s := by
  choose F hF using fun c : List X → 𝕜 => exists_coeff_eq c
  have hΘ : ∀ x, ∃ Θ : E →ₗ[ℝ] KV.Ass 𝕜 X, ∀ w v, coeff w (Θ v) = θ w.reverse x v := fun x =>
    ⟨{ toFun := fun v => F fun w => θ w.reverse x v
       map_add' := fun u v => KV.Ass.ext fun w => by rw [map_add, hF, hF, hF, map_add]
       map_smul' := fun a v => KV.Ass.ext fun w => by
        rw [hF, map_smul, RingHom.id_apply, ← algebraMap_smul 𝕜 a (F _), map_smul, hF,
          algebraMap_smul] }, fun w v => hF _ w⟩
  choose Θ hΘ using hΘ
  have hG : ∀ w x, coeff w (F fun w => g w.reverse x) = g w.reverse x := fun w x => hF _ w
  exact ⟨Θ, _, fun w x v => hΘ x w v, hG, isPrimitiveOn_iff (fun w x v => hΘ x w v) hG⟩

end Published3.Links.FormalConnection
