/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.PartitionUnitary
import Canon.Lemmas.KTheory.PushForward.Absorbing

/-!
# Tensor products on which unitary operators can be glued

Two Hilbert spaces are factors of one Hilbert space with a slicing.

## Main results

* `KTheory.Slicing.exists_tensor`: factors of a Hilbert space with a slicing.
-/

open Set

noncomputable section

namespace KTheory.Slicing

variable {H K₀ K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Factors of a Hilbert space with a slicing.**  If `K₀` is its own tensor product with `H`, so
is every Hilbert space `K` with a slicing by `K₀`, and the unitary operators of `H` act through
those of `K₀`. -/
theorem exists_tensor (S : Slicing K₀ K) {T : H →ₗ[ℂ] K₀ →ₗ[ℂ] K₀}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H × K₀ => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ (L : unitary (H →L[ℂ] H) →* unitary (K₀ →L[ℂ] K₀)) (T' : H →ₗ[ℂ] K →ₗ[ℂ] K),
      (∀ a u, L (phase a * u) = phase a * L u) ∧
      (∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H →L[ℂ] H)) (s : Set Y),
        IsStrongOn u s → IsStrongOn (fun y => L (u y)) s) ∧
      (∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : H × K => T' q.1 q.2)).topologicalClosure = ⊤ ∧
      ∀ u v w, (S.leftUnitary (L u) : K →L[ℂ] K) (T' v w) = T' ((u : H →L[ℂ] H) v) w := by
  obtain ⟨θ, hθ, hp, hs⟩ := exists_tensorUnitary hT hd
  let B : H →L[ℂ] K₀ →L[ℂ] K₀ := T.mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    exact (norm_tensor_eq hT x y).le
  have hB : ∀ v v', star (B v) * B v' = (inner ℂ v v' : ℂ) • 1 := fun v v' =>
    ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun z => by
      change inner ℂ z (ContinuousLinearMap.adjoint (B v) (B v' w)) = inner ℂ z (inner ℂ v v' • w)
      rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
      exact hT v v' z w
  refine ⟨θ.comp (MonoidHom.inl _ _), ContinuousLinearMap.coeLM ℂ ∘ₗ S.left.toLinearMap ∘ₗ
    B.toLinearMap, fun a u => ?_, fun u s hu => hs u (fun _ => 1) s hu (isStrongOn_const 1 s),
    fun v v' w w' => ?_, ?_, fun u v w => ?_⟩
  · have := hp a 0 u 1
    rwa [phase_zero, one_mul, add_zero] at this
  · change inner ℂ (S.left (B v) w) (S.left (B v') w') = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← S.left_star]
    change inner ℂ w ((S.left (star (B v)) * S.left (B v')) w') = _
    rw [← map_mul, hB, map_smul, map_one]
    exact inner_smul_right _ _ _
  · have h := S.dense_left (range B) (top_unique (hd.ge.trans (Submodule.topologicalClosure_mono
      (Submodule.span_mono (by
        rintro _ ⟨q, rfl⟩
        exact ⟨_, ⟨q.1, rfl⟩, q.2, rfl⟩)))))
    refine top_unique (h.ge.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_)))
    rintro _ ⟨_, ⟨v, rfl⟩, w, rfl⟩
    exact ⟨(v, w), rfl⟩
  · change (S.left (θ (u, 1) : K₀ →L[ℂ] K₀) * S.left (B v)) w = S.left (B ((u : H →L[ℂ] H) v)) w
    rw [← map_mul]
    congr 2
    exact ContinuousLinearMap.ext fun z => hθ u 1 v z

end KTheory.Slicing
