/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Bracketing
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The exchange of the last two factors of a triple product of twistings

If a twisting is the product of three, multiplied from the left, and the first and the third have a
product, it is also the product of this one with the second, with the same products of classes.

## Main results

* `KTheory.exists_tensorSpace`: Hilbert spaces have a tensor product.
* `KTheory.CompactOperatorBundle.Pairing.exists_exchange`: the exchange.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory

/-- **Two Hilbert spaces have a tensor product**: the completion of the algebraic one. -/
theorem exists_tensorSpace (H₁ H₂ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [Nontrivial H₂] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H),
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
        (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤ := by
  let ι : H₁ ⊗[ℂ] H₂ →ₗ[ℂ] UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
    UniformSpace.Completion.toComplL.toLinearMap
  refine ⟨UniformSpace.Completion (H₁ ⊗[ℂ] H₂), inferInstance, inferInstance, inferInstance, ?_,
    (TensorProduct.mk ℂ H₁ H₂).compr₂ ι, fun v v' w w' => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
    obtain ⟨w, hw⟩ := exists_ne (0 : H₂)
    refine ⟨ι (v ⊗ₜ w), 0, fun h => ?_⟩
    have h' : ‖v ⊗ₜ[ℂ] w‖ = 0 := by
      rw [← UniformSpace.Completion.norm_coe]
      exact (congrArg norm h).trans norm_zero
    simp [hv, hw] at h'
  · exact (UniformSpace.Completion.inner_coe _ _).trans (TensorProduct.inner_tmul _ _ _ _ _)
  · have h : Submodule.span ℂ (Set.range fun q : H₁ × H₂ =>
        (TensorProduct.mk ℂ H₁ H₂).compr₂ ι q.1 q.2) = LinearMap.range ι := by
      rw [← Submodule.map_top, ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
      congr 1
      ext x
      simp
    rw [h, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact UniformSpace.Completion.denseRange_coe

namespace EquivariantMap

variable {G X₁ X₂ X : Type*} [Group G] [TopologicalSpace X₁] [MulAction G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [TopologicalSpace X] [MulAction G X]

/-- The equivariant map with exchanged arguments. -/
def flip (f : EquivariantMap G (X₁ × X₂) X) : EquivariantMap G (X₂ × X₁) X :=
  ⟨f.1.comp ContinuousMap.prodSwap, fun k q => f.2 k q.swap⟩

/-- It is a homeomorphism with the given map. -/
theorem isHomeomorph_flip {f : EquivariantMap G (X₁ × X₂) X} (hf : IsHomeomorph f.1) :
    IsHomeomorph (flip f).1 :=
  hf.comp (Homeomorph.prodComm X₂ X₁).isHomeomorph

end EquivariantMap

namespace CompactOperatorBundle.Pairing

open EquivariantMap

variable {G X₁ X₂ X₃ X₁₂ X₁₃ X H₁ H₂ H₃ H₁₂ H₁₃ H P₁ P₂ P₃ P₁₂ P₁₃ P : Type}
  [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  [TopologicalSpace X₁₂] [MulAction G X₁₂] [ContinuousSMul G X₁₂]
  [TopologicalSpace X₁₃] [MulAction G X₁₃] [ContinuousSMul G X₁₃]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] [Nontrivial H₁₂]
  [NormedAddCommGroup H₁₃] [InnerProductSpace ℂ H₁₃] [CompleteSpace H₁₃] [Nontrivial H₁₃]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] [TopologicalSpace P₁₂] [MulAction G P₁₂]
  [TopologicalSpace P₁₃] [MulAction G P₁₃] [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ₃ : CompactOperatorBundle G X₃ H₃ P₃} {τ₁₂ : CompactOperatorBundle G X₁₂ H₁₂ P₁₂}
  {τ₁₃ : CompactOperatorBundle G X₁₃ H₁₃ P₁₃} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X₁₂} {g : EquivariantMap G (X₁₂ × X₃) X}

/-- **The exchange of the last two factors** of a triple product. -/
theorem exists_exchange (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    {f' : EquivariantMap G (X₁ × X₃) X₁₃} (μ' : Pairing τ₁ τ₃ τ₁₃ f')
    {g' : EquivariantMap G (X₁₃ × X₂) X} (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1)
    (hf' : IsHomeomorph f'.1) (hg' : IsHomeomorph g'.1)
    (h : ∀ x₁ x₂ x₃, g'.1 (f'.1 (x₁, x₃), x₂) = g.1 (f.1 (x₁, x₂), x₃)) :
    ∃ ν' : Pairing τ₁₃ τ₂ τ g', ∀ {x y w a b z}, μ.IsProduct x y a → ν.IsProduct a w z →
      μ'.IsProduct x w b → ν'.IsProduct b y z := by
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensorSpace H₂ H₃
  let e : EquivariantMap G (X₂ × X₃) (X₂ × X₃) := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  have he : IsHomeomorph e.1 := IsHomeomorph.id
  obtain ⟨R, _, _, σ, ⟨κ⟩⟩ := exists_pairing_of_tensor τ₂ τ₃ hT hd e he
  let g₁ : EquivariantMap G (X₁ × (X₂ × X₃)) X :=
    ⟨⟨fun q => g.1 (f.1 (q.1, q.2.1), q.2.2), by fun_prop⟩, fun k q =>
      (congrArg (fun t => g.1 (t, k • q.2.2)) (f.2 k (q.1, q.2.1))).trans
        (g.2 k (f.1 (q.1, q.2.1), q.2.2))⟩
  have hg₁ : IsHomeomorph g₁.1 := (hg.comp (hf.prodMap IsHomeomorph.id)).comp
    (Homeomorph.prodAssoc X₁ X₂ X₃).symm.isHomeomorph
  obtain ⟨ν₁, h₁⟩ := exists_isAssociated μ ν κ (g' := g₁) he fun _ _ _ => rfl
  obtain ⟨ν₂, h₂⟩ := exists_isAssociated κ (ν₁.exchange (f' := flip g₁) fun _ _ => rfl)
    (μ'.exchange (f' := flip f') fun _ _ => rfl) (g' := flip g') (isHomeomorph_flip hf')
    fun _ _ _ => h _ _ _
  refine ⟨ν₂.exchange fun _ _ => rfl, fun ha hz hb => ?_⟩
  obtain ⟨c, hc⟩ :=
    (κ.existsUnique_isProduct he ha.augmentation_right hz.augmentation_right).exists
  exact (IsProduct.assoc h₂ (isHomeomorph_flip hg') hc (hb.comm (fun _ _ => rfl) rfl rfl)
    ((IsProduct.assoc h₁ hg₁ ha hc hz).comm (fun _ _ => rfl) rfl rfl)).comm
      (fun _ _ => rfl) rfl rfl

end CompactOperatorBundle.Pairing

end KTheory
