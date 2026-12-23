/-
Lemmas of `TorusLoops`, with lighter imports.
-/
import Mathlib.Topology.Homotopy.Path

/-!
# Loops on the dual tori

The lemmas of `DiscEmbedding.Grope.TorusLoops` that the proofs of the Floer groups use.

## Main results

* `DiscEmbedding.homotopic_of_convex'`
* `DiscEmbedding.homotopic_trans_of_convex'`
-/

open Set Metric Function

open scoped unitInterval

noncomputable section

namespace DiscEmbedding

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {X : Type*} [TopologicalSpace X] {K : Set E} {g : E → X}

/-- Two paths read in a convex set with the same ends there are homotopic. -/
theorem homotopic_of_convex' (hK : Convex ℝ K) (hg : ContinuousOn g K) {x y : X}
    {γ γ' : Path x y} (a a' : I → E) (ha : Continuous a) (ha' : Continuous a')
    (haK : ∀ t, a t ∈ K) (ha'K : ∀ t, a' t ∈ K) (hγ : ∀ t, γ t = g (a t))
    (hγ' : ∀ t, γ' t = g (a' t)) (h0 : a 0 = a' 0) (h1 : a 1 = a' 1) : γ.Homotopic γ' := by
  have hmem : ∀ p : I × I, (1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a' p.2 ∈ K := fun p =>
    hK (haK _) (ha'K _) (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  refine ⟨{
    toFun := fun p => g ((1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a' p.2)
    continuous_toFun := hg.comp_continuous
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (ha.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (ha'.comp continuous_snd))) hmem
    map_zero_left := fun t => by simp [hγ]
    map_one_left := fun t => by simp [hγ']
    prop' := ?_ }⟩
  intro s t ht
  rcases ht with rfl | rfl
  · simp [← h0, hγ, ← add_smul]
  · simp [← h1, hγ, ← add_smul]

/-- A concatenation of two paths read in a convex set is homotopic to any path read there between
the same ends. -/
theorem homotopic_trans_of_convex' (hK : Convex ℝ K) (hg : ContinuousOn g K) {x y z : X}
    {γ₁ : Path x y} {γ₂ : Path y z} {γ : Path x z} (a₁ a₂ a : I → E) (h₁ : Continuous a₁)
    (h₂ : Continuous a₂) (h : Continuous a) (h₁K : ∀ t, a₁ t ∈ K) (h₂K : ∀ t, a₂ t ∈ K)
    (hK' : ∀ t, a t ∈ K) (hγ₁ : ∀ t, γ₁ t = g (a₁ t)) (hγ₂ : ∀ t, γ₂ t = g (a₂ t))
    (hγ : ∀ t, γ t = g (a t)) (h12 : a₁ 1 = a₂ 0) (h0 : a₁ 0 = a 0) (h1 : a₂ 1 = a 1) :
    (γ₁.trans γ₂).Homotopic γ := by
  let P₁ : Path (a₁ 0) (a₁ 1) := ⟨⟨a₁, h₁⟩, rfl, rfl⟩
  let P₂ : Path (a₁ 1) (a₂ 1) := ⟨⟨a₂, h₂⟩, h12.symm, rfl⟩
  refine homotopic_of_convex' hK hg (P₁.trans P₂) a (P₁.trans P₂).continuous h (fun t => ?_) hK'
    (fun t => ?_) hγ (by rw [(P₁.trans P₂).source, h0]) (by rw [(P₁.trans P₂).target, h1])
  · rw [Path.trans_apply]
    split_ifs
    exacts [h₁K _, h₂K _]
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hγ₁ _, hγ₂ _]

end Convex

end DiscEmbedding
