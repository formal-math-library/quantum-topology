/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.TwistingFibre

/-!
# Sections over an open subspace

The sections over an open subspace, extended by zero, are the sections that vanish elsewhere.

## Main results

* `KTheory.CompactOperatorBundle.extendByZero_eq_iff`: the extension is the only section with the
  given values over the open subspace that vanishes elsewhere.
* `KTheory.CompactOperatorBundle.range_extendByZero`: the sections that are extensions.
-/

open Topology

namespace KTheory.CompactOperatorBundle

variable {G X Y Z H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

attribute [local instance high] pullbackFramesAction

omit [ContinuousSMul G Y] [ContinuousSMul G Z] [T2Space Z] in
/-- The frames over the open subspace are those in the image of the map of frames. -/
theorem exists_frameMap_eq_iff (r : τ.PullbackFrames b) :
    (∃ q, τ.frameMap a b j hab q = r) ↔ r.1.1 ∈ Set.range j.1 :=
  ⟨fun ⟨q, hq⟩ => ⟨q.1.1, congrArg (fun r : τ.PullbackFrames b => r.1.1) hq⟩, fun ⟨y, hy⟩ =>
    ⟨⟨(y, r.1.2), ((hab y).symm.trans (congrArg b.1 hy)).trans r.2⟩, Subtype.ext (Prod.ext hy rfl)⟩⟩

/-- **Extension by zero** of a section over an open subspace: the only section with the same values
over the subspace that vanishes elsewhere. -/
theorem extendByZero_eq_iff (s : (τ.pullback a).sectionAlgebra)
    (t : (τ.pullback b).sectionAlgebra) : τ.extendByZero a b j hab hj s = t ↔
      (∀ q, t.1 (τ.frameMap a b j hab q) = s.1 q) ∧
        ∀ r : τ.PullbackFrames b, r.1.1 ∉ Set.range j.1 → t.1 r = 0 := by
  have he := (τ.isOpenEmbedding_frameMap a b j hab hj).injective
  refine ⟨?_, fun ⟨h, h'⟩ => Subtype.ext (funext fun r => ?_)⟩
  · rintro rfl
    exact ⟨he.extend_apply _ _, fun r hr =>
      Function.extend_apply' _ _ _ fun h => hr ((τ.exists_frameMap_eq_iff a b j hab r).1 h)⟩
  · by_cases hr : r.1.1 ∈ Set.range j.1
    · obtain ⟨q, rfl⟩ := (τ.exists_frameMap_eq_iff a b j hab r).2 hr
      exact (he.extend_apply _ _ q).trans (h q).symm
    · exact (Function.extend_apply' _ _ _ fun h =>
        hr ((τ.exists_frameMap_eq_iff a b j hab r).1 h)).trans (h' r hr).symm

/-- **The sections over an open subspace** are the sections of the whole space that vanish
elsewhere. -/
theorem range_extendByZero : Set.range (τ.extendByZero a b j hab hj) =
    {t | ∀ r : τ.PullbackFrames b, r.1.1 ∉ Set.range j.1 → t.1 r = 0} := by
  refine Set.ext fun t =>
    ⟨fun ⟨s, hs⟩ => ((τ.extendByZero_eq_iff a b j hab hj s t).1 hs).2, fun ht => ?_⟩
  have he := τ.isOpenEmbedding_frameMap a b j hab hj
  obtain ⟨hc, hk, hu, hv⟩ := t.2
  refine ⟨⟨t.1 ∘ τ.frameMap a b j hab, hc.comp he.continuous, fun q => hk _,
    fun q u => hu (τ.frameMap a b j hab q) u, fun ε hε => ?_⟩,
    (τ.extendByZero_eq_iff a b j hab hj _ t).2 ⟨fun _ => rfl, ht⟩⟩
  obtain ⟨K, hK, hKε⟩ := hv ε hε
  have hC : IsClosed ((τ.pullback b).proj '' {r | ‖t.1 r‖ < ε})ᶜ :=
    ((τ.pullback b).isOpenMap_proj _ (isOpen_lt hc.norm continuous_const)).isClosed_compl
  refine ⟨_, (hj.isInducing.isCompact_preimage_iff ?_).2 (hK.inter_right hC), fun q hq => ?_⟩
  · rintro z ⟨-, hz⟩
    by_contra hj'
    obtain ⟨r, rfl⟩ := (τ.pullback b).surjective_proj z
    exact hz ⟨r, by rwa [Set.mem_ofPred_eq, ht r hj', norm_zero], rfl⟩
  · by_cases h : j.1 q.1.1 ∈ K
    · obtain ⟨r, hr, hrq⟩ := not_not.1 fun h' => hq ⟨h, h'⟩
      obtain ⟨u, hu'⟩ := (τ.pullback b).exists_act_eq r (τ.frameMap a b j hab q) hrq
      rw [Function.comp_apply, ← hu', hu, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
        CStarRing.norm_coe_unitary_mul]
      exact hr
    · exact hKε _ h

end KTheory.CompactOperatorBundle
