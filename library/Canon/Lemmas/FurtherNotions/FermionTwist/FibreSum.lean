import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Covering.Basic

/-!
# Sums over the fibres of a covering

## Main results

* `IsEvenlyCovered.eventually_sum_eq`: the sum over a fibre of a locally constant function is
  locally constant.
-/

open Filter Topology

theorem IsEvenlyCovered.eventually_sum_eq {X S I M : Type*} [TopologicalSpace X]
    [TopologicalSpace S] [TopologicalSpace I] [AddCommMonoid M] {q : X → S}
    [∀ t, Fintype {x // q x = t}] {s : S} (h : IsEvenlyCovered q s I) {g : X → M}
    (hg : ∀ x, q x = s → ∀ᶠ y in 𝓝 x, g y = g x) :
    ∀ᶠ t in 𝓝 s, ∑ x : {x // q x = t}, g x = ∑ x : {x // q x = s}, g x := by
  obtain ⟨_, U, hs, hU, -, H, hH⟩ := h
  let i (t : U) (k : I) : {x // q x = t} := ⟨H.symm (t, k), by simp [← hH]⟩
  have hi (t : U) : Function.Bijective (i t) := by
    refine ⟨fun k l e => ?_, fun x => ?_⟩
    · have e : (H.symm (t, k)).1 = (H.symm (t, l)).1 := congrArg (fun x => x.1) e
      exact congrArg Prod.snd (H.symm.injective (Subtype.ext e))
    · let x' : q ⁻¹' U := ⟨x, (congrArg (· ∈ U) x.2).mpr t.2⟩
      have e : H.symm (t, (H x').2) = x' :=
        H.symm_apply_eq.2 (Prod.ext (Subtype.ext (x.2.symm.trans (hH x').symm)) rfl)
      exact ⟨(H x').2, Subtype.ext (congrArg (fun x => x.1) e)⟩
  have := Finite.of_injective _ (hi ⟨s, hs⟩).1
  have := Fintype.ofFinite I
  have h (k : I) : ∀ᶠ t in 𝓝 (⟨s, hs⟩ : U), g (i t k) = g (i ⟨s, hs⟩ k) := by
    have hc : Continuous fun t : U => (H.symm (t, k)).1 := by fun_prop
    exact hc.continuousAt.eventually (hg _ (i ⟨s, hs⟩ k).2)
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨s, hs⟩, eventually_map]
  filter_upwards [eventually_all.2 h] with t ht
  rw [← (hi t).sum_comp, ← (hi ⟨s, hs⟩).sum_comp]
  exact Finset.sum_congr rfl fun k _ => ht k
