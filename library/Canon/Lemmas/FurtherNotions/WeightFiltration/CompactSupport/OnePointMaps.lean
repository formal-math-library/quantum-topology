/-
Maps of one-point compactifications induced by closed and by open embeddings.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Maps of one-point compactifications

A closed embedding extends to the one-point compactifications. An open embedding gives a map in the
other direction, which collapses the complement of its image to the point at infinity.

## Main results

* `FurtherNotions.WeightFiltration.exists_onePointMap`: the extension of a closed embedding.
* `FurtherNotions.WeightFiltration.exists_onePointCollapse`: the collapse onto an open subspace.
-/

namespace FurtherNotions.WeightFiltration

open Filter Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A closed embedding extends to an injective map of the one-point compactifications. -/
theorem exists_onePointMap {φ : M → N} (hφ : IsClosedEmbedding φ) :
    ∃ f : C(OnePoint M, OnePoint N), Function.Injective f ∧ f OnePoint.infty = OnePoint.infty ∧
      ∀ x : M, f x = φ x := by
  refine ⟨⟨OnePoint.map φ, OnePoint.continuous_map hφ.continuous ?_⟩,
    Option.map_injective hφ.injective, rfl, fun _ => rfl⟩
  exact (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 fun s hs =>
    ⟨φ ⁻¹' s, ⟨hs.1.preimage hφ.continuous, hφ.isCompact_preimage hs.2⟩, fun _ => id⟩

/-- An open embedding into a Hausdorff space gives a map of the one-point compactifications in the
other direction, which sends all points outside its image to infinity. -/
theorem exists_onePointCollapse [T2Space M] {φ : N → M} (hφ : IsOpenEmbedding φ) :
    ∃ f : C(OnePoint M, OnePoint N), (∀ y : N, f (φ y) = y) ∧
      ∀ x ∉ range fun y : N => (φ y : OnePoint M), f x = OnePoint.infty := by
  have hinj : Function.Injective fun y : N => (φ y : OnePoint M) :=
    OnePoint.coe_injective.comp hφ.injective
  let f : OnePoint M → OnePoint N := Function.extend (fun y : N => (φ y : OnePoint M)) (↑)
    fun _ => OnePoint.infty
  have h₁ (y : N) : f (φ y) = y := hinj.extend_apply _ _ y
  have h₂ (x) (hx : x ∉ range fun y : N => (φ y : OnePoint M)) : f x = OnePoint.infty :=
    Function.extend_apply' _ _ _ hx
  have key (V : Set N) : f ⁻¹' ((↑) '' V) = (↑) '' (φ '' V) := by
    ext x
    by_cases hx : x ∈ range fun y : N => (φ y : OnePoint M)
    · obtain ⟨y, rfl⟩ := hx
      simp [h₁, hφ.injective.eq_iff]
    · simp only [mem_preimage, h₂ x hx, mem_image]
      constructor
      · rintro ⟨_, -, h⟩
        exact absurd h (OnePoint.coe_ne_infty _)
      · rintro ⟨_, ⟨y, -, rfl⟩, rfl⟩
        exact absurd ⟨y, rfl⟩ hx
  refine ⟨⟨f, continuous_def.2 fun U hU => ?_⟩, h₁, h₂⟩
  by_cases h : OnePoint.infty ∈ U
  · obtain ⟨V, hV⟩ : ∃ V : Set N, (↑) '' V = Uᶜ :=
      subset_range_iff_exists_image_eq.1 fun x hx =>
        OnePoint.ne_infty_iff_exists.1 fun hx' => hx (hx' ▸ h)
    have hc := OnePoint.isClosed_image_coe.1 (hV ▸ hU.isClosed_compl)
    have hK := hc.2.image hφ.continuous
    rw [← isClosed_compl_iff, ← preimage_compl, ← hV, key]
    exact OnePoint.isClosed_image_coe.2 ⟨hK.isClosed, hK⟩
  · obtain ⟨V, rfl⟩ : ∃ V : Set N, (↑) '' V = U :=
      subset_range_iff_exists_image_eq.1 fun x hx =>
        OnePoint.ne_infty_iff_exists.1 fun hx' => h (hx' ▸ hx)
    rw [key]
    exact OnePoint.isOpen_image_coe.2 (hφ.isOpenMap _ (OnePoint.isOpen_image_coe.1 hU))

end FurtherNotions.WeightFiltration
