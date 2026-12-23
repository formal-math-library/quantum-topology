/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames

/-!
# The squares around the unit of a torus

The squares around the unit of a product of tori are open.  An open subspace of a Hausdorff space is
the part with finite values of a map to its one-point compactification.

## Main results

* `KTheory.isOpenEmbedding_torusChart`: the squares are open.
* `KTheory.exists_collapse`: the collapse of the complement of an open subspace.
-/

noncomputable section

open Topology
open scoped OnePoint

namespace KTheory

/-- The directions of the tori are locally compact. -/
instance {K κ : Type} [Finite κ] : LocallyCompactSpace (TorusPlane K κ) :=
  inferInstanceAs (LocallyCompactSpace ((κ → ℝ) × (κ → ℝ)))

/-- **The collapse of the complement of an open subspace.** -/
theorem exists_collapse {U X : Type*} [TopologicalSpace U] [TopologicalSpace X] [T2Space X]
    {e : U → X} (he : IsOpenEmbedding e) :
    ∃ C : C(X, OnePoint U), (∀ u, C (e u) = u) ∧ ∀ x ∉ Set.range e, C x = ∞ := by
  classical
  let C : X → OnePoint U := Function.extend e (↑) fun _ => ∞
  have h₁ : ∀ u, C (e u) = u := he.injective.extend_apply _ _
  have h₂ : ∀ x ∉ Set.range e, C x = ∞ := fun x hx => Function.extend_apply' _ _ _ hx
  refine ⟨⟨C, ⟨fun s hs => ?_⟩⟩, h₁, h₂⟩
  rw [OnePoint.isOpen_def] at hs
  have h₃ : ∀ x, C x ∉ s ↔ x ∈ e '' ((↑) ⁻¹' s)ᶜ ∨ x ∉ Set.range e ∧ (∞ : OnePoint U) ∉ s :=
    fun x => by
      by_cases hx : x ∈ Set.range e
      · obtain ⟨u, rfl⟩ := hx
        simp [h₁, he.injective.eq_iff]
      · have : x ∉ e '' ((↑) ⁻¹' s)ᶜ := fun h => hx (Set.image_subset_range _ _ h)
        simp [h₂ x hx, hx, this]
  by_cases h : (∞ : OnePoint U) ∈ s
  · convert ((hs.1 h).image he.continuous).isClosed.isOpen_compl using 1
    ext x
    have := h₃ x
    simp only [h, not_true, and_false, or_false] at this
    exact not_iff_not.1 (this.trans not_not.symm)
  · convert he.isOpenMap _ hs.2 using 1
    ext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hx
      simp [h₁, he.injective.eq_iff]
    · have : x ∉ e '' ((↑) ⁻¹' s) := fun h => hx (Set.image_subset_range _ _ h)
      simp [h₂ x hx, h, this]

section

variable {r : ℝ → ℝ} (hr : Continuous r) (hmono : StrictMono r) (hπ : ∀ t, |r t| < Real.pi)
include hr hmono hπ

/-- The interval around the unit of the circle is open. -/
theorem isOpenEmbedding_exp_comp : IsOpenEmbedding fun t => Circle.exp (r t) := by
  have hc : (Set.range r).OrdConnected := (isPreconnected_range hr).ordConnected
  have h : IsOpenEmbedding r := ⟨hmono.isEmbedding_of_ordConnected hc, isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨t, rfl⟩
    exact Filter.mem_of_superset
      (Icc_mem_nhds (hmono (sub_one_lt t)) (hmono (lt_add_one t)))
      (hc.out ⟨_, rfl⟩ ⟨_, rfl⟩)⟩
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun s t hst => hmono.injective ?_)
    (isLocalHomeomorph_circleExp.isOpenMap.comp h.isOpenMap)
  have h' : ∀ t, r t ∈ Set.Ioc (-Real.pi) Real.pi := fun t =>
    ⟨(abs_lt.1 (hπ t)).1, (abs_lt.1 (hπ t)).2.le⟩
  exact Circle.exp_injOn_Ioc (by linarith [Real.pi_pos]) (h' s) (h' t) hst

/-- The squares around the unit are open. -/
theorem isOpenEmbedding_torusChart_self {K κ : Type} [Group K] [TopologicalSpace K] [Fintype κ] :
    IsOpenEmbedding (torusChart K κ hr).1 :=
  (IsOpenEmbedding.piMap fun _ : κ => isOpenEmbedding_exp_comp hr hmono hπ).prodMap
    (IsOpenEmbedding.piMap fun _ : κ => isOpenEmbedding_exp_comp hr hmono hπ)

/-- **The squares around the unit, times a space, are open.** -/
theorem isOpenEmbedding_torusChart {K κ : Type} [Group K] [TopologicalSpace K] [Fintype κ]
    (W : Type) [TopologicalSpace W] :
    IsOpenEmbedding (Prod.map (torusChart K κ hr).1 (id : W → W)) :=
  (isOpenEmbedding_torusChart_self hr hmono hπ).prodMap IsOpenEmbedding.id

end

end KTheory

end
