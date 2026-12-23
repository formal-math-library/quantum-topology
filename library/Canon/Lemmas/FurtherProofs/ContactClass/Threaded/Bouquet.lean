/-
Embedded loops at one point of a three-manifold.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Loops that meet in one point

Immersed loops at a point of a three-manifold that have no other double points are moved by
diffeomorphisms.  Near a piece of one loop that misses the point there are no points of the others.

## Main definitions

* `FurtherProofs.ContactClass.IsBouquet w γ`: the loops `γ k` at `w` meet nowhere else.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ : Type*}
  {w : M} {γ : κ → ℝ → M}

/-- The curves `γ k`, with parameters in the unit interval, are immersed loops at `w` with no other
double points. -/
structure IsBouquet (w : M) (γ : κ → ℝ → M) : Prop where
  /-- The loops are smooth. -/
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k)
  /-- The loops are immersed. -/
  mfderiv_ne_zero : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u ≠ 0
  /-- The loops begin at the point. -/
  apply_zero : ∀ k, γ k 0 = w
  /-- The loops end at the point. -/
  apply_one : ∀ k, γ k 1 = w
  /-- The loops meet nowhere else. -/
  eq_of_eq : ∀ k l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, γ k u = γ l u' → k = l ∧ u = u'

/-- Diffeomorphisms move such loops. -/
theorem IsBouquet.mapDiffeo (h : IsBouquet w γ) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsBouquet (Φ w) fun k u => Φ (γ k u) where
  contMDiff k := Φ.contMDiff.comp (h.contMDiff k)
  mfderiv_ne_zero k u hu h0 := h.mfderiv_ne_zero k u hu (by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (Φ.symm ∘ fun u => Φ (γ k u)) u _ :=
      (Φ.symm.mdifferentiable (by simp) _).hasMFDerivAt.comp u
        ((Φ.contMDiff.comp (h.contMDiff k)).mdifferentiable (by simp) u).hasMFDerivAt
    rw [show (Φ.symm ∘ fun u => Φ (γ k u)) = γ k from
      funext fun u => Φ.symm_apply_apply (γ k u)] at h1
    rw [h1.mfderiv]
    exact (congrArg _ h0).trans (ContinuousLinearMap.comp_zero _))
  apply_zero k := congrArg Φ (h.apply_zero k)
  apply_one k := congrArg Φ (h.apply_one k)
  eq_of_eq k l u hu u' hu' he := h.eq_of_eq k l u hu u' hu' (Φ.injective he)

/-- Near a piece of one loop there is only this loop. -/
theorem IsBouquet.eventually_mem_image [T2Space M] [Finite κ] (h : IsBouquet w γ) {k : κ}
    {A V : Set ℝ} (hA : A ⊆ Ioo 0 1) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∀ᶠ x in 𝓝ˢ (γ k '' A), x ∈ ⋃ l, γ l '' Icc 0 1 → x ∈ γ k '' V := by
  have hD : IsCompact (⋃ l, γ l '' (Icc 0 1 \ {u | l = k ∧ u ∈ V})) := isCompact_iUnion fun l =>
    (isCompact_Icc.diff (isOpen_const.and hV)).image (h.contMDiff l).continuous
  filter_upwards [hD.isClosed.isOpen_compl.mem_nhdsSet.2 (by
    rintro _ ⟨u, hu, rfl⟩ hx
    obtain ⟨l, v, hv, hvu⟩ := mem_iUnion.1 hx
    obtain ⟨rfl, rfl⟩ := h.eq_of_eq k l u (hA hu) v hv.1 hvu.symm
    exact hv.2 ⟨rfl, hAV hu⟩)] with x hx hxΓ
  obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 hxΓ
  by_contra h1
  exact hx (mem_iUnion.2 ⟨l, v, ⟨hv, fun h2 => h1 ⟨v, h2.2, h2.1 ▸ rfl⟩⟩, rfl⟩)

end FurtherProofs.ContactClass
