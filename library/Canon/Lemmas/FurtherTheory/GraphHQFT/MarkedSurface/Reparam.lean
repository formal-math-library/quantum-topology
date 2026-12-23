/-
Paths that are run through differently.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Paths that are run through differently

## Main results

* `FurtherTheory.GraphHQFT.exists_homotopy_reparam`: such a path is homotopic to the given one along
  it, so that the approach to the end is kept.
-/

open Set Filter Topology
open scoped unitInterval

namespace FurtherTheory.GraphHQFT

/-- A path `δ` that runs through `γ` differently, but not to the end before the time `1`, is
homotopic to `γ` along `γ`. -/
theorem exists_homotopy_reparam {Y : Type*} [TopologicalSpace Y] {y y' : Y} (γ δ : Path y y')
    (θ : C(I, I)) (h₀ : θ 0 = 0) (h₁ : ∀ t, θ t = 1 ↔ t = 1) (hδ : ∀ t, δ t = γ (θ t)) :
    ∃ H : γ.Homotopy δ, (∀ s, ∀ t < 1, ∃ u < 1, H (s, t) = γ u) ∧
      ∀ s, Tendsto H (𝓝 s ×ˢ 𝓝[<] 1) (map γ (𝓝[<] 1)) := by
  let q : I × I → I := fun z => ⟨(1 - z.1) * z.2 + z.1 * θ z.2,
    (convex_Icc (0 : ℝ) 1) z.2.2 (θ z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)⟩
  have hq : Continuous q := by fun_prop
  have hq₁ : ∀ s t, t < 1 → q (s, t) < 1 := fun s t ht => by
    have h : (t : ℝ) < 1 := ht
    have h' : (θ t : ℝ) < 1 := lt_of_le_of_ne (θ t).2.2 fun h => ht.ne ((h₁ t).1 (Subtype.ext h))
    change (1 - (s : ℝ)) * t + s * θ t < 1
    rcases s.2.1.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      linarith
    · have := mul_lt_mul_of_pos_left h' h₀
      have := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 s.2.2)
      linarith
  refine ⟨⟨⟨⟨fun z => γ (q z), γ.continuous.comp hq⟩, fun t => ?_, fun t => ?_⟩,
    fun s t ht => ?_⟩, fun s t ht => ⟨_, hq₁ s t ht, rfl⟩, fun s => ?_⟩
  · exact congrArg γ (Subtype.ext (by simp [q]))
  · exact (congrArg γ (Subtype.ext (by simp [q]))).trans (hδ t).symm
  · refine congrArg γ (Subtype.ext ?_)
    rcases ht with rfl | rfl
    · simp [q, h₀]
    · simp [q, (h₁ 1).2 rfl]
  · refine tendsto_map.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : q (s, 1) = 1 := Subtype.ext (by simp [q, (h₁ 1).2 rfl])
      refine (hq.tendsto' (s, 1) 1 h).mono_left ?_
      rw [nhds_prod_eq]
      exact prod_mono le_rfl nhdsWithin_le_nhds
    · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with z hz
      exact hq₁ z.1 z.2 hz.2

/-- The product of three paths, with the first two or the last two first. -/
theorem exists_homotopy_assoc {Y : Type*} [TopologicalSpace Y] {y₀ y₁ y₂ y₃ : Y} (β : Path y₀ y₁)
    (δ : Path y₁ y₂) (γ : Path y₂ y₃) :
    ∃ H : (β.trans (δ.trans γ)).Homotopy ((β.trans δ).trans γ),
      (∀ s, ∀ t < 1, ∃ u < 1, H (s, t) = β.trans (δ.trans γ) u) ∧
        ∀ s, Tendsto H (𝓝 s ×ˢ 𝓝[<] 1) (map (β.trans (δ.trans γ)) (𝓝[<] 1)) := by
  refine exists_homotopy_reparam _ _
    ⟨fun t => ⟨_, Path.Homotopy.transAssocReparamAux_mem_I t⟩, by fun_prop⟩
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero) (fun t => ?_) fun t =>
      DFunLike.congr_fun (Path.Homotopy.trans_assoc_reparam β δ γ) t
  simp only [ContinuousMap.coe_mk, Subtype.ext_iff, Path.Homotopy.transAssocReparamAux]
  change _ = (1 : ℝ) ↔ (t : ℝ) = 1
  split_ifs <;> constructor <;> intro h <;> linarith

end FurtherTheory.GraphHQFT
