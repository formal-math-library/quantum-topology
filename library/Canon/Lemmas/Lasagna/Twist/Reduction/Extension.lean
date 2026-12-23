/-
Smooth extensions of functions given along embedded closed curves.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extensions from closed curves

Finitely many smooth periodic curves with nowhere vanishing velocity and no other double points
have near each of their points a linear function whose restriction to the curve is a parameter.
A smooth periodic function of the parameter is therefore the restriction of a smooth function of
the space, by a partition of unity.

## Main results

* `Lasagna.exists_contDiff_extension`: the extension.
-/

open Set Filter Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Lasagna

/-- **Extension from closed curves.**  Functions given smoothly and periodically along the
parameters of disjointly embedded closed curves extend smoothly to the space. -/
theorem exists_contDiff_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {c : Fin n → ℝ → E} {V : Fin n → ℝ → F} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hcp : ∀ i, Periodic (c i) (2 * Real.pi)) (hd : ∀ i t, deriv (c i) t ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hVp : ∀ i, Periodic (V i) (2 * Real.pi)) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ ∀ i t, G (c i t) = V i t := by
  classical
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  let T : E → Set F := fun y => {w | ∀ i t, c i t = y → w = V i t}
  have hT : ∀ y, Convex ℝ (T y) := fun y u hu u' hu' a b _ _ hab i t h => by
    rw [hu i t h, hu' i t h, ← add_smul, hab, one_smul]
  -- a parameter may be taken in one period
  have hred : ∀ i t, ∃ t' ∈ Icc (0 : ℝ) (2 * Real.pi), c i t' = c i t ∧ V i t' = V i t := fun i t => by
    have hm := sub_toIcoDiv_zsmul_mem_Ico hπ 0 t
    rw [zero_add] at hm
    exact ⟨_, ⟨hm.1, hm.2.le⟩, (hcp i).sub_zsmul_eq _, (hVp i).sub_zsmul_eq _⟩
  have hloc : ∀ y : E, ∃ U ∈ 𝓝 y, ∃ g : E → F,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g U ∧ ∀ z ∈ U, g z ∈ T z := by
    intro y
    by_cases hy : ∃ i t, c i t = y
    · obtain ⟨i₀, s₀, rfl⟩ := hy
      set φ := innerSL ℝ (deriv (c i₀) s₀) with hφ
      let ψ : ℝ → ℝ := fun s => φ (c i₀ s)
      have hψ : ContDiff ℝ ∞ ψ := φ.contDiff.comp (hc i₀)
      have hψd : ∀ s, HasDerivAt ψ (φ (deriv (c i₀) s)) s := fun s =>
        φ.hasFDerivAt.comp_hasDerivAt s ((hc i₀).differentiable (by simp) s).hasDerivAt
      have hne : φ (deriv (c i₀) s₀) ≠ 0 := by
        rw [hφ, innerSL_apply_apply]
        exact (real_inner_self_pos.2 (hd i₀ s₀)).ne'
      let P := hψ.contDiffAt.toOpenPartialHomeomorph ψ
        ((hψd s₀).hasFDerivAt_equiv hne) (by simp)
      have hcoe : (P : ℝ → ℝ) = ψ := hψ.contDiffAt.toOpenPartialHomeomorph_coe _ _
      have hs₀ : s₀ ∈ P.source := hψ.contDiffAt.mem_toOpenPartialHomeomorph_source _ _
      -- the parameters at which `ψ` is regular
      have hR : IsOpen {s : ℝ | φ (deriv (c i₀) s) ≠ 0} :=
        isOpen_ne.preimage (φ.continuous.comp ((hc i₀).continuous_deriv (by simp)))
      set O : Set ℝ := P.source ∩ {s : ℝ | φ (deriv (c i₀) s) ≠ 0} with hO
      have hOo : IsOpen O := P.open_source.inter hR
      set W : Fin n → Set ℝ := fun i =>
        if i = i₀ then ⋃ q : ℤ, (fun s => s - q * (2 * Real.pi)) ⁻¹' O else ∅ with hW
      have hWo : ∀ i, IsOpen (W i) := fun i => by
        simp only [hW]
        split
        · exact isOpen_iUnion fun q => hOo.preimage (continuous_id.sub continuous_const)
        · exact isOpen_empty
      set C : Set E := ⋃ i, c i '' (Icc 0 (2 * Real.pi) \ W i) with hC
      have hCc : IsClosed C := (isCompact_iUnion fun i =>
        ((isCompact_Icc).diff (hWo i)).image (hc i).continuous).isClosed
      have hyC : c i₀ s₀ ∉ C := by
        intro h
        obtain ⟨i, s, ⟨-, hsW⟩, he⟩ := mem_iUnion.1 h
        obtain ⟨rfl, q, hq⟩ := hinj _ _ _ _ he
        refine hsW ?_
        simp only [hW, if_pos, mem_iUnion]
        exact ⟨q, by rw [mem_preimage, show s - q * (2 * Real.pi) = s₀ from le_antisymm
            (sub_le_comm.1 hq.le) (le_sub_comm.1 hq.ge)]
                     exact ⟨hs₀, hne⟩⟩
      have htarget : IsOpen (P '' O) := P.isOpen_image_of_subset_source hOo inter_subset_left
      refine ⟨Cᶜ ∩ φ ⁻¹' (P '' O), inter_mem (hCc.isOpen_compl.mem_nhds hyC)
          ((htarget.preimage φ.continuous).mem_nhds ⟨s₀, ⟨hs₀, hne⟩, congrFun hcoe s₀⟩),
        fun z => V i₀ (P.symm (φ z)), ?_, ?_⟩
      · refine ContDiffOn.contMDiffOn fun z hz => ?_
        obtain ⟨s, hs, hsz⟩ := hz.2
        have hmem : φ z ∈ P.target := hsz ▸ P.map_source hs.1
        have hsymm : P.symm (φ z) = s := by rw [← hsz, P.left_inv hs.1]
        refine ((hV i₀).contDiffAt.comp z ((P.contDiffAt_symm_deriv hs.2 hmem ?_ ?_).comp z
          φ.contDiff.contDiffAt)).contDiffWithinAt
        · rw [hsymm, hcoe]
          exact hψd s
        · rw [hsymm, hcoe]
          exact hψ.contDiffAt
      · rintro z ⟨hzC, -⟩ i t rfl
        obtain ⟨t', ht', hct, hVt⟩ := hred i t
        have hW' : t' ∈ W i := by
          by_contra h
          exact hzC (mem_iUnion.2 ⟨i, t', ⟨ht', h⟩, hct⟩)
        simp only [hW] at hW'
        split at hW'
        · rename_i hi
          subst hi
          obtain ⟨q, hq⟩ := mem_iUnion.1 hW'
          have e : φ (c i t) = P (t' - q * (2 * Real.pi)) := by
            rw [hcoe, ← hct]
            exact congrArg φ ((hcp i).sub_int_mul_eq q).symm
          show V i (P.symm (φ (c i t))) = V i t
          rw [e, P.left_inv hq.1, (hVp i).sub_int_mul_eq, hVt]
        · exact absurd hW' (notMem_empty t')
    · refine ⟨(⋃ i, c i '' Icc 0 (2 * Real.pi))ᶜ, ?_, fun _ => 0, contMDiffOn_const,
        fun z hz i t hzt => absurd ?_ hz⟩
      · refine (isCompact_iUnion fun i => isCompact_Icc.image (hc i).continuous).isClosed
          |>.isOpen_compl.mem_nhds fun h => hy ?_
        obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 h
        exact ⟨i, t, rfl⟩
      · obtain ⟨t', ht', hct, -⟩ := hred i t
        exact mem_iUnion.2 ⟨i, t', ht', hct.trans hzt⟩
  obtain ⟨G, hG⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, E) hT hloc
  exact ⟨G, G.contMDiff.contDiff, fun i t => hG _ i t rfl⟩

end Lasagna

end
