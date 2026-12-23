import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.TangentField

/-!
# Fields tangent to a link, constant off it

In a global frame of a closed three-manifold there is a field without zeros that near a link kills
the two functions which cut out the link, and has constant components on a given closed set off the
link.

## Main results

* `FurtherProofs.exists_tangentComponents`
-/

open scoped Manifold ContDiff Topology Matrix
open Set GaugeAnalysis.TwistedLinkAtlas InstantonWeb

noncomputable section

namespace FurtherProofs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}

/-- **The components of a field tangent to a link**, constant on a closed set off the link. -/
theorem exists_tangentComponents (hK : InstantonFloer.IsSmoothLink K)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ) {Z : Set Y} (hZ : IsClosed Z)
    (hZK : Disjoint K Z) :
    ∃ (a : Fin 3 → ℝ) (u : Y → Fin 3 → ℝ), a ≠ 0 ∧ (∀ y, u y ≠ 0) ∧
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => u y k) ∧ (∀ y ∈ Z, u y = a) ∧
      ∀ p ∈ K, ∀ᶠ y in 𝓝 p, mfderiv (𝓡 3) 𝓘(ℝ) f y (∑ k, u y k • e k y) = 0 ∧
        mfderiv (𝓡 3) 𝓘(ℝ) g y (∑ k, u y k • e k y) = 0 := by
  let A : Y → Fin 3 → ℝ := fun y a => Manifold.frameDeriv e a f y
  let B : Y → Fin 3 → ℝ := fun y a => Manifold.frameDeriv e a g y
  let w : Y → Fin 3 → ℝ := fun y => A y ⨯₃ B y
  have hA (a) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y a :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hf (he.contMDiffOn a))
  have hB (a) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => B y a :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hg (he.contMDiffOn a))
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w := by
    refine contMDiff_pi_space.2 fun k => ?_
    fin_cases k <;> simp only [w, cross_apply] <;>
      exact ((hA _).mul (hB _)).sub ((hA _).mul (hB _))
  obtain ⟨a, ha0, ha⟩ := exists_notMem_lines hK hw
  have hKc : IsClosed K := by
    obtain ⟨m, c, hc, -, hU⟩ := hK
    exact hU ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc i).isEmbedding.continuous).isClosed
  let O : Set Y := {y | w y ⨯₃ a ≠ 0} \ Z
  have hO : IsOpen O := by
    refine (isOpen_ne_fun ?_ continuous_const).sdiff hZ
    have := hw.continuous
    simp only [cross_apply]
    fun_prop
  have hKO : K ⊆ O := fun p hp => ⟨crossProduct_ne_zero_iff_linearIndependent.2
    ((LinearIndependent.pair_iff' (cross_ne_zero_of_mem hf hg hcov he hp)).2 (ha p hp)),
    disjoint_left.1 hZK hp⟩
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl hKc (disjoint_compl_left_iff.2 hKO)
  have hoff {y : Y} (hy : y ∉ O) : ρ y • w y + (1 - ρ y) • a = a := by
    simp [hρ0.self_of_nhdsSet y hy]
  refine ⟨a, fun y => ρ y • w y + (1 - ρ y) • a, ha0, fun y h => ?_, fun k =>
    (ρ.contMDiff.mul (contMDiff_pi_space.1 hw k)).add
      ((contMDiff_const.sub ρ.contMDiff).mul contMDiff_const), fun y hy => hoff fun h => h.2 hy,
    fun p hp => ?_⟩
  · beta_reduce at h
    by_cases hy : y ∈ O
    · have h1 : (ρ y • w y + (1 - ρ y) • a) ⨯₃ a = ρ y • (w y ⨯₃ a) := by simp [cross_self]
      rw [h, map_zero, LinearMap.zero_apply] at h1
      rcases smul_eq_zero.1 h1.symm with h2 | h2
      · exact ha0 (by simpa [h2] using h)
      · exact hy.1 h2
    · exact ha0 ((hoff hy).symm.trans h)
  · filter_upwards [hρ1.filter_mono (nhds_le_nhdsSet hp)] with y hy
    have key (F : Y → ℝ) : mfderiv (𝓡 3) 𝓘(ℝ) F y
        (∑ k, (ρ y • w y + (1 - ρ y) • a) k • e k y) =
          (w y ⬝ᵥ fun k => Manifold.frameDeriv e k F y : ℝ) := by
      rw [map_sum, hy, one_smul, sub_self, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    exact ⟨(key f).trans ((dotProduct_comm _ _).trans (dot_self_cross (A y) (B y))),
      (key g).trans ((dotProduct_comm _ _).trans (dot_cross_self (A y) (B y)))⟩

end FurtherProofs
