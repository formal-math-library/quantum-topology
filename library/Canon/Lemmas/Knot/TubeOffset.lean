/-
Tubes from their parametrizations: shifted tubes and tubes glued component by component.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Knot.TubePushOff

/-!
# Tubes from their parametrizations

A family of immersed solid tori with disjoint injective images is a tube of the link of its cores.
So a tube can be moved off its cores to thinner tubes about parallels, and tubes of two links can
be combined component by component when the chosen solid tori are disjoint.

## Main results

* `Knot.Tube.exists_of_family`
* `Knot.Tube.exists_offset`
* `Knot.Tube.exists_piecewise`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {m n : ℕ}

/-- A family of immersed solid tori with disjoint injective images is a tube of the link of its
cores. -/
theorem exists_of_family (G : Fin n → ℝ × ℂ → M)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G i))
    (hp : ∀ i t w, G i (t + 2 * Real.pi, w) = G i (t, w))
    (hd : ∀ i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G i) p))
    (hi : ∀ i j s t w w', G i (s, w) = G j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (L : Link (𝓡 3) M n) (T : Tube L), ∀ i, T i = G i := by
  let L : Link (𝓡 3) M n :=
    { toFun := fun i t => G i (t, 0)
      contMDiff' := fun i => contMDiff_comp_curve (hG i) contDiff_id contDiff_const
      periodic' := fun i t => hp i t 0
      mfderiv_ne_zero' := fun i t => mfderiv_comp_ne_zero (hG i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd i _)
      injective' := fun i j s t h => ⟨(hi i j s t 0 0 h).1, (hi i j s t 0 0 h).2.2⟩ }
  exact ⟨L, ⟨G, hG, hp, hd, hi, fun _ _ => rfl⟩, fun _ => rfl⟩

variable {L : Link (𝓡 3) M n}

/-- The parallels `t ↦ T i (t, z i)` of a link have the tubes
`(t, w) ↦ T i (t, z i + w / √(1 + s i ‖w‖²))`. -/
theorem exists_offset (T : Tube L) (z : Fin n → ℂ) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∃ (L' : Link (𝓡 3) M n) (T' : Tube L'),
      ∀ i t w, T' i (t, w) = T i (t, z i + radialShrink (s i) w) := by
  set g : Fin n → ℝ × ℂ → ℝ × ℂ := fun i q => (q.1, radialShrink (s i) q.2) + (0, z i) with hg
  have hg0 : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, radialShrink (s i) q.2) := fun i =>
    contDiff_fst.prodMk (contDiff_radialShrink
      (g := fun _ : ℝ × ℂ => s i) contDiff_const contDiff_snd fun _ => hs i)
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i => (hg0 i).add contDiff_const
  have hgm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ g i) := fun i =>
    (T.contMDiff_self i).comp (contMDiff_iff_contDiff.2 (hgs i))
  have hgd : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ g i) p) := by
    intro i p v v' hv
    rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) _)
      ((hgs i).contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv] at hv
    have h := T.mfderiv_self_injective i _ hv
    rw [hg, fderiv_add_const] at h
    exact fderiv_prod_radialShrink_injective (hs i) p h
  obtain ⟨L', T', hT'⟩ := exists_of_family (fun i => T i ∘ g i)
    (fun i => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hgm i)
    (fun i t w => by simp [hg, T.periodic])
    (fun i p => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hgd i p)
    fun i j a b w w' h => by
      obtain ⟨rfl, hw, k, hk⟩ := T.injective h
      simp only [add_zero, add_left_inj] at hw hk
      exact ⟨rfl, radialShrink_injective (hs i) hw, k, hk⟩
  refine ⟨L', T', fun i t w => ?_⟩
  rw [hT']
  simp [hg, add_comm]

/-- A tube may be replaced on the components in `d` by solid tori of another tube that miss the
others. -/
theorem exists_piecewise (T : Tube L) {L₀ : Link (𝓡 3) M m} (T₀ : Tube L₀) (d : Set (Fin n))
    (σ : d → Fin m) (hσ : Injective σ)
    (hdisj : ∀ (i : d), ∀ j ∉ d, ∀ p q, T₀ (σ i) p ≠ T j q) :
    ∃ (L' : Link (𝓡 3) M n) (T' : Tube L'),
      (∀ i : d, T' i = T₀ (σ i)) ∧ ∀ i ∉ d, T' i = T i := by
  classical
  set G : Fin n → ℝ × ℂ → M := fun i => if h : i ∈ d then T₀ (σ ⟨i, h⟩) else T i with hG
  have hGc : ∀ i, (∃ j, G i = T₀ j) ∨ G i = T i := fun i => by
    by_cases hi : i ∈ d
    · exact .inl ⟨σ ⟨i, hi⟩, dif_pos hi⟩
    · exact .inr (dif_neg hi)
  obtain ⟨L', T', h⟩ := exists_of_family G
    (fun i => by obtain ⟨j, e⟩ | e := hGc i <;> rw [e] <;> exact Tube.contMDiff _ _)
    (fun i t w => by obtain ⟨j, e⟩ | e := hGc i <;> rw [e] <;> exact Tube.periodic _ _ t w)
    (fun i p => by obtain ⟨j, e⟩ | e := hGc i <;> rw [e] <;> exact Tube.mfderiv_injective _ _ p)
    fun i j a b w w' e => by
      simp only [hG] at e
      split_ifs at e with hi hj hj
      · obtain ⟨h1, h2⟩ := T₀.injective e
        exact ⟨congrArg Subtype.val (hσ h1), h2⟩
      · exact absurd e (hdisj ⟨i, hi⟩ j hj _ _)
      · exact absurd e.symm (hdisj ⟨j, hj⟩ i hi _ _)
      · exact T.injective e
  exact ⟨L', T', fun i => by rw [h]; simp [hG], fun i hi => by rw [h]; simp [hG, hi]⟩

end Knot.Tube

end
